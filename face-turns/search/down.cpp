// down chainfile Vdir npos seed out : solve positions by going down the chain, never exceeding the proved values; writes scramble and solution as basic moves
#include "stage.h"
struct Rng{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1Dull;}};
static bool loadV(const string&fn,Table&B,vector<u8>&d,int&base){FILE*f=fopen(fn.c_str(),"rb");if(!f)return false;u64 h[2];if(fread(h,8,2,f)!=2||h[0]!=B.N){printf("bad file %s\n",fn.c_str());exit(1);}base=h[1];d.resize(B.N);if(fread(d.data(),1,B.N,f)!=B.N)exit(1);fclose(f);return true;}
static u64 index(Table&T,const Pm&g){u64 s=0;for(int j=0;j<T.k;j++){auto&q=T.st.c[j];vector<int> o(q.n);q.act(g,o.data());s+=T.mul[j]*o[q.start];}return s;}
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);vector<u32> C;{ifstream f(v[1]);string t;while(f>>t)C.push_back(strtoul(t.c_str(),0,16));}string D=v[2];int np=atoi(v[3]);Rng rg{(u64)atoi(v[4])*7919+13};
  Pm id;iota(id.begin(),id.end(),0);vector<Pm> g(np,id);vector<vector<int>> scr(np),sol(np);vector<int> bound(np,-1);
  for(int i=0;i<np;i++)for(int s=0;s<400;s++){int m;do m=rg()%88;while(!(C[0]>>G.mf[m]&1));scr[i].push_back(m);g[i]=Geo::mul(G.mv[m],g[i]);}
  int n=C.size();for(int i=0;i+1<n;i++){Table A(C[i],C[i+1]);bool lastst=i+2==n;if(!lastst)A.build(false);
    vector<u8> VA,VB;int ba=0,bb=0;unique_ptr<Table> B;
    if(lastst){int b0;if(!loadV("V/depth_"+string([&]{static char z[9];sprintf(z,"%08x",C[i]);return z;}()),A,VA,b0))exit(1);A.d=VA.data();}
    char nm[20];
    if(!lastst){sprintf(nm,"%08x",C[i]);if(!loadV(D+"/"+nm,A,VA,ba)){printf("no V for %s\n",nm);exit(1);}B=make_unique<Table>(C[i+1],C[i+2]);sprintf(nm,"%08x",C[i+1]);bool lb=i+3==n;if(!loadV(lb?"V/depth_"+string(nm):D+"/"+nm,*B,VB,bb))exit(1);}
    int M=A.st.mvs.size(),K=A.k,worst=0;vector<vector<int>> ac(M*K);for(int m=0;m<M;m++)for(int j=0;j<K;j++){ac[m*K+j].resize(A.st.c[j].n);A.st.c[j].act(G.mv[A.st.mvs[m]],ac[m*K+j].data());}
    for(int p=0;p<np;p++){u64 x=index(A,g[p]);int a=A.d[x];if(a>250){printf("position outside the group at stage %d\n",i);exit(1);}int val=lastst?a:ba+VA[x];if(bound[p]<0)bound[p]=val+sol[p].size();
      auto step=[&](vector<int>&cur,u64 id,int m,bool go)->u64{long dl=0;for(int j=0;j<K;j++){int t=ac[m*K+j][cur[j]];dl+=((long)t-cur[j])*(long)A.mul[j];if(go)cur[j]=t;}return id+dl;};
      vector<int> cv(K);for(int j=0;j<K;j++)cv[j]=x/A.mul[j]%A.st.c[j].n;
      auto take=[&](const vector<int>&w){for(int m:w){g[p]=Geo::mul(G.mv[A.st.mvs[m]],g[p]);for(u8 z:WORD[A.st.mvs[m]])sol[p].push_back(z);}};
      // most values were inherited: V(x) = V(neighbour) + cost. Follow those moves first, search only where none fits.
      if(!lastst)for(bool more=true;more&&A.d[x];){more=false;int o=rg()%M;for(int q=0;q<M;q++){int m=(q+o)%M,wt=WT[A.st.mvs[m]];u64 y=step(cv,x,m,false);if(A.d[y]<A.d[x]&&ba+VA[y]+wt<=val){step(cv,x,m,true);x=y;val-=wt;take({m});more=true;break;}}}
      a=A.d[x];long tries=0;for(;;tries++){if(tries>20000000){printf("STUCK stage %d position %d\n",i,p);exit(1);}
        int e=lastst||tries<20?0:rg()%5;auto cur=cv;vector<int> w;u64 y=x;bool ok=true;for(int r=a+e;r>0;){bool f=false;for(int q=0;q<4000;q++){int m=rg()%M,wt=WT[A.st.mvs[m]];if(wt>r)continue;u64 y2=step(cur,y,m,false);if(A.d[y2]<=r-wt){step(cur,y,m,true);y=y2;r-=wt;w.push_back(m);f=true;break;}}if(!f){ok=false;break;}}
        if(!ok||A.d[y]!=0)continue;Pm h=g[p];int L=0;for(int m:w){L+=WT[A.st.mvs[m]];h=Geo::mul(G.mv[A.st.mvs[m]],h);}
        if(!lastst&&L+bb+VB[index(*B,h)]>val)continue;
        take(w);break;}
      worst=max<long>(worst,tries);}
    if(!lastst)munmap(A.d,A.N);printf("stage %d %08x done, most tries %d\n",i,C[i],worst);}
  FILE*o=fopen(v[5],"w");int bad=0;for(int p=0;p<np;p++){if(g[p]!=id){printf("position %d not solved\n",p);bad++;}if((int)sol[p].size()>bound[p]){printf("position %d too long\n",p);bad++;}for(int m:scr[p])fprintf(o,"%d ",m);fprintf(o,"| ");for(int m:sol[p])fprintf(o,"%d ",m);fprintf(o,"| %d\n",bound[p]);}fclose(o);
  double s=0;size_t mxl=0;for(auto&x:sol){s+=x.size();mxl=max(mxl,x.size());}printf("DOWN %d positions, %d bad, mean length %.1f, longest %zu, largest bound %d\n",np,bad,s/np,mxl,*max_element(bound.begin(),bound.end()));}
