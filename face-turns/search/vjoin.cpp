// vjoin S M E Vin Vout slack try [frac]
// Backward induction over a chain of face sets. V_M(y) bounds the moves needed from any position of <M> whose stage state (M to E) is y, whatever the rest is.
// V_S(x) = the least T found such that for every y some solution w of x (moves of S, ending in <M>) has |w| + V_M(state after w) <= T.
// Vin "-" means the stage M to E is the last one (E trivial): V = depth.
#include "stage.h"
#include <immintrin.h>
struct P3{__m512i a[3];};
static inline P3 toP3(const Pm&p){P3 r;for(int t=0;t<3;t++){alignas(64)u8 b[64];for(int i=0;i<64;i++)b[i]=i<60?p[t*60+i]-t*60:i;r.a[t]=_mm512_load_si512(b);}return r;}
static inline Pm fromP3(const P3&p){Pm r;for(int t=0;t<3;t++){alignas(64)u8 b[64];_mm512_store_si512(b,p.a[t]);for(int i=0;i<60;i++)r[t*60+i]=b[i]+t*60;}return r;}
static inline P3 mulP(const P3&a,const P3&b){P3 r;for(int t=0;t<3;t++)r.a[t]=_mm512_permutexvar_epi8(b.a[t],a.a[t]);return r;}
static inline Pm invP(const Pm&p){Pm r;for(int i=0;i<180;i++)r[p[i]]=i;return r;}
struct Rng{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1Dull;}};
static u64 mix(u64 z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
// B in rows x bits
struct Bits{Stage st;Coord last;vector<Coord> rc;vector<u64> mul;u64 R=1;int maxd;
  vector<u64*> bm; // bm[t]: positions with depth > t (invalid ones are 0)
  vector<vector<u32>> rows;vector<vector<u64>> words;vector<vector<array<u8,12>>> dec;int nsub=0; // dec: rows split into piece places
  vector<u64> hist;
  Bits(Table&B,const vector<u64>&hi,int mx,int tmin):st(B.st.S,B.st.S2){maxd=mx;hist=hi;
    // the bit coordinate: as many pieces of one type as fit in 64 values
    vector<int> bestg;int bn=0;for(int ty=0;ty<3;ty++){vector<int> g;int n=1;for(int i=0;i<(int)st.c.size();i++)if(st.c[i].kind==0&&st.c[i].type==ty){int f=st.c[i].n-(int)g.size()*(ty==2&&flips(st.o)?2:1);if(n*f>64)break;n*=f;g.push_back(i);}if(!g.empty()&&n>bn){bn=n;bestg=g;}}
    assert(!bestg.empty());{vector<Coord> g;for(int i:bestg)g.push_back(st.c[i]);last=mergeC(g);for(int j=(int)bestg.size()-1;j>=0;j--)st.c.erase(st.c.begin()+bestg[j]);}
    if(!st.c.empty())st.merge(250000);rc=st.c;
    mul.assign(rc.size(),1);for(int i=rc.size()-1;i>=0;i--){mul[i]=R;R*=rc[i].n;}assert(R<(1ull<<32));
    // where each piece sits in B's own layout
    bm.assign(maxd+1,nullptr);tmin=max(tmin,0);for(int t=tmin;t<maxd;t++)bm[t]=big<u64>(R);
    int kb=B.k;
    par(R,4096,[&](u64 a,u64 b,int){vector<int> loc(181);for(u64 r=a;r<b;r++){int ov=0;
        for(size_t i=0;i<rc.size();i++){int v=r/mul[i]%rc[i].n;if(rc[i].kind==2)ov=v;else for(size_t s=0;s<rc[i].sub.size();s++)loc[rc[i].sub[s].t]=rc[i].tup[v][s];}
        for(int p=0;p<last.n;p++){for(size_t s=0;s<last.sub.size();s++)loc[last.sub[s].t]=last.tup[p][s];
          u64 id=0;bool bad=false;for(int j=0;j<kb;j++){auto&q=B.st.c[j];if(q.kind==2){id+=B.mul[j]*ov;continue;}long k=0;for(auto&s:q.sub)k=k*s.n+loc[s.t];int v=q.rk[k];if(v<0){bad=true;break;}id+=B.mul[j]*v;}
          if(bad)continue;int d=B.d[id];if(d>=254)continue;for(int t=tmin;t<d;t++)bm[t][r]|=1ull<<p;}}});
    rows.resize(maxd+1);words.resize(maxd+1);dec.resize(maxd+1);bool plain=true;for(auto&q:rc){if(q.kind==2)plain=false;else nsub+=q.sub.size();}if(nsub>12)plain=false;
    for(int t=tmin;t<maxd;t++){u64 c=0,e=0;for(u64 r=0;r<R;r++)if(bm[t][r]){c++;e+=__builtin_popcountll(bm[t][r]);}u64 w=0;for(int d=t+1;d<=maxd;d++)w+=hist[d];if(e!=w){printf("bitmap mismatch t %d %llu %llu\n",t,(unsigned long long)e,(unsigned long long)w);abort();}
      if(c<R/4){rows[t].reserve(c);words[t].reserve(c);for(u64 r=0;r<R;r++)if(bm[t][r]){rows[t].push_back(r);words[t].push_back(bm[t][r]);}
        if(plain&&c<30000000){dec[t].resize(rows[t].size());par(rows[t].size(),65536,[&](u64 a,u64 b,int){for(u64 i=a;i<b;i++){int z=0;for(size_t j=0;j<rc.size();j++){int v=rows[t][i]/mul[j]%rc[j].n;for(size_t s=0;s<rc[j].sub.size();s++)dec[t][i][z++]=rc[j].tup[v][s];}}});}}}
  }
  // keep only y whose image under u is still at depth > t
  void filter(const Pm&u,int t,vector<u32>&ro,vector<u64>&wo,bool fresh,int t0){
    const u64*b=bm[t];int k=rc.size();alignas(64)u8 ix[64];for(int p=0;p<64;p++)ix[p]=63;int la[64];last.act(u,la);for(int p=0;p<last.n;p++)ix[p]=la[p];__m512i X=_mm512_load_si512(ix);
    // bits p>=last.n read bit 63, which is masked by the old word (always 0 there)
    static thread_local vector<vector<u32>> tb;static thread_local vector<int> tmp;tb.resize(k);
    u64 n=fresh?(rows[t0].empty()?R:rows[t0].size()):ro.size();
    static thread_local vector<array<int,60>> sa;
    bool full=n>60000||(fresh&&rows[t0].empty());
    if(fresh&&!dec[t0].empty()){}else if(full){for(int i=0;i<k;i++){tmp.resize(rc[i].n);rc[i].act(u,tmp.data());tb[i].resize(rc[i].n);for(int v=0;v<rc[i].n;v++)tb[i][v]=tmp[v]*mul[i];}}
    else{sa.clear();for(int i=0;i<k;i++){if(rc[i].kind==2){tmp.resize(rc[i].n);rc[i].act(u,tmp.data());tb[i].resize(rc[i].n);for(int v=0;v<rc[i].n;v++)tb[i][v]=tmp[v]*mul[i];}else for(auto&s:rc[i].sub){sa.emplace_back();s.act(u,sa.back().data());}}}
    auto img=[&](u32 r){u64 q=0;if(full){for(int i=0;i<k;i++)q+=tb[i][r/mul[i]%rc[i].n];}else{int z=0;for(int i=0;i<k;i++){int v=r/mul[i]%rc[i].n;if(rc[i].kind==2){q+=tb[i][v];continue;}int e=0;auto&T=rc[i].tup[v];for(size_t s=0;s<rc[i].sub.size();s++)e=e*rc[i].sub[s].n+sa[z++][T[s]];q+=rc[i].rk[e]*mul[i];}}return q;};
    auto perm=[&](u64 w){return (u64)_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(w),X);};
    if(fresh&&rows[t0].empty()){ro.clear();wo.clear();const u64*s=bm[t0];
      // nested over the last row coordinate for speed
      u64 in=rc[k-1].n;const u32*ti=tb[k-1].data();for(u64 r=0;r<R;r+=in){u64 q=0;for(int i=0;i<k-1;i++)q+=tb[i][r/mul[i]%rc[i].n];for(u64 v=0;v<in;v++)if(s[r+v]){u64 w=s[r+v]&perm(b[q+ti[v]]);if(w){ro.push_back(r+v);wo.push_back(w);}}}
      return;}
    if(fresh&&!dec[t0].empty()){ // first pass over a stored list
      alignas(64) int pa[12][64];int z=0;for(int i=0;i<k;i++){int m=1;int z1=z+rc[i].sub.size();for(int s=(int)rc[i].sub.size()-1;s>=0;s--){int o[64];rc[i].sub[s].act(u,o);for(int v=0;v<rc[i].sub[s].n;v++)pa[z+s][v]=o[v]*m;m*=rc[i].sub[s].n;}z=z1;}
      int ns[12];for(int i=0;i<k;i++)ns[i]=rc[i].sub.size();const u64 PF=32;u64 q[PF];int e1[PF][8];ro.clear();wo.clear();u64 n1=rows[t0].size();const auto*D=dec[t0].data();const u32*R0=rows[t0].data();const u64*W0=words[t0].data();
      for(u64 a=0;a<n1;a+=PF){u64 e=min(n1,a+PF);
        for(u64 i=a;i<e;i++){int z=0;for(int j=0;j<k;j++){int r=0;for(int s=0;s<ns[j];s++,z++)r+=pa[z][D[i][z]];e1[i-a][j]=r;_mm_prefetch((const char*)&rc[j].rk[r],_MM_HINT_T0);}}
        for(u64 i=a;i<e;i++){u64 s=0;for(int j=0;j<k;j++)s+=rc[j].rk[e1[i-a][j]]*mul[j];q[i-a]=s;_mm_prefetch((const char*)&b[s],_MM_HINT_T0);}
        for(u64 i=a;i<e;i++){u64 w=W0[i]&perm(b[q[i-a]]);if(w){ro.push_back(R0[i]);wo.push_back(w);}}}
      return;}
    const u32*ri=fresh?rows[t0].data():ro.data();const u64*wi=fresh?words[t0].data():wo.data();
    static thread_local vector<u32> r2;static thread_local vector<u64> w2;r2.clear();w2.clear();
    const u64 PF=16;static thread_local vector<u64> q;q.resize(PF);
    for(u64 a=0;a<n;a+=PF){u64 e=min(n,a+PF);for(u64 i=a;i<e;i++){q[i-a]=img(ri[i]);_mm_prefetch((const char*)&b[q[i-a]],_MM_HINT_T0);}for(u64 i=a;i<e;i++){u64 w=wi[i]&perm(b[q[i-a]]);if(w){r2.push_back(ri[i]);w2.push_back(w);}}}
    ro.swap(r2);wo.swap(w2);}
};
struct Acts{int k,M;vector<vector<int>> d; // d[m*k+j][v]=signed index change
  vector<P3> mp;vector<int> w;
  Acts(Table&A){k=A.k;M=A.st.mvs.size();d.resize(M*k);for(int m=0;m<M;m++){mp.push_back(toP3(G.mv[A.st.mvs[m]]));w.push_back(WT[A.st.mvs[m]]);for(int j=0;j<k;j++){auto&q=A.st.c[j];vector<int> t(q.n);q.act(G.mv[A.st.mvs[m]],t.data());d[m*k+j]=t;}}}};

static void saveV(const char*f,const u8*d,u64 N,int base){string t=string(f)+".tmp";FILE*o=fopen(t.c_str(),"wb");u64 h[2]={N,(u64)base};fwrite(h,8,2,o);for(u64 i=0;i<N;){u64 n=min<u64>(N-i,1<<28);if(fwrite(d+i,1,n,o)!=n){perror("write");exit(1);}i+=n;}fclose(o);rename(t.c_str(),f);}
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  u32 S=strtoul(v[1],0,16),Mi=strtoul(v[2],0,16),E=strtoul(v[3],0,16);int add=atoi(v[6]),maxtry=atoi(v[7]);double frac=c>8?atof(v[8]):1;
  Table B(Mi,E);int base=0;
  if(!strcmp(v[4],"-")){if(E&&!getenv("TESTE")){printf("last stage must end solved\n");abort();}string cf=string("V/depth_")+v[2];if(FILE*f=fopen(cf.c_str(),"rb")){B.d=big<u8>(B.N);u64 h[2];if(fread(h,8,2,f)!=2||h[0]!=B.N)abort();for(u64 i=0;i<B.N;){u64 n=fread(B.d+i,1,min<u64>(B.N-i,1<<28),f);if(!n)abort();i+=n;}fclose(f);}else{B.build(false);saveV(cf.c_str(),B.d,B.N,0);}}
  else{FILE*f=fopen(v[4],"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=B.N){printf("bad V file\n");abort();}base=h[1];B.d=big<u8>(B.N);for(u64 i=0;i<B.N;){u64 n=fread(B.d+i,1,min<u64>(B.N-i,1<<28),f);if(!n){printf("short\n");abort();}i+=n;}fclose(f);}
  vector<u64> hv(256);for(u64 i=0;i<B.N;i++)hv[B.d[i]]++;int mx=0;for(int i=0;i<250;i++)if(hv[i])mx=i;
  u64 nb=0;for(int i=0;i<=mx;i++)nb+=hv[i];
  double budget=add;
  printf("B %llu states V %d..%d\n",(unsigned long long)nb,base,base+mx);
  Table A(S,Mi);A.build(false);printf("A %llu raw max %d time %.0f\n",(unsigned long long)A.N,A.maxd,el());
  int KF=getenv("KF")?atoi(getenv("KF")):9;int F=max(0,A.maxd+mx-KF);
  // start threshold for every depth a of A, so that the expected work at that depth fits the budget
  vector<double> tail(mx+2,0);for(int t=mx-1;t>=0;t--)tail[t]=tail[t+1]+hv[t+1];
  double memw=1.3*nb/40*8;int tlow=max(0,mx-(int)((getenv("MEM")?atof(getenv("MEM")):7e9)/memw));vector<int> qa(A.maxd+1);int tmin=mx-1;
  auto cst=[&](int a,int t){if(t>=mx)return 0.;double w=min(tail[t],nb/50.0);return A.hist[a]*((getenv("WC")?atof(getenv("WC")):1.5e-4)+w*5*6e-9)/4;};
  // T caps V for all depths, tc is the common threshold tried first for the shallower ones
  auto tot=[&](int T,int tc){double c=0;for(int a=0;a<=A.maxd;a++)if(a+mx>F)c+=cst(a,max(F-a,min(T-a,tc)));return c;};
  int T=A.maxd+mx;while(T>F&&T-1-A.maxd>=tlow&&tot(T-1,mx)<0.4*budget)T--;int tc=mx;while(tc>tlow&&tot(T,tc-1)<budget)tc--;
  printf("cap %d common %d expected %.0f s\n",T+base,tc+base,tot(T,tc));
  for(int a=0;a<=A.maxd;a++){qa[a]=max(F-a,min(T-a,tc));if(a+mx>F)tmin=min(tmin,qa[a]);}
  tmin=max(tlow,tmin-3);
  printf("start thresholds:");for(int a=0;a<=A.maxd;a++)if(a+mx>F)printf(" %d:%d",a,qa[a]);puts("");
  Bits b(B,hv,mx,tmin);munmap(B.d,B.N);printf("rows %llu bitmaps done %.0f\n",(unsigned long long)b.R,el());
  double tb0=el();Acts ac(A);int k=A.k,M=ac.M;u8*V=big<u8>(A.N);memset(V,255,A.N);
  // V stored relative to base+qs
  u64 thr=frac>=1?~0ull:(u64)(frac*18446744073709551615.0);atomic<u64> doneB{0},cx{0},walks{0};double lastp=el();
  const int CH=max<u64>(1,A.NH/20000);
  // V(x) <= V(mx) + cost(m), so levels are done from shallow to deep and a position is searched only if its neighbours do not already give the target
  atomic<u64> inhc{0};vector<double> lt(A.maxd+2);
  for(int lev=0;lev<=A.maxd;lev++){lt[lev]=el();
  par(A.NL*A.NH,max<u64>(1,min<u64>(8192,A.N/256)),[&](u64 ha,u64 hb,int id){Rng rg{mix(ha*7919+1)|1};vector<u32> ro;vector<u64> wo;vector<int> val(k),cur(k);vector<u16> ord(M);iota(ord.begin(),ord.end(),0);vector<Pm> us;vector<int> Ls;vector<u64> seen;
    for(u64 x=ha;x<hb;x++){int a=lev;if(A.d[x]!=lev)continue;if(a+mx<=F){V[x]=F;continue;}if(frac<1&&mix(x)>thr){V[x]=min(250,a+mx);continue;}
      for(int j=0;j<k;j++)val[j]=x/A.mul[j]%A.st.c[j].n;
      int inh=a+mx;for(int m=0;m<M;m++){long dl=0;for(int j=0;j<k;j++)dl+=((long)ac.d[m*k+j][val[j]]-val[j])*(long)A.mul[j];if(A.d[x+dl]<a)inh=min(inh,V[x+dl]+ac.w[m]);}
      if(inh<=max(F,a+qa[a])){V[x]=inh;inhc++;continue;}cx++;
      auto walk=[&](int L,P3&w)->bool{copy(val.begin(),val.end(),cur.begin());u64 id=x;bool first=true;int lastm=-1;
        for(int r=L;r>0;){if(A.d[id]==0&&r<L)return false;bool ok=false;
          for(int i=0;i<M;i++){int s=i+rg()%(M-i);swap(ord[i],ord[s]);int m=ord[i];if(lastm>=0&&G.mf[A.st.mvs[m]]<32&&G.mf[A.st.mvs[m]]==G.mf[A.st.mvs[lastm]])continue;int wt=ac.w[m];if(wt>r)continue;long dl=0;for(int j=0;j<k;j++)dl+=((long)ac.d[m*k+j][cur[j]]-cur[j])*(long)A.mul[j];
            int nd=A.d[id+dl];
            if(nd<=r-wt&&!(r>wt&&nd==0)){r-=wt;id+=dl;for(int j=0;j<k;j++)cur[j]=ac.d[m*k+j][cur[j]];w=first?ac.mp[m]:mulP(ac.mp[m],w);first=false;lastm=m;ok=true;break;}}
          if(!ok)return false;}
        return A.d[id]==0;};
      Pm id1;iota(id1.begin(),id1.end(),0);P3 w=toP3(id1);if(a){int g=0;while(!walk(a,w)&&g<1000)g++;if(g>=1000){printf("walk failed\n");abort();}}
      P3 W1i=toP3(invP(fromP3(w)));int t=qa[a]; // current target T = a + t (relative to base)
      us.clear();Ls.clear();seen.clear();auto key=[&](const P3&w){Pm p=fromP3(w);u64 z=0;for(int i=0;i<176;i+=8){u64 q;memcpy(&q,&p[i],8);z=mix(z^q);}return z;};
      seen.push_back(key(w));const int tend=min(mx,inh-a);bool fresh=true,empty=t>=tend;int tr=0,sl=0,dup=0,lim=maxtry;if(t>=2&&t-2>=tmin&&tail[t-2]<0.05*nb)sl=2;
      auto apply=[&](const Pm&u,int e){int th=t-e;if(th>=mx){empty=true;return;}if(th<tmin)return;b.filter(u,th,ro,wo,fresh,t);fresh=false;if(ro.empty())empty=true;};
      while(!empty){
        if(tr>=lim){ // give up on this target, go one higher
          
          t++;tr=0;if(t>=tend){t=tend;empty=true;break;}if(fresh)continue;for(size_t i=0;i<us.size()&&!empty;i++)apply(us[i],Ls[i]);
          // the first solution w1 is the identity change: keep only y still above t
          if(!empty){Pm e;iota(e.begin(),e.end(),0);apply(e,0);}continue;}
        int e=sl?rg()%(sl+1):0;tr++;if(a+e==0){sl++;continue;}P3 z;bool ok=walk(a+e,z);if(ok){u64 q=key(z);if(find(seen.begin(),seen.end(),q)!=seen.end())ok=false;else seen.push_back(q);}
        if(!ok){if(++dup>3&&sl<4){sl++;dup=0;}continue;}
        if(tr%10==9&&sl<4)sl++;
        us.push_back(fromP3(mulP(z,W1i)));Ls.push_back(e);apply(us.back(),e);}
      walks+=us.size();V[x]=max(a+t,F);}
  });}
  printf("inherited %llu searched %llu; seconds per depth",(unsigned long long)inhc,(unsigned long long)cx);lt[A.maxd+1]=el();for(int a=0;a<=A.maxd;a++)if(lt[a+1]-lt[a]>=1)printf(" %d:%.0f",a,lt[a+1]-lt[a]);puts("");
  vector<u64> h(256);for(u64 i=0;i<A.N;i++)h[V[i]]++;int lo=-1,hi=0;u64 n=0;double m=0;for(int i=0;i<250;i++)if(h[i]){if(lo<0)lo=i;hi=i;n+=h[i];m+=(double)i*h[i];}
  printf("search time %.0f\n",el()-tb0);printf("VJOIN %s %s %s states %llu walks %.1f V %d..%d mean %.2f time %.0f\n",v[1],v[2],v[3],(unsigned long long)n,(double)walks/cx,base+lo,base+hi,base+m/n,el());printf("VHIST %s %s",v[1],v[2]);for(int i=lo;i<=hi;i++)printf(" %d:%llu",base+i,(unsigned long long)h[i]);puts("");
  if(frac>=1){for(u64 i=0;i<A.N;i++)if(V[i]<250)V[i]-=F;saveV(v[5],V,A.N,base+F);}
}
