#pragma once
#include "geo.h"
#include <sys/mman.h>
#include <unistd.h>
static Geo G; static const int NT=getenv("NT")?atoi(getenv("NT")):4;
static int faceOrder(int f){return f<12?5:3;}
struct Orb{array<int,180> id; array<bool,180> mov;};
static Orb orbits(u32 S){Orb o;iota(o.id.begin(),o.id.end(),0);o.mov.fill(false);bool ch=true;while(ch){ch=false;for(size_t m=0;m<88;m++)if(S>>G.mf[m]&1)for(int i=0;i<180;i++){int j=G.mv[m][i];if(j!=i){o.mov[i]=true;int a=min(o.id[i],o.id[j]);if(o.id[i]!=a||o.id[j]!=a){o.id[i]=o.id[j]=a;ch=true;}}}}return o;}
static vector<u8> WT(88,1);static vector<vector<u8>> WORD=[]{vector<vector<u8>> w;for(int m=0;m<88;m++)w.push_back({(u8)m});return w;}(); // cost and word (applied left to right) of every generator
static bool flips(const Orb&o){for(int i=120;i<180;i++)if(o.mov[i]&&o.id[i]==o.id[G.partner[i]])return true;return false;}
// One coordinate of a position g (as a permutation of points): where g sends a tracked thing.
struct Coord{int kind;int t;int n;vector<int> val;array<int,180> pos;int type; // kind 0 point, 1 edge (sticker pair), 2 orientation vector
  vector<int> ed; vector<int> ref; int refv; // kind 2: edge list (canonical sticker), bit = "good sticker is the partner"
  int start; vector<Coord> sub; vector<array<u8,12>> tup; vector<int> rk; // kind 3: tuple of distinct points of one type
  template<class T>void act(const Pm&p,T*out)const{ // out[v]=value after applying p
    if(kind==3){int k=sub.size();int a[12][60];for(int j=0;j<k;j++)sub[j].act(p,a[j]);for(int v=0;v<n;v++){int r=0;for(int j=0;j<k;j++)r=r*sub[j].n+a[j][tup[v][j]];out[v]=rk[r];}}
    else if(kind==0)for(int v=0;v<n;v++)out[v]=pos[p[val[v]]];
    else if(kind==1)for(int v=0;v<n;v++){int x=p[val[v]];out[v]=pos[min(x,(int)G.partner[x])];}
    else{int k=ed.size();u32 cx=0;int to[32];for(int i=0;i<k;i++){int x=p[ed[i]];int e=min(x,G.partner[x]);to[i]=pos[e];if(x!=e)cx|=1u<<to[i];}
      // value v: vector with last bit fixed by parity (even relative to refv)
      u32 im[32];for(int i=0;i<k;i++)im[i]=1u<<to[i];
      for(int v=0;v<n;v++){u32 full=v|((__builtin_popcount(v)&1)<<(k-1)),r=cx;for(int i=0;i<k;i++)if(full>>i&1)r^=im[i];
        r^=0;if(__builtin_popcount(r)&1){fprintf(stderr,"parity\n");abort();}out[v]=r&(n-1);}}
  }
};
static Coord mergeC(const vector<Coord>&sub){Coord q;q.kind=3;q.type=sub[0].type;q.t=-1;q.sub=sub;int k=sub.size();long raw=1;for(auto&x:sub)raw*=x.n;assert(raw<(1l<<31)&&k<=12);q.rk.assign(raw,-1);
  array<u8,12> t{};long r=0;function<void(int)> rec=[&](int j){if(j==k){q.rk[r]=q.tup.size();q.tup.push_back(t);return;}
    for(int v=0;v<sub[j].n;v++){int x=sub[j].val[v];bool bad=false;for(int i=0;i<j;i++){int y=sub[i].val[t[i]];if(x==y||(q.type==2&&G.partner[x]==y))bad=true;}if(bad)continue;t[j]=v;long r0=r;r=r*sub[j].n+v;rec(j+1);r=r0;}};rec(0);
  q.n=q.tup.size();long s=0;for(auto&x:sub)s=s*x.n+x.start;q.start=q.rk[s];return q;}
// Words that turn other faces too but leave every piece outside <S> in place (from macgen, checked here). They lie in <S>, so they are legal generators whose cost is their length.
static vector<int> macros(u32 S){
  static map<u32,vector<int>> memo;auto mi=memo.find(S);if(mi!=memo.end())return mi->second;vector<int> r;
  int lim[9]={0,0,0,15,13,10,9,0,0};if(const char*e=getenv("MF"))sscanf(e,"%d,%d,%d,%d,%d,%d",lim+3,lim+4,lim+5,lim+6,lim+7,lim+8);
  char fn[99];sprintf(fn,"mac/%08x.txt",S);if(access(fn,R_OK)){char cmd[199];sprintf(cmd,"./macgen %08x >/dev/null",S);if(system(cmd)){fprintf(stderr,"macgen failed\n");abort();}}
  Orb o=orbits(S);ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);vector<u8> w;int x;while(is>>x)w.push_back(x);Pm p;iota(p.begin(),p.end(),0);for(u8 m:w)p=Geo::mul(G.mv[m],p);int n=0;for(int i=0;i<180;i++){n+=p[i]!=i;if(!o.mov[i]&&p[i]!=i){fprintf(stderr,"bad macro\n");abort();}}
    // when <S> cannot flip edges, a word that flips one is not in <S>
    bool cls=true;for(int i=0;i<180;i++)if(o.mov[i]&&o.id[p[i]]!=o.id[i])cls=false;if(!cls)continue;
    if(w.size()>8||n>lim[w.size()])continue;r.push_back(G.mv.size());G.mv.push_back(p);G.mf.push_back(100);WT.push_back(w.size());WORD.push_back(w);}
  return memo[S]=r;}
struct Stage{u32 S,S2;vector<Coord> c;vector<int> mvs;Orb o,o2;double valid;
  Stage(u32 S_,u32 S2_):S(S_),S2(S2_){
    assert((S2&~S)==0);o=orbits(S);o2=orbits(S2);bool f=flips(o),f2=flips(o2);valid=1;
    for(size_t m=0;m<88;m++)if(S>>G.mf[m]&1)mvs.push_back(m);
    for(int m:macros(S))mvs.push_back(m);
    bool orient=false; if(f&&!f2){for(int i=120;i<180;i++)if(o2.mov[i])orient=true;}
    for(int ty=0;ty<3;ty++){
      vector<int> fr;int rem=0,tot=0;
      for(int i=ty*60;i<ty*60+60;i++){if(!o.mov[i])continue;if(ty==2){if(f){if(G.partner[i]<i)continue;}else{int r=-1;for(int j=120;j<180;j++)if(o.mov[j]){r=o.id[j];break;}if(o.id[i]!=r)continue;}}
        tot++;if(o2.mov[i])rem++;else fr.push_back(i);}
      // with nothing left and only even permutations, the last two are forced
      int ntr=fr.size(); if(rem==0&&tot>=3){ntr=tot-2;if(ty==2&&f){ntr=tot;} }
      for(int k=0;k<ntr;k++){Coord q;q.type=ty;q.t=fr[k];q.kind=(ty==2&&orient)?1:0;q.pos.fill(-1);
        if(q.kind==0){for(int i=0;i<180;i++)if(o.mov[i]&&o.id[i]==o.id[q.t]){q.pos[i]=q.val.size();q.val.push_back(i);}}
        else for(int i=120;i<180;i++)if(o.mov[i]&&G.partner[i]>i){q.pos[i]=q.val.size();q.val.push_back(i);}
        q.n=q.val.size();q.start=q.pos[q.kind?min(q.t,G.partner[q.t]):q.t];c.push_back(q);
        valid*=(ty==2&&q.kind==0&&f)?q.n-2*k:q.n-k;}
      if(ty==2&&f&&rem==0&&tot)valid/=2*2; // parity of places and of flips
    }
    if(orient){ // good stickers: one orbit of S2 on moving edges, canonical sticker on frozen ones
      Coord q;q.kind=2;q.type=3;q.t=-1;q.pos.fill(-1);int r=-1;for(int j=120;j<180;j++)if(o2.mov[j]){r=o2.id[j];break;}
      base=0;for(int i=120;i<180;i++)if(o.mov[i]&&G.partner[i]>i){q.pos[i]=q.ed.size();q.ed.push_back(i);}
      for(int i:q.ed)if(o2.mov[i]&&o2.id[i]!=r)base|=1u<<q.pos[i];
      q.n=1<<(q.ed.size()-1);if(__builtin_popcount(base)&1)oddbase=true;q.start=base&(q.n-1);
      if(oddbase){ // recolour one frozen edge so that the reference vector is even
        bool done=false;for(int i:q.ed)if(!o2.mov[i]&&!done){base^=1u<<q.pos[i];done=true;}
        if(!done){fprintf(stderr,"no frozen edge\n");abort();}q.start=base&(q.n-1);}
      c.push_back(q);valid*=q.n;}
  }
  void merge(int lim){vector<Coord> r;size_t i=0;while(i<c.size()){if(c[i].kind==2){r.push_back(c[i++]);continue;}vector<Coord> g{c[i]};double v=c[i].n;size_t j=i+1;
      while(j<c.size()&&c[j].type==c[i].type&&c[j].kind==c[i].kind){double w=v*(c[j].n-(j-i)*(c[i].type==2&&c[i].kind==0&&flips(o)?2:1));if(w>lim)break;v=w;g.push_back(c[j++]);}
      r.push_back(mergeC(g));i=j;}c=r;}
  u32 base=0;bool oddbase=false;
  double raw()const{double r=1;for(auto&q:c)r*=q.n;return r;}
};
template<class T>T*big(u64 n){void*p=mmap(0,n*sizeof(T),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){perror("mmap");abort();}madvise(p,n*sizeof(T),MADV_HUGEPAGE);return(T*)p;}
template<class F>void par(u64 n,u64 chunk,F f){atomic<u64> nx{0};vector<thread> t;for(int i=0;i<NT;i++)t.emplace_back([&,i]{for(;;){u64 a=nx.fetch_add(chunk);if(a>=n)break;f(a,min(n,a+chunk),i);}});for(auto&x:t)x.join();}
// Depth table, 1 byte per raw index. 255 never reached.
struct Table{Stage st;int k,kh;u64 N,NL,NH;vector<u64> mul;u8*d=0;vector<u64> hist;int maxd=0;
  vector<vector<int>> tb; // tb[m][...]
  Table(u32 S,u32 S2,u64 lomax=300000):st(S,S2){st.merge(250000);k=st.c.size();mul.assign(k,1);
    // order coordinates: low half filled up to lomax
    N=1;NL=1;kh=k;for(int i=k-1;i>=0;i--){mul[i]=N;N*=st.c[i].n;if(N<=lomax){NL=N;kh=i;}}NH=N/NL;}
  void build(bool verbose=true){
    d=big<u8>(N);memset(d,255,0);int M=st.mvs.size();
    // delta tables for low half and high half
    vector<int> loD(NL*M);vector<vector<int>> act(M*k);
    for(int m=0;m<M;m++)for(int j=0;j<k;j++){act[m*k+j].resize(st.c[j].n);st.c[j].act(G.mv[st.mvs[m]],act[m*k+j].data());vector<char> hit(st.c[j].n);for(int v:act[m*k+j]){if(v<0||v>=st.c[j].n||hit[v]){fprintf(stderr,"generator is not a permutation of the stage\n");abort();}hit[v]=1;}}
    par(NL,1024,[&](u64 a,u64 b,int){for(u64 l=a;l<b;l++)for(int m=0;m<M;m++){long s=0;for(int j=kh;j<k;j++){int v=l/mul[j]%st.c[j].n;s+=((long)act[m*k+j][v]-v)*(long)mul[j];}loD[l*M+m]=s;}});
    // list of moves that do something on each low index
    vector<u32> ls(NL+1);vector<pair<u16,int>> ll;for(u64 l=0;l<NL;l++){ls[l]=ll.size();for(int m=0;m<M;m++)if(loD[l*M+m])ll.push_back({(u16)m,loD[l*M+m]});}ls[NL]=ll.size();
    vector<char> loBad(NL,0);auto coll=[&](u64 idx,int a,int b,bool lo){for(int i=a;i<b;i++)for(int j=i+1;j<b;j++){auto&p=st.c[i];auto&q=st.c[j];if(p.type!=q.type||p.kind==2)continue;int a1=idx/mul[i]%p.n,b1=idx/mul[j]%q.n;for(size_t u=0;u<p.sub.size();u++)for(size_t w=0;w<q.sub.size();w++){int x=p.sub[u].val[p.tup[a1][u]],y=q.sub[w].val[q.tup[b1][w]];if(x==y||(p.type==2&&G.partner[x]==y))return true;}}return false;};
    par(NL,1024,[&](u64 a,u64 b,int){for(u64 l=a;l<b;l++)loBad[l]=coll(l,kh,k,true);});
    // cross collisions: per hi, forbidden low values per coordinate, as a table on demand
    par(NH,1,[&](u64 a,u64 b,int){vector<char> bad(NL);for(u64 h=a;h<b;h++){u8*r=d+h*NL;if(coll(h*NL,0,kh,false)){memset(r,254,NL);continue;}
        copy(loBad.begin(),loBad.end(),bad.begin());
        for(int j=kh;j<k;j++)for(int i=0;i<kh;i++){auto&p=st.c[i];auto&q=st.c[j];if(p.type!=q.type||p.kind==2)continue;int a1=h*NL/mul[i]%p.n;u64 per=mul[j]*q.n;for(int v=0;v<q.n;v++){bool f=false;for(size_t u=0;u<p.sub.size()&&!f;u++){int x=p.sub[u].val[p.tup[a1][u]];for(size_t w=0;w<q.sub.size();w++){int y=q.sub[w].val[q.tup[v][w]];if(x==y||(p.type==2&&G.partner[x]==y)){f=true;break;}}}if(f)for(u64 s=v*mul[j];s<NL;s+=per)memset(&bad[s],1,mul[j]);}}
        for(u64 l=0;l<NL;l++)r[l]=bad[l]?254:255;}});
    u64 s0=0;for(int j=0;j<k;j++)s0+=mul[j]*st.c[j].start;assert(d[s0]==255);d[s0]=0;hist={1};
    u64 un=0;{atomic<u64> u{0};par(NH,1,[&](u64 a,u64 b,int){u64 c=0;for(u64 i=a*NL;i<b*NL;i++)c+=d[i]==255;u+=c;});un=u;}
    if(verbose)printf("  valid %.0f counted %llu raw %llu\n",st.valid,(unsigned long long)un+1,(unsigned long long)N);
    vector<u8> wt;int wmax=1;for(int m:st.mvs){wt.push_back(WT[m]);wmax=max(wmax,(int)WT[m]);}
    auto lower=[&](u8*z,u8 v){u8 o=__atomic_load_n(z,__ATOMIC_RELAXED);while(o>v&&o!=254)if(__atomic_compare_exchange_n(z,&o,v,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED))break;};
    hist.clear();int idle=0;for(int dep=0;idle<wmax;dep++){atomic<u64> cnt{0};
      par(NH,1,[&](u64 a,u64 b,int){u64 c=0;vector<pair<int,long>> hm;vector<long> hd(M);
        for(u64 h=a;h<b;h++){u8*r=d+h*NL;if(!memchr(r,dep,NL))continue;
          hm.clear();for(int m=0;m<M;m++){long s=0;for(int j=0;j<kh;j++){int v=h*NL/mul[j]%st.c[j].n;s+=((long)act[m*k+j][v]-v)*(long)mul[j];}hd[m]=s;if(s)hm.push_back({m,s});}
          for(u8*q=r;(q=(u8*)memchr(q,dep,r+NL-q));q++){u64 l=q-r;const int*L=&loD[l*M];c++;
            for(auto&x:hm)lower(q+x.second+L[x.first],dep+wt[x.first]);
            for(u32 e=ls[l];e<ls[l+1];e++)if(!hd[ll[e].first])lower(q+ll[e].second,dep+wt[ll[e].first]);}}
        cnt+=c;});
      un-=cnt;hist.push_back(cnt);idle=cnt?0:idle+1;if(verbose){printf("  %d %llu\n",dep,(unsigned long long)cnt);fflush(stdout);}}
    un+=1;while(hist.back()==0)hist.pop_back();hist.push_back(0);
    hist.pop_back();maxd=hist.size()-1;
    if(verbose)printf("  max %d unreached %llu\n",maxd,(unsigned long long)un);}
};
