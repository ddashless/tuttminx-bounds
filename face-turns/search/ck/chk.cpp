// chk chainfile i tries : checks every value of link i. Claim: a position whose stage i part is x needs at most V_i(x) moves.
// Shown by one of: (1) depth(x) + max V_(i+1) <= V_i(x); (2) a turn to x' with V_i(x') + cost <= V_i(x) (V falls, so no circle);
// (3) solutions w_1.. of x such that for every state y of stage i+1 some w has |w| + V_(i+1)(state after w) <= V_i(x).
// V_i comes from a file and is not trusted. V_(i+1) must have passed before (its file is ck/OK_*), the last stage uses depths computed here.
#include "lay.h"
using namespace ck;
static const int NT=4;
template<class X>X*big(u64 n){void*p=mmap(0,n*sizeof(X)+64,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){perror("mmap");abort();}madvise(p,n*sizeof(X),MADV_HUGEPAGE);return(X*)p;}
template<class F>void par(u64 n,u64 z,F f){atomic<u64> nx{0};vector<thread> t;for(int i=0;i<NT;i++)t.emplace_back([&,i]{for(;;){u64 a=nx.fetch_add(z);if(a>=n)break;f(a,min(n,a+z),i);}});for(auto&x:t)x.join();}
static u8*rd(const string&fn,u64 N,int&base){FILE*f=fopen(fn.c_str(),"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=N){printf("bad file %s\n",fn.c_str());exit(1);}base=h[1];u8*d=big<u8>(N);for(u64 i=0;i<N;){u64 n=fread(d+i,1,min<u64>(N-i,1<<28),f);if(!n)exit(1);i+=n;}fclose(f);return d;}
static void wr(const string&fn,const u8*d,u64 N,int base){FILE*f=fopen((fn+".t").c_str(),"wb");u64 h[2]={N,(u64)base};fwrite(h,8,2,f);for(u64 i=0;i<N;){u64 n=fwrite(d+i,1,min<u64>(N-i,1<<28),f);if(!n)exit(1);i+=n;}fclose(f);rename((fn+".t").c_str(),fn.c_str());}
static string nm(const char*p,u32 S){char b[40];sprintf(b,"ck/%s_%08x",p,S);return b;}
struct Stage{Lay L;vector<Perm> g;vector<int> w;int G=0;vector<vector<u32>> tab;u8*d=0;int mx=0;u64 cnt=0;vector<u64> hist;
  Stage(const vector<u32>&C,int i):L(C[i],C[i+1]){vector<Lay> up;for(int j=0;j<i;j++)up.emplace_back(C[j],C[j+1]);
    auto add=[&](const Perm&p,int c){g.push_back(p);w.push_back(c);};
    for(int m=0;m<88;m++)if(C[i]>>MM().face[m]&1){for(auto&u:up)if(u.index(MM().p[m])!=u.start){printf("a turn moves a finished piece\n");exit(1);}add(MM().p[m],1);}
    // detours: words over all 88 turns that keep the solved state of every earlier stage, so they belong to the group of positions left here
    char fn[60];sprintf(fn,"mac/%08x.txt",C[i]);ifstream f(fn);string l;set<Perm> seen;int skip=0;while(getline(f,l)){istringstream s(l);Perm p;iota(p.begin(),p.end(),0);int x,n=0;while(s>>x){p=then(p,MM().p.at(x));n++;}int m=0;for(int j=0;j<180;j++)m+=p[j]!=j;if(!((n==3&&m<=15)||(n==4&&m<=12)))continue;bool ok=true;for(auto&u:up)if(u.index(p)!=u.start)ok=false;if(!ok){skip++;continue;}add(p,n);}
    G=g.size();int K=L.ch.size();tab.resize(K+1);
    for(int c=0;c<K;c++){auto&q=L.ch[c];tab[c].resize((size_t)q.n*G);par(G,1,[&](u64 a,u64 b,int){for(u64 m=a;m<b;m++)for(u32 v=0;v<q.n;v++){long r=0;for(size_t j=0;j<q.pt.size();j++){int x=L.spot(q.pt[j],g[m][q.tup[v][j]]);int z=-1;auto&vv=q.val[j];z=lower_bound(vv.begin(),vv.end(),x)-vv.begin();if(z>=(int)vv.size()||vv[z]!=x){printf("piece leaves its places\n");exit(1);}r+=z*(long)q.mul[j];}if(q.rk[r]<0)abort();tab[c][(size_t)v*G+m]=q.rk[r]*L.mul[c];}});}
    if(L.vec){tab[K].resize((size_t)L.vm*G);for(int m=0;m<G;m++){u32 im[32],cx;vb(g[m],im,cx);for(u32 v=0;v<L.vm;v++){u32 r=cx;for(u32 z=v;z;z&=z-1)r^=im[__builtin_ctz(z)];tab[K][(size_t)v*G+m]=r;}}}
    printf("stage %08x to %08x: numbers %llu turns and detours %d (%d words refused)\n",C[i],C[i+1],(unsigned long long)L.N,G,skip);}
  void vb(const Perm&p,u32*im,u32&cx)const{cx=0;for(int e=0;e<L.nb;e++){int s=p[L.good[e]],t=L.bit[s];if(t<0){printf("edge leaves its places\n");exit(1);}im[e]=1u<<t;if(s!=L.good[t])cx|=1u<<t;}}
  void nbr(u64 x,u32*__restrict y)const{int K=L.ch.size();memset(y,0,4*G);for(int c=0;c<K+(L.vec?1:0);c++){u64 v=c<K?x/L.mul[c]%L.ch[c].n:x%L.vm;const u32*__restrict t=&tab[c][v*G];for(int m=0;m<G;m++)y[m]+=t[m];}}
  void bfs(){d=big<u8>(L.N);memset(d,255,L.N);d[L.start]=0;int last=0;for(int a=0;a<=last;a++){atomic<u64> n{0};atomic<int> la{last};
      par(L.N,1<<16,[&](u64 p,u64 q,int){vector<u32> y(G*8);u64 xs[8];int k=0;u64 c=0;int l=0;auto fl=[&]{for(int i=0;i<k;i++)for(int m=0;m<G;m++){u8*z=d+y[i*G+m];u8 t=a+w[m],o=__atomic_load_n(z,__ATOMIC_RELAXED);while(t<o){if(__atomic_compare_exchange_n(z,&o,t,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED)){l=max(l,(int)t);break;}}}k=0;};
        for(u64 x=p;x<q;x++){if(d[x]!=a)continue;c++;xs[k]=x;nbr(x,&y[k*G]);for(int m=0;m<G;m++)_mm_prefetch((const char*)d+y[k*G+m],_MM_HINT_T0);if(++k==8)fl();}fl();n+=c;int o=la;while(l>o&&!la.compare_exchange_weak(o,l));});
      last=la;hist.push_back(n);cnt+=n;if(n)mx=a;}}
};
struct Y{u8 l[16];u32 v;};
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<u32> C;{ifstream f(v[1]);string s;while(f>>s)C.push_back(strtoul(s.c_str(),0,16));}int i=atoi(v[2]),lim=atoi(v[3]);int n=C.size();
  if(i==n-2){Stage A(C,i);A.bfs();wr(nm("OK",C[i]),A.d,A.L.N,0);printf("CHECKED last %08x states %llu max %d time %.0f\n",C[i],(unsigned long long)A.cnt,A.mx,el());return 0;}
  Stage A(C,i);A.bfs();printf("states %llu deepest %d time %.0f\n",(unsigned long long)A.cnt,A.mx,el());
  Lay B(C[i+1],C[i+2]);int bm,ba;u8*VM=rd(nm("OK",C[i+1]),B.N,bm),*V=rd(nm("V",C[i]),A.L.N,ba);int G=A.G;const u8*d=A.d;
  // all turns and detours of the next stage must keep this stage solved (its group is what is left)
  for(int m=0;m<88;m++)if(C[i+1]>>MM().face[m]&1&&A.L.index(MM().p[m])!=A.L.start){printf("next stage breaks this one\n");return 1;}
  vector<u64> hm(256);for(u64 y=0;y<B.N;y++)hm[VM[y]]++;int mm=0;for(int t=0;t<255;t++)if(hm[t])mm=t;
  int lo=999,hi=0;for(u64 x=0;x<A.L.N;x++)if(d[x]!=255){if(V[x]==255){printf("no claim for a state\n");return 1;}lo=min<int>(lo,V[x]);hi=max<int>(hi,V[x]);}
  u8*pv=big<u8>(A.L.N/8+1); // shown by a search in an earlier round; stays true, since V_(i+1) is fixed and V_i only rises
  for(int round=0;;round++){
  vector<vector<u32>> rest(NT);atomic<u64> e1{0},e2{0};
  par(A.L.N,1<<14,[&](u64 p,u64 q,int id){vector<u32> y(G);u64 a1=0,a2=0;for(u64 x=p;x<q;x++){if(d[x]==255)continue;int T=ba+V[x]-bm;if(d[x]+mm<=T||pv[x>>3]>>(x&7)&1){a1++;continue;}A.nbr(x,y.data());bool ok=false;for(int m=0;m<G;m++)_mm_prefetch((const char*)V+y[m],_MM_HINT_T0);for(int m=0;m<G&&!ok;m++)ok=V[y[m]]!=255&&V[y[m]]+A.w[m]<=V[x];if(ok)a2++;else rest[id].push_back(x);}e1+=a1;e2+=a2;});
  vector<u32> R;for(auto&r:rest)R.insert(R.end(),r.begin(),r.end());int tm=mm;vector<u64> ht(256);for(u32 x:R){int t=ba+V[x]-bm-d[x];if(t<0){printf("claim below depth\n");return 1;}tm=min(tm,t);ht[t]++;}
  u64 nl=0;for(int t=tm+1;t<=mm;t++)nl+=hm[t];printf("round %d: plain %llu by a neighbour %llu to search %zu, hard states of the next stage %llu, time %.0f\n",round,(unsigned long long)e1,(unsigned long long)e2,R.size(),(unsigned long long)nl,el());
  if(nl>200000000){printf("list too long\n");return 1;}
  // list of next-stage states, highest values first
  vector<Y> Ls(nl);{vector<atomic<u64>> at(256);u64 s=0;for(int t=mm;t>tm;t--){at[t]=s;s+=hm[t];}
    par(B.N,1<<16,[&](u64 p,u64 q,int){for(u64 y=p;y<q;y++){int t=VM[y];if(t==255||t<=tm)continue;Y z{};int k=0;for(size_t e=0;e<B.ch.size();e++){auto&u=B.ch[e].tup[y/B.mul[e]%B.ch[e].n];for(size_t j=0;j<B.ch[e].pt.size();j++)z.l[k++]=u[j];}z.v=B.vec?y%B.vm:0;Ls[at[t]++]=z;}});}
  vector<u64> pre(257);for(int t=mm;t>tm;t--)pre[t]=pre[t+1]+hm[t]; // pre[t]: number with value >= t
  Moving mb(C[i+1]);int K=B.ch.size();
  atomic<u64> walks{0},work{0};vector<vector<u32>> fail(NT);atomic<u64> dn{0};mutex mu;double lp=el();
  par(R.size(),R.size()>4096?64:1,[&](u64 p,u64 q,int id){mt19937_64 rg(p*1000003+17+round);vector<u32> y(G);vector<int> gd;vector<Perm> seen;vector<Y> cur,nx;u64 wk=0,wn=0;
    auto walk=[&](u64 x,int r,Perm&o)->bool{int ms[80],k=0;while(r>0){A.nbr(x,y.data());for(int m=0;m<G;m++)_mm_prefetch((const char*)d+y[m],_MM_HINT_T0);gd.clear();for(int m=0;m<G;m++)if(A.w[m]<=r&&d[y[m]]<=r-A.w[m])gd.push_back(m);if(gd.empty())return false;int m=gd[rg()%gd.size()];ms[k++]=m;r-=A.w[m];x=y[m];}
      if(d[x])return false;iota(o.begin(),o.end(),0);for(int j=0;j<k;j++)o=then(o,A.g[ms[j]]);return true;};
    for(u64 s=p;s<q;s++){u32 x=R[s];int T=ba+V[x]-bm,a=d[x];Perm w1,inv;if(!walk(x,a,w1)){printf("no way down\n");exit(1);}for(int j=0;j<180;j++)inv[w1[j]]=j;seen.assign(1,w1);
      const Y*src=Ls.data();u64 m=pre[T-a+1];bool ok=m==0;
      for(int tr=1;tr<=20*lim&&!ok;tr++){int e=tr<8&&a?0:rg()%(min(tr>lim?7:4,1+tr/8)+1);Perm w;if(a+e==0||!walk(x,a+e,w))continue;if(find(seen.begin(),seen.end(),w)!=seen.end())continue;seen.push_back(w);wk++;
        int t=T-a-e;if(t<0)continue;if(t>=mm){ok=true;break;}Perm u=then(inv,w); // state after w1 -> state after w
        u32 tb[16][180];u32 vt[4][256];int k=0;for(int e=0;e<K;e++)for(size_t j=0;j<B.ch[e].pt.size();j++,k++){auto&vv=B.ch[e].val[j];for(size_t z=0;z<vv.size();z++){int l=B.spot(B.ch[e].pt[j],u[vv[z]]);auto it=lower_bound(vv.begin(),vv.end(),l);if(it==vv.end()||*it!=l){printf("not in the next group\n");exit(1);}tb[k][vv[z]]=(it-vv.begin())*B.ch[e].mul[j];}}
        if(B.vec){u32 im[32]={},cx=0;for(int b=0;b<B.nb;b++){int g=u[B.good[b]],t2=B.bit[g];if(t2<0)exit(1);im[b]=1u<<t2;if(g!=B.good[t2])cx|=1u<<t2;}for(int h=0;h<4;h++)for(int z=0;z<256;z++){u32 r=h?0:cx;for(int b=0;b<8;b++)if(z>>b&1&&8*h+b<32)r^=im[8*h+b];vt[h][z]=r;}}
        nx.clear();wn+=m;u32 ix[64];for(u64 f=0;f<m;f+=64){u64 g=min(m,f+64);for(u64 h=f;h<g;h++){const Y&z=src[h];u32 r=0;int k=0;for(int e=0;e<K;e++){u32 o=0;for(size_t j=0;j<B.ch[e].pt.size();j++,k++)o+=tb[k][z.l[k]];int rk=B.ch[e].rk[o];if(rk<0){printf("bad state\n");exit(1);}r+=rk*(u32)B.mul[e];}if(B.vec)r+=vt[0][z.v&255]^vt[1][z.v>>8&255]^vt[2][z.v>>16&255]^vt[3][z.v>>24];ix[h-f]=r;_mm_prefetch((const char*)VM+r,_MM_HINT_T0);}
          for(u64 h=f;h<g;h++){int t3=VM[ix[h-f]];if(t3==255){printf("unreached state\n");exit(1);}if(t3>t)nx.push_back(src[h]);}}
        cur.swap(nx);src=cur.data();m=cur.size();ok=m==0;}
      if(!ok)fail[id].push_back(x);else __atomic_fetch_or(pv+(x>>3),(u8)(1<<(x&7)),__ATOMIC_RELAXED);}
    walks+=wk;work+=wn;u64 z=dn+=q-p;if(el()-lp>120){lock_guard<mutex> g(mu);if(el()-lp>120){lp=el();printf("  %llu of %zu, time %.0f\n",(unsigned long long)z,R.size(),lp);}}});
  u64 nf=0;for(auto&f:fail)for(u32 x:f){V[x]++;nf++;}
  printf("searched %zu solutions %.1f each, not shown %llu, time %.0f\n",R.size(),(double)walks/max<size_t>(1,R.size()),(unsigned long long)nf,el());
  if(!nf)break;if(round>12){printf("too many rounds\n");return 1;}}
  hi=0;for(u64 x=0;x<A.L.N;x++)if(d[x]!=255)hi=max<int>(hi,V[x]);
  wr(nm("OK",C[i]),V,A.L.N,ba);printf("CHECKED %08x %08x states %llu V %d..%d time %.0f\n",C[i],C[i+1],(unsigned long long)A.cnt,ba+lo,ba+hi,el());}
