// mac S : words of length 3..6 in the whole puzzle that lie in <S> without staying in S, with few moved points -> mac/S.txt
#include "geo.h"
static Geo G;
int main(int c,char**v){for(int ai=1;ai<c;ai++){u32 S=strtoul(v[ai],0,16);
 int msup[7]={0,0,0,40,40,10,9};if(getenv("S5"))msup[5]=atoi(getenv("S5"));if(getenv("S6"))msup[6]=atoi(getenv("S6"));int LL=getenv("LL")?atoi(getenv("LL")):3;
 bool mv[180]={};for(int m=0;m<88;m++)if(S>>G.mf[m]&1)for(int i=0;i<180;i++)if(G.mv[m][i]!=i)mv[i]=true;vector<int> fr;for(int i=0;i<180;i++)if(!mv[i])fr.push_back(i);
 struct W{Pm p;u8 w[3];u8 l;bool in;u64 k;};vector<W> w;W z0{};iota(z0.p.begin(),z0.p.end(),0);z0.in=true;w.push_back(z0);
 auto H=[&](const Pm&p,bool all){u64 h=1469598103934665603ull;if(all)for(int i=0;i<180;i++)h=(h^p[i])*1099511628211ull,h^=h>>29;else for(int x:fr)h=(h^p[x])*1099511628211ull,h^=h>>29;return h;};
 unordered_set<u64> seen{H(z0.p,true)};size_t a=0;for(int l=1;l<=LL;l++){size_t e=w.size();for(;a<e;a++)for(int m=0;m<88;m++){W q=w[a];if(l>1&&G.mf[q.w[l-2]]==G.mf[m])continue;q.p=Geo::mul(G.mv[m],w[a].p);if(!seen.insert(H(q.p,true)).second)continue;q.w[l-1]=m;q.l=l;q.in=w[a].in&&(S>>G.mf[m]&1);w.push_back(q);}}
 for(auto&x:w)x.k=H(x.p,false);u64 triv=w[0].k;vector<int> o(w.size());iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return w[x].k!=w[y].k?w[x].k<w[y].k:x<y;});
 // group; inside a group a^-1 b fixes the frozen points
 vector<pair<size_t,size_t>> gr;for(size_t i=0;i<o.size();){size_t j=i;while(j<o.size()&&w[o[j]].k==w[o[i]].k)j++;if(j-i>1&&w[o[i]].k!=triv)gr.push_back({i,j});i=j;}
 mutex mu;map<Pm,pair<int,array<u8,6>>> res;atomic<size_t> nx{0};vector<thread> th;for(int t=0;t<4;t++)th.emplace_back([&]{map<Pm,pair<int,array<u8,6>>> r;for(;;){size_t q=nx++;if(q>=gr.size())break;for(size_t i=gr[q].first;i<gr[q].second;i++){auto&A=w[o[i]];for(size_t j=gr[q].first;j<gr[q].second;j++)if(i!=j){auto&B=w[o[j]];int L=A.l+B.l;if(L<3)continue;int n=0;for(int x=0;x<180&&n<=msup[L];x++)n+=A.p[x]!=B.p[x];if(n>msup[L])continue;
     Pm ia;for(int x=0;x<180;x++)ia[A.p[x]]=x;Pm u=Geo::mul(ia,B.p);array<u8,6> wd{};int k=0;for(int x=0;x<B.l;x++)wd[k++]=B.w[x];for(int x=A.l-1;x>=0;x--)wd[k++]=G.inv[A.w[x]];auto it=r.find(u);if(it==r.end()||it->second.first>L||(it->second.first==L&&wd<it->second.second))r[u]={L,wd};}}}
     lock_guard<mutex> g(mu);for(auto&x:r){auto it=res.find(x.first);if(it==res.end()||it->second>x.second)res[x.first]=x.second;}});for(auto&t:th)t.join();
 // drop those equal to short words of S itself
 unordered_map<u64,int> ins;for(auto&x:w)if(x.in)ins[H(x.p,true)]=x.l;
 char fn[99];sprintf(fn,"mac/%08x.txt",S);FILE*f=fopen(fn,"w");map<pair<int,int>,int> st;for(auto&x:res){auto it=ins.find(H(x.first,true));if(it!=ins.end()&&it->second<=x.second.first)continue;int n=0;for(int i=0;i<180;i++)n+=x.first[i]!=i;for(int k=0;k<x.second.first;k++)fprintf(f,"%d ",x.second.second[k]);fprintf(f,"\n");st[{x.second.first,n}]++;}fclose(f);
 printf("%08x:",S);for(auto&x:st)printf(" %d/%d:%d",x.first.first,x.first.second,x.second);puts("");}}
