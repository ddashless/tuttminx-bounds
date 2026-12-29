// Separate check of the linked stages. Uses only ck/moves.txt (written by pts.py from the solid in space), the chain, and words from mac/. No code from the main program.
#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
namespace ck{
using namespace std;typedef unsigned char u8;typedef uint32_t u32;typedef uint64_t u64;typedef array<u8,180> Perm; // p[location]=new location
struct Moves{int par[180];vector<Perm> p;vector<int> face;
  Moves(){ifstream f("ck/moves.txt");for(int i=0;i<180;i++)f>>par[i];int F;while(f>>F){Perm q;for(int i=0;i<180;i++){int x;f>>x;q[i]=x;}p.push_back(q);face.push_back(F);}if(p.size()!=88)abort();}};
inline Moves&MM(){static Moves m;return m;}
inline Perm then(const Perm&a,const Perm&b){Perm r;for(int i=0;i<180;i++)r[i]=b[a[i]];return r;} // a first, then b
struct Moving{bool mv[180]={};int cls[180];bool flip=false;
  Moving(u32 S){for(int i=0;i<180;i++)cls[i]=i;for(bool c=true;c;){c=false;for(int m=0;m<88;m++)if(S>>MM().face[m]&1)for(int i=0;i<180;i++){int j=MM().p[m][i];if(i==j)continue;mv[i]=true;int z=min(cls[i],cls[j]);if(cls[i]!=z||cls[j]!=z){cls[i]=cls[j]=z;c=true;}}}
    for(int i=120;i<180;i++)if(mv[i]&&cls[i]==cls[MM().par[i]])flip=true;}};
struct Chunk{vector<int> pt;vector<vector<int>> val;vector<int> mul;vector<int> rk;vector<array<u8,16>> tup;u32 n=0;}; // tup: locations
struct Lay{u32 S,T;vector<Chunk> ch;vector<int> pts;int k=0;bool edge=false; // edge: middle edges are followed by place, with one flip bit per place
  bool vec=false;int nb=0;int bit[180];int good[32],place[32];vector<u64> mul;u64 N=1;u64 vm=1;u64 start=0;
  Lay(u32 S_,u32 T_,int lim=250000):S(S_),T(T_){Moving a(S),b(T);auto&par=MM().par;vec=false;bool mid=false;for(int i=120;i<180;i++)mid|=b.mv[i];vec=a.flip&&!b.flip&&mid;edge=vec;
    for(int ty=0;ty<3;ty++){vector<int> fr;int tot=0,left=0,r=-1;for(int i=120;i<180&&r<0;i++)if(a.mv[i])r=a.cls[i];
      for(int i=60*ty;i<60*ty+60;i++)if(a.mv[i]){if(ty==2&&(a.flip?par[i]<i:a.cls[i]!=r))continue;tot++;if(b.mv[i])left++;else fr.push_back(i);}
      if(!left&&tot>=3&&!(ty==2&&a.flip))fr.resize(tot-2);
      size_t i=0;while(i<fr.size()){Chunk c;double z=1;while(i<fr.size()){vector<int> v;int t=fr[i];for(int j=60*ty;j<60*ty+60;j++)if(a.mv[j]&&(ty==2&&edge?j<par[j]:a.cls[j]==a.cls[t]))v.push_back(j);
            double q=z*(v.size()-(double)c.pt.size()*(ty==2&&!edge&&a.flip?2:1));if(!c.pt.empty()&&q>lim)break;z=q;c.pt.push_back(t);c.val.push_back(v);i++;}
          int m=c.pt.size();c.mul.assign(m,1);long raw=1;for(int j=m-1;j>=0;j--){c.mul[j]=raw;raw*=c.val[j].size();}if(raw>2000000000l)abort();c.rk.assign(raw,-1);
          array<u8,16> t{};function<void(int,long)> rec=[&](int j,long q){if(j==m){c.rk[q]=c.n++;c.tup.push_back(t);return;}for(size_t e=0;e<c.val[j].size();e++){int x=c.val[j][e];bool bad=false;for(int l=0;l<j;l++)if(t[l]==x||par[t[l]]==x)bad=true;if(bad)continue;t[j]=x;rec(j+1,q+(long)e*c.mul[j]);}};rec(0,0);
          for(int p:c.pt)pts.push_back(p);ch.push_back(c);}}
    if(vec){int r=-1,odd=0;for(int i=120;i<180&&r<0;i++)if(b.mv[i])r=b.cls[i];fill(bit,bit+180,-1);
      for(int i=120;i<180;i++)if(a.mv[i]&&i<par[i]){good[nb]=i;if(b.mv[i]&&b.cls[i]!=r){good[nb]=par[i];odd^=1;}place[nb]=i;bit[i]=bit[par[i]]=nb;nb++;}
      if(odd)for(int e=0;e<nb;e++)if(!b.mv[place[e]]){good[e]=par[good[e]];break;}
      vm=1ull<<nb;}
    k=pts.size();if(k>16)abort();mul.assign(ch.size(),1);N=vm;for(int c=ch.size()-1;c>=0;c--){mul[c]=N;N*=ch[c].n;}if(N>=(1ull<<32)){fprintf(stderr,"too big\n");abort();}
    Perm id;iota(id.begin(),id.end(),0);start=index(id);}
  int spot(int p,int x)const{return edge&&p>=120?min(x,MM().par[x]):x;}
  // index of the position in which the piece from place i is at g[i]
  u64 index(const Perm&g)const{u64 r=0;for(size_t c=0;c<ch.size();c++){long q=0;for(size_t j=0;j<ch[c].pt.size();j++){int p=ch[c].pt[j],x=spot(p,g[p]);auto&v=ch[c].val[j];auto it=find(v.begin(),v.end(),x);if(it==v.end())return ~0ull;q+=(it-v.begin())*(long)ch[c].mul[j];}if(ch[c].rk[q]<0)return ~0ull;r+=ch[c].rk[q]*mul[c];}
    if(vec)for(int e=0;e<nb;e++){int s=g[good[e]];if(bit[s]<0)return ~0ull;if(s!=good[bit[s]])r+=1ull<<bit[s];}return r;}
};
}
