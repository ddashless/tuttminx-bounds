// Tuttminx model. Icosahedron vertices 0..11 = pentagon faces, icosahedron triangles 12..31 = hexagon faces.
// Points 0..59 corners (v,u) directed icosahedron edges; 60..119 pentagon-hexagon edges (v,f); 120..179 stickers of hexagon-hexagon edges ({a,b},f).
#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef array<u8,180> Pm;
struct Geo{
  int nb[12][5]; int tri[20][3]; int co[12][12],pe[12][20],hs[20][3]; // hs[f][k]: sticker on f of the edge opposite corner k
  int partner[180]; vector<Pm> mv; vector<int> mf, inv; // moves, face of move, inverse move
  int ftri(int a,int b,int c)const{int s[3]={a,b,c};sort(s,s+3);for(int f=0;f<20;f++){int t[3]={tri[f][0],tri[f][1],tri[f][2]};sort(t,t+3);if(equal(s,s+3,t))return f;}abort();}
  static Pm mul(const Pm&a,const Pm&b){Pm r;for(int i=0;i<180;i++)r[i]=a[b[i]];return r;} // a after b
  Geo(){
    auto U=[](int i){return 1+(i%5+5)%5;};auto L=[](int i){return 6+(i%5+5)%5;};
    for(int i=0;i<5;i++){nb[0][i]=U(i);nb[11][4-i]=L(i);int a[5]={0,U(i-1),L(i),L(i+1),U(i+1)};copy(a,a+5,nb[U(i)]);int b[5]={11,L(i+1),U(i),U(i-1),L(i-1)};copy(b,b+5,nb[L(i)]);}
    int n=0;for(int a=0;a<12;a++)for(int k=0;k<5;k++){int b=nb[a][k],c=nb[a][(k+1)%5];if(a<b&&a<c){tri[n][0]=a;tri[n][1]=b;tri[n][2]=c;n++;}}assert(n==20);
    n=0;for(int v=0;v<12;v++)for(int k=0;k<5;k++)co[v][nb[v][k]]=n++;
    memset(pe,-1,sizeof pe);for(int f=0;f<20;f++)for(int k=0;k<3;k++)pe[tri[f][k]][f]=n++;
    for(int f=0;f<20;f++)for(int k=0;k<3;k++)hs[f][k]=n++;
    assert(n==180);
    auto across=[&](int f,int k){int a=tri[f][(k+1)%3],b=tri[f][(k+2)%3];for(int g=0;g<20;g++)if(g!=f)for(int j=0;j<3;j++){int c=tri[g][(j+1)%3],d=tri[g][(j+2)%3];if((a==c&&b==d)||(a==d&&b==c))return hs[g][j];}abort();};
    for(int i=0;i<180;i++)partner[i]=i;for(int f=0;f<20;f++)for(int k=0;k<3;k++)partner[hs[f][k]]=across(f,k);
    Pm id;iota(id.begin(),id.end(),0);
    for(int F=0;F<32;F++){Pm p=id;int o;
      if(F<12){o=5;for(int k=0;k<5;k++){int a=nb[F][k],b=nb[F][(k+1)%5],c=nb[F][(k+2)%5];p[co[F][a]]=co[F][b];p[pe[F][ftri(F,a,b)]]=pe[F][ftri(F,b,c)];}}
      else{o=3;int f=F-12;for(int k=0;k<3;k++){int a=tri[f][k],b=tri[f][(k+1)%3],c=tri[f][(k+2)%3];p[co[a][b]]=co[b][c];p[co[b][a]]=co[c][b];p[pe[a][f]]=pe[b][f];p[hs[f][k]]=hs[f][(k+1)%3];p[partner[hs[f][k]]]=partner[hs[f][(k+1)%3]];}}
      Pm q=p;int base=mv.size();for(int e=1;e<o;e++){mv.push_back(q);mf.push_back(F);inv.push_back(base+o-1-e);q=mul(p,q);}assert(q==id);}
    assert(mv.size()==88);
  }
};
