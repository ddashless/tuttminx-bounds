// conv S T oldfile newfile : renumbers a value table of the main program into the check's numbering. Not trusted: a wrong table can only make the check fail.
#include "../stage.h"
#include "lay.h"
int main(int c,char**v){u32 S=strtoul(v[1],0,16),T=strtoul(v[2],0,16);Table A(S,T);ck::Lay L(S,T);FILE*f=fopen(v[3],"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=A.N)abort();u8*d=big<u8>(A.N);for(u64 i=0;i<A.N;){u64 n=fread(d+i,1,min<u64>(A.N-i,1<<28),f);if(!n)abort();i+=n;}fclose(f);
  u8*o=big<u8>(L.N);atomic<u64> bad{0};par(L.N/L.vm,4096,[&](u64 a,u64 b,int){vector<int> loc(180,0);u64 bd=0;for(u64 r=a;r<b;r++){u64 z=r*L.vm;for(size_t i=0;i<L.ch.size();i++){auto&t=L.ch[i].tup[z/L.mul[i]%L.ch[i].n];for(size_t j=0;j<L.ch[i].pt.size();j++)loc[L.ch[i].pt[j]]=t[j];}
      for(u64 e=0;e<L.vm;e++){u64 id=0;bool ok=true;for(int j=0;j<A.k&&ok;j++){auto&q=A.st.c[j];long w;if(q.kind==2){w=(e^A.st.base)&(q.n-1);if(__builtin_popcountll(e)&1)ok=false;}else{long k=0;for(auto&s:q.sub){int l=s.pos[loc[s.t]];if(l<0){ok=false;break;}k=k*s.n+l;}if(!ok)break;w=q.rk[k];if(w<0)ok=false;}id+=A.mul[j]*w;}
        if(ok)o[z+e]=d[id];else{o[z+e]=255;}}}});
  f=fopen(v[4],"wb");h[0]=L.N;fwrite(h,8,2,f);for(u64 i=0;i<L.N;)i+=fwrite(o+i,1,min<u64>(L.N-i,1<<28),f);fclose(f);printf("conv %s %s old %llu new %llu base %llu\n",v[1],v[2],(unsigned long long)A.N,(unsigned long long)L.N,(unsigned long long)h[1]);}
