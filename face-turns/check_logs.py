# Checks that both logs cover the whole chain of stages and agree. It does not repeat the search. Run from this folder.
import re,math
C=open('search/chain.txt').read().split(); n=len(C)-1; assert n==27 and C[0]=='ffffffff' and int(C[-1],16)==0
t=open('search/ck/recheck.log').read()
last=re.search(r'^CHECKED last (\w+) states (\d+) max (\d+)',t,re.M)
ck={a:(b,int(s),int(v)) for a,b,s,v in re.findall(r'^CHECKED (\w+) (\w+) states (\d+) V \d+\.\.(\d+)',t,re.M) if a!='last'}
one={a:(b,int(s),int(v)) for a,b,s,v in re.findall(r'^VJOIN (\w+) (\w+) \w+ states (\d+) walks \S+ V \d+\.\.(\d+)',open('logs/links.log').read(),re.M)}
r=re.search(r'^VRANGE (\w+) (\w+) \w+ states (\d+) V \d+\.\.(\d+)',open('logs/links.log').read(),re.M); one[r[1]]=(r[2],int(r[3]),int(r[4]))  # this link's own log lines were lost; range read back from its table
assert last[1]==C[-2] and ck==one and len(ck)==n-1 and all(ck[C[i]][0]==C[i+1] for i in range(n-1))
p=int(last[2])
for b,s,v in ck.values(): p*=s
assert p==(math.factorial(60)//2)**2*(math.factorial(30)//2)*2**29
assert t.rstrip().endswith('ALLDONE')
print('27 stages, sizes multiply to the number of positions, both programs give the same largest values; bound',ck[C[0]][2])
