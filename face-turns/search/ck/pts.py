# Writes ck/moves.txt from the solid in space (replay.py), after proving that it is the same puzzle as the program's model:
# finds a bijection of stickers that turns every one of the 88 moves of the solid into the program's move, then writes the solid's moves in those labels.
import sys;sys.path.insert(0,'.')
from replay import gen,pp,pf,piece,st
N=len(st)
phi={} # sticker of the solid -> label
def grow(seed,lab):
  q=[(seed,lab)];m={seed:lab}
  while q:
    a,b=q.pop()
    for k in range(88):
      x,y=gen[k][a],pp[k][b]
      if x in m:
        if m[x]!=y: return None
      else: m[x]=y;q.append((x,y))
  return m
for lab in range(180):
  if lab in phi.values(): continue
  for s in range(N):
    if s in phi: continue
    m=grow(s,lab)
    if m and len(set(m.values()))==len(m): phi.update(m);break
  else: raise SystemExit('no match')
assert len(phi)==180 and sorted(phi.values())==list(range(180))
by={}
for s in range(N): by.setdefault(piece[s],[]).append(s)
par={}
kinds={}
cov=0
for P,S in by.items():
  L=sorted(phi[s] for s in S if s in phi);assert len(L) in(1,2);cov+=1
  if len(L)==2: par[L[0]]=L[1];par[L[1]]=L[0]
  else: par[L[0]]=L[0]
  kinds[(len(S),len(L))]=kinds.get((len(S),len(L)),0)+1
print(kinds,'pieces',cov)
# a piece must be fixed as a whole when its labelled stickers are fixed: check that the labelled sticker's place decides where the others go
for k in range(88):
  for P,S in by.items():
    for s in S:
      assert piece[gen[k][s]]==piece[gen[k][S[0]]]
pos={}
def rel(s): return s
# every sticker orbit pair (labelled, other on same piece) must be single valued under all turns
for P,S in by.items():
  t=[s for s in S if s in phi][0]
  for s in S:
    m={t:s};q=[t];
    if s==t: continue
    while q:
      a=q.pop()
      for k in range(88):
        x,y=gen[k][a],gen[k][m[a]]
        if x in m: assert m[x]==y
        else: m[x]=y;q.append(x)
  if len(kinds)and P==list(by)[0]: pass
with open('ck/moves.txt','w') as f:
  f.write(' '.join(str(par[i]) for i in range(180))+'\n')
  inv={v:k for k,v in phi.items()}
  for k in range(88): f.write(str(pf[k])+' '+' '.join(str(phi[gen[k][inv[i]]]) for i in range(180))+'\n')
print('ok')
