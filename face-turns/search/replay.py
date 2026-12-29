# Independent model: a truncated icosahedron in space. Stickers are points; a turn rotates the points of one face layer.
import sys,math,itertools
import numpy as np
ph=(1+5**.5)/2
V=[np.array(p,float) for s in(1,-1) for t in(1,-1) for p in((0,s,t*ph),(s,t*ph,0),(t*ph,0,s))]
near=lambda a,b:np.linalg.norm(a-b)<1e-6
E=[(a,b) for a in range(12) for b in range(a) if abs(np.linalg.norm(V[a]-V[b])-2)<1e-6];assert len(E)==30
T=[t for t in itertools.combinations(range(12),3) if all(abs(np.linalg.norm(V[a]-V[b])-2)<1e-6 for a,b in itertools.combinations(t,2))];assert len(T)==20
adj=lambda a,b:abs(np.linalg.norm(V[a]-V[b])-2)<1e-6
vert=[(V[a]*2+V[b])/3 for a in range(12) for b in range(12) if a!=b and adj(a,b)]  # 60 corners of the solid
pf=[[p for p in vert if abs(np.dot(p,V[a])-max(np.dot(q,V[a]) for q in vert))<1e-6] for a in range(12)]
hf=[[p for p in vert if abs(np.dot(p,sum(V[i] for i in t))-max(np.dot(q,sum(V[i] for i in t)) for q in vert))<1e-6] for t in T]
faces=pf+hf;axis=list(V)+[sum(V[i] for i in t) for t in T];assert [len(f) for f in faces]==[5]*12+[6]*20
cen=[sum(f)/len(f) for f in faces]
# a sticker = point on one face, close to its corner or edge; layer of face F = all stickers of pieces that touch F
st=[];piece=[]
for F,f in enumerate(faces):
  for i,p in enumerate(f): st.append(p*.8+cen[F]*.2);piece.append(tuple(np.round(p,4)+0.))
  for p,q in itertools.combinations(f,2):
    if abs(np.linalg.norm(p-q)-min(np.linalg.norm(p-r) for r in vert if not near(p,r)))<1e-6: st.append((p+q)/2*.8+cen[F]*.2);piece.append(tuple(np.round((p+q)/2,4)+0.))
assert len(st)==5*12*2+6*20*2
A=np.array(st)
def rot(ax,an):
  x,y,z=ax/np.linalg.norm(ax);K=np.array([[0,-z,y],[z,0,-x],[-y,x,0]]);return np.eye(3)+math.sin(an)*K+(1-math.cos(an))*K@K
def turn(F,ang):
  on={piece[i] for i in range(len(st)) if any(near(A[i],s*.8+cen[F]*.2) for s in faces[F]) or (abs(np.dot(A[i],axis[F])-np.dot(cen[F],axis[F]))<1e-6)}
  R=rot(axis[F],ang);r=list(range(len(st)))
  for i in range(len(st)):
    if piece[i] in on:
      d=np.linalg.norm(A-R@A[i],axis=1);j=int(d.argmin());assert d[j]<1e-6;r[i]=j
  return r
MV=[[turn(F,2*math.pi*k/(5 if F<12 else 3)) for k in range(1,5 if F<12 else 3)] for F in range(32)]
# match the program's move numbers: any assignment of faces that respects neighbours, orders and turn directions
prog=[list(map(int,l.split())) for l in open('moves.txt')][:88];pf=[r[0] for r in prog];pp=[r[1:] for r in prog]
first={};
for m,F in enumerate(pf): first.setdefault(F,m)
def comp(a,b): return [b[a[i]] for i in range(len(a))] # a then b
def order(p):
  n=1;q=p;I=list(range(len(p)))
  while q!=I: q=comp(q,p);n+=1
  return n
def nb(P,a,b): return any(P[a][i]!=i and P[b][i]!=i for i in range(len(P[a])))
g1=[pp[first[F]] for F in range(32)];g2=[MV[F][0] for F in range(32)]
n1=[[nb(g1,a,b) for b in range(32)] for a in range(32)];n2=[[nb(g2,a,b) for b in range(32)] for a in range(32)]
o1={(a,b):order(comp(g1[a],g1[b])) for a in range(32) for b in range(32) if a!=b and n1[a][b]}
o2={(a,b):order(comp(g2[a],g2[b])) for a in range(32) for b in range(32) if a!=b and n2[a][b]}
seq=[0]
while len(seq)<32: seq.append(next(f for f in range(32) if f not in seq and any(n1[f][s] for s in seq)))
T3=[(a,b,c) for a in range(32) for b in range(a) for c in range(b) if n1[a][b] and n1[b][c] and n1[a][c]]
P3=lambda g,a,b,c:order(comp(comp(g[a],g[b]),g[c]))
W={t:P3(g1,*t) for t in T3}
def ext(m):
  if len(m)==32: return m
  f=seq[len(m)]
  for h in (range(12) if f<12 else range(12,32)):
    if h in m.values(): continue
    if all(n1[f][k]==n2[h][m[k]] and (not n1[f][k] or o1[(f,k)]==o2[(h,m[k])]) for k in m):
      mm={**m,f:h}
      if any(f in t and all(q in mm for q in t) and P3(g2,*(mm[q] for q in t))!=W[t] for t in T3): continue
      r=ext(mm)
      if r: return r
m=ext({});assert m # the triple products also fix the turn directions
gen=[]
cnt={}
for F in pf: cnt[F]=cnt.get(F,-1)+1;gen.append(MV[m[F]][cnt[F]])
if __name__=="__main__":
  n=bad=0;L=[]
  for l in open(sys.argv[1]):
    s,w,b=l.split('|');p=list(range(len(st)))
    for x in map(int,s.split()): p=comp(p,gen[x])
    assert p!=list(range(len(st)))
    w=list(map(int,w.split()))
    for x in w: p=comp(p,gen[x])
    n+=1;L.append(len(w));bad+=(p!=list(range(len(st)))) or len(w)>int(b)
  print("replayed",n,"bad",bad,"longest",max(L),"mean",sum(L)/n)
