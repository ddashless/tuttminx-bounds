# usage: cmp.py lean_output moves.txt : are the Lean turns the turns of the C++ programs, up to naming the stickers?
# moves.txt: first the partner of each point, then one line for each of the 88 turns: the face, and where each of the 180 points goes.
import sys, json, itertools
s=open(sys.argv[1]).read(); d=json.JSONDecoder(); A,i=d.raw_decode(s); O,_=d.raw_decode(s[i:].lstrip())
L=open(sys.argv[2]).read().split('\n'); par=list(map(int,L[0].split())); B=[tuple(map(int,l.split()[1:])) for l in L[1:] if l]
print(len(A),len(B),[sorted(a)==list(range(180)) for a in A].count(False))
# corners and pentagon numbers are the same in both; the other names follow from the turns
sig=lambda P,q:frozenset(m for m,p in enumerate(P) if p[q]!=q)
key={a[:60]:i for i,a in enumerate(B)}
order=[key[tuple(a[:60])] for a in A]; assert sorted(order)==list(range(88))
B2=[B[i] for i in order]; phi=dict((q,q) for q in range(60))
for seed in (60,120):
    for t in range(seed,seed+60):
        m={seed:t}; q=[seed]; ok=True
        while q and ok:
            a=q.pop()
            for x,y in zip(A,B2):
                u,v=x[a],y[m[a]]
                if m.setdefault(u,v)!=v: ok=False; break
                if u not in q and u not in seen if (seen:=globals().setdefault('S%d_%d'%(seed,t),{seed})) else 0: seen.add(u); q.append(u)
        if ok and len(set(m.values()))==len(m)==60: phi.update(m); break
    else: sys.exit('no match')
print(all(y[phi[q]]==phi[x[q]] for x,y in zip(A,B2) for q in range(180)), all(par[phi[120+p]]==phi[120+O[p]] for p in range(60)))
