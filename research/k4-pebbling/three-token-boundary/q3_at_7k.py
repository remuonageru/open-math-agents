"""Exact three-token classification at total 7k, using the checked tied family."""
from itertools import product,permutations
from verify_q3 import *
trees,landing=classifier()
orbits=set()
for q in product(range(4),repeat=4):
    if sum(q)!=3:continue
    for deficits in product(range(4),repeat=4):
        if sum(deficits)==3:orbits.add(tuple(sorted(zip(q,deficits))))

def implies(criterion):
    sl=Solver();sl.add(k>=9,k%2==1,Not(criterion))
    return sl.check()==unsat

def strict_or_tied(q,r):
    if max(q)!=3:return False
    i=q.index(3);left=[w for w in range(4) if i!=w]
    return Or(And(*[r[i]<r[w] for w in left]),
              *[And(r[i]==r[j],r[u]==k,r[v]==k) for j,u,v in permutations(left)])

lose=[];win=[]
for co in sorted(orbits):
    q,deficits=zip(*co)
    r=tuple(k-z for z in deficits)
    if implies(landing(q,r)):
        lose.append(co);continue
    m=next((m for m in M if q[m[0]] and implies(strict_or_tied(*upd(q,r,m,True)))),None)
    assert m is not None,co
    win.append((co,m))
print(len(lose),'losing three-token orbits and',len(win),'winning orbits at total 7k.')
