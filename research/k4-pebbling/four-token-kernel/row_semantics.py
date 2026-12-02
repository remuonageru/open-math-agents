"""Canonical four-token scalar recurrence before Lean proof synthesis.

Run with z3-solver installed. For each quotient row, emit one SMT-LIB query for
both directions of the two-ply classification or prove them all with Z3.
The decision tables live in the sibling all-token-proof directory.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import argparse, json, math
from z3 import *

K=Int('k'); R=Ints('r0 r1 r2 r3'); VV=[*R,K,IntVal(0)]
ks=(512,64,8,1)
def enc(q):return sum(x*y for x,y in zip(q,ks))
p=Path(__file__).resolve().parent
r=json.loads((p.parent/'all-token-proof'/'rules.json').read_text())
def indexed(rank):return {enc(tuple(map(int,k.split(',')))):t for k,t in r[str(rank)].items()}
tree3=indexed(3);tree4=indexed(4)
def formula(tree,x):
    if isinstance(tree,bool):return BoolVal(tree)
    (w,n),left,right=tree
    z=x if n=='E' else (K,*x)
    dot=sum(a*b for a,b in zip(w,z) if a)
    test=dot%2==0 if n=='E' else dot<=n
    return If(test,formula(left,x),formula(right,x))
V=tuple((i,0) for i in range(4));U=(4,0);zero=(5,0)
def expr(s):i,d=s;return VV[i]+d
def less(A,B,d=0): # expression A+d <= B
 i,a=A;j,b=B;return (i,j,b-a-d)
def dbm(ds):
 # d[i][j] upper bounds V[i]-V[j]
 m=[[0 if i==j else math.inf for j in range(6)] for i in range(6)]
 for i,j,c in ds:m[i][j]=min(c,m[i][j])
 for h in range(6):
  for i in range(6):
   for j in range(6):
    m[i][j]=min(m[i][j],m[i][h]+m[h][j])
 return tuple(map(tuple,m))
def feas(m):return all(m[i][i]>=0 for i in range(6))
def imply(m,d):i,j,v=d;return m[i][j]<=v
def extend(m,*ds):
 if all(imply(m,d) for d in ds):return m
 # incremental closure
 m=[list(x) for x in m]
 for i,j,d in ds:
  if m[j][i]+d<0:return None
  if m[i][j]<=d:continue
  for h in range(6):
   a=m[h][i]+d
   for l in range(6):
    m[h][l]=min(m[h][l],a+m[j][l])
 return tuple(map(tuple,m))
def valid(q,z,m):
 for order in permutations(range(4)):
  mm=m;cs=[]
  for l,h in zip(order,order[1:]):
   co=less(z[l],z[h],int(q[l]>q[h] or(q[l]==q[h] and l>h)))
   if imply(mm,co):continue
   mm=extend(mm,co)
   if mm is None:break
   i,j,b=co;cs.append(VV[i]-VV[j]<=b)
  if mm is not None:yield order,cs
@lru_cache(maxsize=10000)
def classify(q,z,m):
 qs=sum(q);tree=tree3 if qs==3 else tree4;terms=[]
 for order,cs in valid(q,z,m):
  t=tree[enc([q[i] for i in order])]
  if t is False:continue
  x=[expr(z[i]) for i in order];v=formula(t,x) if t is not True else True
  terms.append(And(*cs,v))
 return simplify(Or(*terms))

def move(q,z,i,j,pos):
 u=list(q);u[i]-=1;x=list(z)
 if pos:u[j]+=1;a,d=z[j];x[j]=(a,d-1)
 else:x[j]=U
 return tuple(u),tuple(x)

def when_move(q,z,i,j,dm,fn):
 d=less(zero,z[j],1);m1=extend(dm,d);d0=less(z[j],zero);m0=extend(dm,d0)
 if m1 is None:return fn(*move(q,z,i,j,False),m0)
 if m0 is None:return fn(*move(q,z,i,j,True),m1)
 return If(expr(z[j])>0,fn(*move(q,z,i,j,True),m1),fn(*move(q,z,i,j,False),m0))
moves=lambda q: ((i,j) for i in range(4) if q[i] for j in range(4) if j!=i)
def child_win(q,z,m):
 if sum(q)==3:return Not(classify(q,z,m))
 return simplify(Or(*[when_move(q,z,i,j,m,classify) for i,j in moves(q)]))
def dom(q):
 return [less(zero,U,9),less(zero,V[0]),less(V[3],U)]+[less(V[i],V[i+1],int(q[i]>q[i+1])) for i in range(3)]

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--row',type=int);arg.add_argument('--smt-dir',type=Path);args=arg.parse_args()
    rows=[q for q in product(range(5),repeat=4) if sum(q)==4]
    if args.smt_dir:args.smt_dir.mkdir(parents=True,exist_ok=True)
    for row,q in enumerate(rows):
        if args.row is not None and row!=args.row:continue
        geo=dom(q);M=dbm(geo)
        source=formula(tree4[enc(q)],R)
        children=[when_move(q,V,i,j,M,child_win) for i,j in moves(q)]
        s=SolverFor('QF_LIA');s.add(*[VV[i]-VV[j]<=b for i,j,b in geo],K%2==1,Sum(R)%2==0,4*(K+1)+Sum(R)<=7*K+1,source != And(*children))
        if args.smt_dir:(args.smt_dir/f'row{row}.smt2').write_text(s.to_smt2())
        if s.check()!=unsat:raise RuntimeError((row,q,s.check()))
        print(f'row {row}, {q}: UNSAT',flush=True)
if __name__=='__main__':main()
