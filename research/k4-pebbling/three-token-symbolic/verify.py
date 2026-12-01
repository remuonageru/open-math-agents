from z3 import *
from itertools import product
from itertools import permutations
from pathlib import Path
import json,sys
home=Path(__file__).resolve().parent
qs=list(product(range(4),repeat=4));qs=[z for z in qs if sum(z)==3];r=Ints('r0 r1 r2 r3'); k=Int('k')
enc=lambda q:sum(c*a for c,a in zip(q,(64,16,4,1)))
tables=json.loads((home/'model.json').read_text())
trees={enc(tuple(map(int,q.split(',')))):value for q,value in tables.items()}

def order(xs):
    xs=list(xs)
    for i in range(1,len(xs)):
        for j in range(i,0,-1):
            a,b=xs[j-1],xs[j];xs[j-1]=If(a<=b,a,b);xs[j]=If(a<=b,b,a)
    return xs

def col(x,*ps):
    a,b,d=order(ps)
    return Or(d<=x,And(d>=x+2,d>b,b-a<=x,Or(a+b<=x,(x+a+b)%2==0)))

def spl(x,y,a,b):
    x,y=order((x,y));a,b=order((a,b))
    return Or(And(a==b,a>y),And(x==y,b<=x),And(b>=y+2,a>=y-x,Or((a+x+y)%2==0,a>=x+y+2)))
def weighted(co,xs):return sum(c*x for c,x in zip(co,xs) if c)
def val(tree,rs):
 if isinstance(tree,bool):return BoolVal(tree)
 (w,e),y,n=tree
 if e=='E':test=(weighted(w,rs)%2==0)
 else:test=weighted(w,(k,*rs))<=e
 return If(test,val(y,rs),val(n,rs))
def sorted_(r,q):return And(*[r[j]<=r[j+1] if q[j]<=q[j+1] else r[j]<r[j+1] for j in range(3)])

def go(q):
 code=enc(q);s=Solver();s.add(k>=5,k%2==1,*[And(t>=0,t<=k) for t in r],sorted_(r,q));wins=[]
 for i in range(4):
  if not q[i]:continue
  for j in range(4):
   if i==j:continue
   qq=list(q);qq[i]-=1;zz=list(r);zz[j]=k;acts=[zz[ix] for ix in range(4) if qq[ix]];ps=[zz[ix] for ix in range(4) if not qq[ix]]
   dep=col(acts[0],*ps) if len(acts)==1 else spl(*acts,*ps)
   zz[j]=r[j]-1;qq[j]+=1;subs=[]
   for perm in permutations(range(4)):
    # If residuals and counts are equal a multiplicity of permutations is harmless.
    q1=[qq[v] for v in perm];z1=[zz[v] for v in perm];o=sorted_(z1,q1);s.push();s.add(r[j]>0,o);feas=s.check();s.pop()
    if feas!=unsat:subs.append(And(o,val(trees[enc(q1)],z1)))
   wins.append((i,j,If(r[j]==0,dep,Or(subs))))
 s.add(val(trees[code],r)==Or(*[w for _,_,w in wins]));s.set(timeout=180000)
 z=s.check()
 if z==sat:
  m=s.model();v=[m.eval(t,model_completion=True).as_long() for t in [k,*r]];print(code,'bad recurrence',v,'pred',m.eval(val(trees[code],r)),flush=True);raise SystemExit(1)
 elif z==unsat:print(code,'ok',flush=True)
 else:raise RuntimeError(str(z))
if __name__=='__main__':
 for q in qs:
  if not sys.argv[1:] or enc(q) in list(map(int,sys.argv[1:])):go(q)
