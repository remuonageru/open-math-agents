from pathlib import Path
from itertools import permutations, product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'z3py'))
from z3 import *

k,x,y,a,b,d=Ints('k x y a b d')

def lower(a,b):return If(a<=b,a,b)
def upper(a,b):return If(a<=b,b,a)
def order(xs):
    xs=list(xs)
    for i in range(1,len(xs)):
        for j in range(i,0,-1):
            l,r=xs[j-1],xs[j];xs[j-1],xs[j]=lower(l,r),upper(l,r)
    return xs

def col(x,*ps,ordered=False):
    a,b,d=ps if ordered else order(ps)
    return Or(d<=x,And(d>=x+2,d>b,b-a<=x,Or(a+b<=x,(x+a+b)%2==0)))

def spl(x,y,a,b,ordered=False):
    if not ordered:x,y=order((x,y));a,b=order((a,b))
    return Or(And(a==b,a>y),And(x==y,b<=x),And(b>=y+2,a>=y-x,Or((a+x+y)%2==0,a>=x+y+2)))

def cond(s,k,x,y,a,b):
    if s=='col':
        d=y; ps=(a,b,d)
        ans=[]
        for j,r in enumerate(ps):
            p,q=[e for n,e in enumerate(ps) if n!=j]
            ans.append(If(r>0,spl(x,r-1,p,q),And(x<k,x<p,x<q)))
        return col(x,*ps,ordered=True),ans,And(a<=b,b<=d)
    ans=[]
    for u,v in ((x,y),(y,x)):
        ans.append(And(v>0,col(v-1,u,a,b)))
        ans.append(If(a>0,spl(v,a-1,u,b),And(v<k,v<u,v<b)))
        ans.append(If(b>0,spl(v,b-1,u,a),And(v<k,v<u,v<a)))
    return spl(x,y,a,b,ordered=True),ans,And(x<=y,a<=b)

if __name__=='__main__':
 for s in ('col','spl'):
    p,ms,rest=cond(s,k,x,y,a,b);sl=Solver();sl.add(k>=1,rest,*[And(z>=0,z<=k) for z in (x,y,a,b)],p==Or(ms));sl.set(timeout=90000);r=sl.check();print(s,r,flush=True)
    if r==sat:print(sl.model())
