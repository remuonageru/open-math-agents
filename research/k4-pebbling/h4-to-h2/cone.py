"""Prove the two-parameter exceptional cases by splitting lattice cones.
For each cone, the symbolic interval test treats the two coordinates as
independent nonnegative integers. No bounded search is used."""
from dataclasses import dataclass
from itertools import permutations
from collections import Counter
import sys,time,pickle

class L(tuple):
    def __new__(cls,d=0,a=0,b=0): return tuple.__new__(cls,(d,a,b))
    def __add__(x,y):
        if type(y)==int: return L(x[0]+y,x[1],x[2]);
        return L(x[0]+y[0],x[1]+y[1],x[2]+y[2]);
    __radd__=__add__
    def __neg__(x):return L(-x[0],-x[1],-x[2]);
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):return L(x[0]*y,x[1]*y,x[2]*y)
    __rmul__=__mul__
    def ge(x):return min(x)>=0
    def gt(x):return x[0]>0 and x[1]>=0 and x[2]>=0
    def const(x):return x[1]==0 and x[2]==0
ZERO=L()
K0=L(9,2,0);T0=L(0,0,1)
MOVES=list(permutations(range(4),2)); ORDERS=list(permutations(range(4)))

def sub(x,code):
    c,a,b=x
    if code==0:return L(c,0,b) # first variable = 0
    if code==1:return L(c+a,a,b) # first variable positive
    if code==2:return L(c,a,0)
    if code==3:return L(c+b,a,b)
    if code==4:return L(c,a+b,b) # first variable ≤ second
    if code==5:return L(c+a,a,a+b) # first variable > second
    raise ValueError(code)

def point(board,m,k,back=False):
    i,j=m;x=list(board);sgn=-1 if back else 1
    x[i]=x[i]-sgn*(k+1);x[j]=x[j]+sgn*k;return tuple(x)

def template(q,k,t):
    if q==0:return (t,t,t,t+4*k+2), (k-t,)
    if q==1:return (ZERO,ZERO,k-2,6*k+3), ()
    if q==2:return (ZERO,ZERO,k,6*k+1), ()
    if q==3:return (L(1),k,3*k,3*k), ()
    if q==4:return (t,k-1-t,3*k+1,3*k+1), (k-1-t,)
    if 5<=q<=7:return (k-1,k,k+q-5,4*k+2-(q-5)), ()
    if q==8:return (k,k,k+t,4*k+1-t), (k-1-2*t,)
    if q==9:return (ZERO,ZERO,k-1,6*k+4), ()
    if 10<=q<=12:return (k,k,k+q-10,4*k+3-(q-10)), ()
    if q==13:return (ZERO,ZERO,k,6*k+5), ()
    if q==14:return (ZERO,2*k+1,2*k+1,4*k+2), ()
    raise ValueError(q)

# A truth value is True, False, or a pending affine comparison.
def all_(xs):
    unk=True
    for q in xs:
        if q is False:return False
        if q is not True:unk=q
    return unk

def any_(xs):
    unk=False
    for q in xs:
        if q is True:return True
        if q is not False:unk=q
    return unk

def GE(x):return True if x.ge() else False if (-x).gt() else x

def EQ(x):return True if x==ZERO else False if x.gt() or (-x).gt() else x

def neg(q):return not q if q is False or q is True else q

def allowed_raw(k,x):
    xs=list(x)
    for i,j in ((0,1),(2,3),(0,2),(1,3),(1,2)):
        d=xs[i]-xs[j]
        if d.ge():xs[i],xs[j]=xs[j],xs[i]
        elif not (-d).ge():return d
    a,b,c,d=xs
    T=a+b+c+d
    E=lambda p,q:EQ(p-q)
    def rigid(shape):return all_(E(x,y) for x,y in zip(xs,shape))
    return any_((all_((E(a,b),E(c,d))),
        all_((E(a,b),E(a,c),E(d,a+4*k+2),GE(k-a))),
        all_((E(T,7*k+1),any_((rigid((0,0,k-2,6*k+3)),rigid((0,0,k,6*k+1)),rigid((1,k,3*k,3*k)),
            all_((E(a+b,k-1),E(c,3*k+1),E(d,3*k+1))),
            all_((E(a,k-1),E(b,k),GE(c-k),GE(k+2-c))),
            all_((E(a,k),E(b,k),GE(c-k),GE(3*k-1-2*c))))))),
        all_((E(T,7*k+3),any_((rigid((0,0,k-1,6*k+4)),all_((E(a,k),E(b,k),GE(c-k),GE(k+2-c))))))),
        all_((E(T,7*k+5),rigid((0,0,k,6*k+5)))),
        rigid((0,2*k+1,2*k+1,4*k+2))))

from functools import lru_cache
allowed=lru_cache(maxsize=100000)(allowed_raw)

def judge(q,m,n,k,t):
    z,dom=template(q,k,t);x=point(point(z,n,k,True),m,k,True)
    premise=all_(GE(d) for d in (*dom,*x,sum(x,ZERO)-7*k-3))
    if premise is False:return 12,None
    allow=allowed(k,x)
    if allow is True:return 13,None
    unknown=allow if type(allow)==L else premise
    for no,m in enumerate(MOVES):
        legal=GE(x[m[0]]-k-1)
        if legal is False:continue
        y=point(x,m,k);err=None
        for r in MOVES:
            legal2=GE(y[r[0]]-k-1)
            if legal2 is False:continue
            inallowed=allowed(k,point(y,r,k))
            if inallowed is False:continue
            if legal2 is True and inallowed is True:
                err=False;break
            err=legal2 if type(legal2)==L else inallowed
        if err is None and legal is True:return no,None
        if err is not False:unknown=err if err is not None else legal
    if type(unknown)!=L:raise ValueError((q,m,n,k,t,x,premise,allow,unknown))
    return None,unknown

def certify(q,m,n,k,t,depth=0):
    key,cmp=judge(q,m,n,k,t)
    if key is not None:return key
    c,a,b=cmp
    if a*b<0:p=4
    elif a!=0:p=0
    elif b!=0:p=2
    else:raise ValueError(cmp)
    if depth>100:raise ValueError((q,m,n,k,t,cmp))
    l=certify(q,m,n,sub(k,p),sub(t,p),depth+1)
    r=certify(q,m,n,sub(k,p+1),sub(t,p+1),depth+1)
    return (p,l,r)

def stats(tree):
    if type(tree)==int:return 1,0
    a,b=stats(tree[1]);c,d=stats(tree[2]);return a+c,1+max(b,d)

if __name__=='__main__':
   from pathlib import Path
   qs=[int(x) for x in sys.argv[1:]] or list(range(15));start=time.time()
   for q in qs:
    out=[];mx=0;sz=0
    for m in MOVES:
     for n in MOVES:
        tree=certify(q,m,n,K0,T0);out.append(tree);cells,depth=stats(tree);sz+=cells;mx=max(mx,depth)
    Path(f'cert{q}.pkl').write_bytes(pickle.dumps(out));print(q,sz,mx,round(time.time()-start,2),flush=True)
