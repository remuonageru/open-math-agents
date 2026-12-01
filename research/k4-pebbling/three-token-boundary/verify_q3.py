"""Symbolic certificate for the three-token part of whiteblueman's H3.

Requirements: Python 3.10+ and z3-solver.
Run: python verify_q3.py

For K=k+1 write pile n as K*q+r, 0<=r<=k. The integer vector q
holds the token counts. A move i->j always removes one token at i.
At j, a positive residue decreases by one and gains one token. A zero
residue becomes k and the token count at j stays the same.

Rows of three_rules mean that r=(a,a+d,b,c), with d=0 or 1 and
0<=b<=c<=a<=a+d<=k. The table key contains d and then the four
token counts in this order. Only rows at odd total are used.
Unlisted rows are false. Permuting all four pile labels is allowed.

The result uses the two-token criteria concentrated and separate from
remuonageru's parallel classification; verify_two confirms their
one-move recurrences. The three tokens on one pile with strictly
smallest residual, 'D', are independently covered by the echo
strategy but are included in the arithmetic closure checks below.

No fitted data or unsafe solver answers are accepted at runtime.
The check requires UNSAT for each obstruction to a legal reply.
"""
from itertools import permutations, product
from z3 import And, BoolVal, If, Ints, Not, Or, Solver, simplify, unsat

_k,_x,_y,_a,_b,_d=Ints('k2 x2 y2 a2 b2 d2')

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


def verify_two():
    for family in ('col','spl'):
        p,children,ordered=cond(family,_k,_x,_y,_a,_b)
        sl=Solver()
        sl.add(_k>=1,ordered,*[And(r>=0,r<=_k) for r in (_x,_y,_a,_b)],
               p==Or(children))
        assert sl.check()==unsat, (family,sl)
    print('2 two-token recurrence obligations verified.')

three_rules={
    (1, (0, 0, 0, 3)): lambda k,a,b,c: True,
    (1, (0, 0, 1, 2)): lambda k,a,b,c: Not(-b+c<=0),
    (1, (0, 0, 3, 0)): lambda k,a,b,c: True,
    (1, (0, 1, 0, 2)): lambda k,a,b,c: Not(-b+c<=0),
    (1, (0, 1, 1, 1)): lambda k,a,b,c: -k+a-b<=-2,
    (1, (0, 2, 0, 1)): lambda k,a,b,c: And(-2*b-c<=-2,-k+a-b<=-2),
    (1, (0, 2, 1, 0)): lambda k,a,b,c: And(-2*b-c<=-2,-k+a-b<=-2),
    (1, (0, 3, 0, 0)): lambda k,a,b,c: And(-2*b-c<=-2,-k+a-b<=-2),
    (1, (1, 0, 0, 2)): lambda k,a,b,c: And(Not(-b+c<=0),-k+a-b<=-2),
    (1, (1, 0, 1, 1)): lambda k,a,b,c: -k+a-c<=-2,
    (1, (1, 1, 0, 1)): lambda k,a,b,c: If(-2*b-c<=-2,-k+a-b<=-2,Not(-a-2*b<=-2)),
    (1, (1, 1, 1, 0)): lambda k,a,b,c: If(-2*b-c<=-2,-k+a-b<=-2,Not(-a-2*b<=-2)),
    (1, (1, 2, 0, 0)): lambda k,a,b,c: And(-2*b-c<=-2,-k+a-b<=-2),
    (1, (2, 0, 0, 1)): lambda k,a,b,c: And(Not(-b+c<=0),-k+a-b<=-2),
    (1, (2, 0, 1, 0)): lambda k,a,b,c: Not(-b+c<=0),
    (1, (2, 1, 0, 0)): lambda k,a,b,c: Not(-b+c<=0),
    (1, (3, 0, 0, 0)): lambda k,a,b,c: Or(Not(k-a+c<=2),-k+a+c<=-1),
    (0, (0, 0, 0, 3)): lambda k,a,b,c: -k-b+c<=-2,
    (0, (0, 0, 1, 2)): lambda k,a,b,c: And(-k+a-b<=-1,Or(-k+a<=-1,Not(-b+c<=1))),
    (0, (0, 0, 3, 0)): lambda k,a,b,c: True,
    (0, (0, 1, 0, 2)): lambda k,a,b,c: And(-k+a-b<=-1,Or(-k+a<=-1,Not(-b+c<=1))),
    (0, (0, 1, 1, 1)): lambda k,a,b,c: -k+a-b<=-1,
    (0, (0, 2, 0, 1)): lambda k,a,b,c: And(-k+a-b<=-1,-k+b<=-2),
    (0, (0, 2, 1, 0)): lambda k,a,b,c: And(-k+a-b<=-1,-k+b<=-2),
    (0, (0, 3, 0, 0)): lambda k,a,b,c: -k+a-b<=-1,
    (0, (1, 1, 0, 1)): lambda k,a,b,c: -k+a-b<=-1,
    (0, (1, 1, 1, 0)): lambda k,a,b,c: And(-k+a-b<=-1,Not(k-a+c<=2)),
    (0, (1, 2, 0, 0)): lambda k,a,b,c: And(-k+a-b<=-1,And(Not(k-a+c<=2),-k+b<=-2)),
}

M=list(permutations(range(4),2));k,a,b,c=Ints('k a b c')
def upd(q,r,m,e):
 i,j=m;qq=list(q);rr=list(r)
 qq[i]-=1
 if e:qq[j]+=1;rr[j]=r[j]-1
 else:rr[j]=k
 return tuple(qq),tuple(rr)
def classifier():
 trees=three_rules
 def criterion(q,r):
  t=sum(q);act=[i for i in range(4) if q[i]];pas=[r[i] for i in range(4) if not q[i]]
  if t==0:return True
  if t==1:return And(*[r[act[0]]<p for p in pas])
  if t==2:return col(r[act[0]],*pas) if len(act)==1 else spl(r[act[0]],r[act[1]],*pas)
  forms=[]
  if len(act)==1:forms.append(And(*[r[act[0]]<p for p in pas]))
  for i,j,p,s in permutations(range(4)):
   q0=(q[i],q[j],q[p],q[s])
   for d in range(2):
    if not d and q[i]>q[j]:continue
    tr=trees.get((d,q0))
    if tr is None:continue
    forms.append(And(r[i]+d==r[j],r[p]<=r[s],r[s]<=r[i],tr(k,r[i],r[p],r[s])))
  return Or(forms)
 return trees,criterion
def verify_three(minimum=5):
 trees,criterion=classifier()
 tasks=0
 for key,tr in trees.items():
  if tr is None:continue
  delta,q=key
  r=(a,a+delta,b,c)
  dom=And(k>=minimum,k%2==1,0<=b,b<=c,c<=a,a+delta<=k,(delta+b+c)%2==1,tr(k,a,b,c))
  for m in M:
   if not q[m[0]]:continue
   for e in (False,True):
    pre=And(dom,r[m[1]]>0 if e else r[m[1]]==0)
    sl=Solver();sl.add(pre)
    if sl.check()==unsat:continue
    q1,r1=upd(q,r,m,e);rs=[]
    for m2 in M:
     if q1[m2[0]]==0:continue
     z0=upd(q1,r1,m2,False);z1=upd(q1,r1,m2,True)
     rs.append(If(r1[m2[1]]==0,criterion(*z0),criterion(*z1)))
    sl.add(Not(simplify(Or(rs))));sl.set(timeout=20000)
    res=sl.check();tasks+=1
    assert res==unsat, (key,m,e,res,sl)
 print(f'{tasks} three-token two-turn closure obligations verified.')

def verify_D():
 _,criterion=classifier()
 dx,db,dc,dd=Ints('dx db dc dd')
 r=(dx,db,dc,dd);q=(3,0,0,0)
 for j in (1,2,3):
  h=And(k>=1,dx>=0,*(And(dx<r[i],r[i]<=k) for i in (1,2,3)))
  f,fr=upd(q,r,(0,j),True)
  opts=If(fr[0]>0,criterion(*upd(f,fr,(j,0),True)),criterion(*upd(f,fr,(j,0),False)))
  sl=Solver();sl.add(h,Not(opts))
  assert sl.check()==unsat
 print('3 echo obligations for D verified.')

def verify_boundary():
 _,criterion=classifier()
 pts=set()
 for q in product(range(4),repeat=4):
  if sum(q)!=3:continue
  for ds in product(range(3),repeat=4):
   if sum(ds)==2:pts.add(tuple(sorted(zip(q,ds))))
 ex=set([((0,0),(0,0),(0,1),(3,1)),((0,0),(0,0),(0,0),(3,2))])
 for p in sorted(pts):
  if p in ex:continue
  q,d=zip(*p);r=tuple(k-v for v in d);found=False
  for m in M:
   if not q[m[0]]:continue
   s=Solver();s.add(k>=9,k%2==1,Not(criterion(*upd(q,r,m,True))))
   if s.check()==unsat:
    found=True;break
  if not found:raise ValueError(p)
 print(f'{len(pts)-len(ex)} winning H3 classes verified; {len(ex)} fit the allowed forms.')

if __name__=='__main__':
 verify_two()
 verify_D()
 verify_three()
 verify_boundary()
