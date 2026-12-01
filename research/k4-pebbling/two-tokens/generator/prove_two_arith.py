"""Build small case proofs for the two scalar recurrences. Z3 selects the
linear comparisons. Each supplied implication is separately proved by Lean."""
from two_symbolic import *
from collections import Counter
from functools import lru_cache

k,x,y,a,b,d=Ints('k x y a b d'); V=(k,x,y,a,b,d)
def C(x,a,b,d):return Or(d<=x, And(x+2<=d,b<d,b-a<=x,Or(a+b<=x,(x+a+b)%2==0)))
def S(x,y,a,b):return Or(And(a==b,y<a),And(x==y,b<=x),And(y+2<=b,y-x<=a,Or((a+x+y)%2==0,x+y+2<=a)))
def SI(x,y,a,b):return S(If(x<=y,x,y),If(x<=y,y,x),If(a<=b,a,b),If(a<=b,b,a))
def CI(x,p,a,b):return If(p<=a,C(x,p,a,b),If(p<=b,C(x,a,p,b),C(x,a,b,p)))
def TP(k,r,t,p,q):return If(0<t,SI(r,t-1,p,q),And(r<k,r<p,r<q))
def TA(s,t,a,b):return And(0<t,CI(t-1,s,a,b))
OPS={Z3_OP_LE:'≤',Z3_OP_GE:'≥',Z3_OP_LT:'<',Z3_OP_GT:'>',Z3_OP_EQ:'=',Z3_OP_ADD:'+',Z3_OP_SUB:'-',Z3_OP_MUL:'*',Z3_OP_MOD:'%',Z3_OP_AND:'∧',Z3_OP_OR:'∨'}
@lru_cache(maxsize=None)
def txt(f):
 if is_int_value(f) or is_const(f):return str(f)
 op=f.decl().kind();ch=f.children()
 if op==Z3_OP_NOT:return '(¬'+txt(ch[0])+')'
 if op==Z3_OP_ITE:return '(if '+txt(ch[0])+' then '+txt(ch[1])+' else '+txt(ch[2])+')'
 if op==Z3_OP_UMINUS:return '(-'+txt(ch[0])+')'
 return '('+(' '+OPS[op]+' ').join(map(txt,ch))+')'

class Eval:
 def __init__(self,solver):self.s=solver;self.memo={};self.tm={};self.lit={}
 def oracle(self,f):
  if f not in self.lit:
   s=self.s;s.push();s.add(Not(f));v=s.check();s.pop()
   if v==unsat:out=True
   else:
    s.push();s.add(f);w=s.check();s.pop();out=False if w==unsat else None
   self.lit[f]=out
  out=self.lit[f];return out,{(f,out)} if out is not None else {f}
 def term(self,f):
  if f in self.tm:return self.tm[f]
  if is_const(f):o=(f,set(),set())
  elif f.decl().kind()==Z3_OP_ITE:
   cond,u,v=f.children();g,w=self.prop(cond)
   if g is None:o=(None,set(),w)
   else:
    a,t,z=self.term(u if g else v);o=(a,t|w,z)
  else:
   ch=[self.term(t) for t in f.children()];unk=set().union(*(t[2] for t in ch));ev=set().union(*(t[1] for t in ch));o=(None,ev,unk) if unk else (f.decl()(*(t[0] for t in ch)),ev,set())
  self.tm[f]=o;return o
 def prop(self,f):
  if f in self.memo:return self.memo[f]
  op=f.decl().kind();ch=f.children()
  if op in (Z3_OP_OR,Z3_OP_AND):
   vals=[self.prop(t) for t in ch];winner=(op==Z3_OP_OR);yes=[v for q,v in vals if q==winner]
   if yes:o=(winner,min(yes,key=len))
   elif any(q is None for q,_ in vals):o=(None,set().union(*(v for q,v in vals if q is None)))
   else:o=(not winner,set().union(*(v for _,v in vals)))
  elif op==Z3_OP_ITE:
   g,w=self.prop(ch[0]);
   if g is not None:
    c,e=self.prop(ch[1] if g else ch[2]);o=(c,w|e) if c is not None else (None,e)
   else:
    l,el=self.prop(ch[1]);r,er=self.prop(ch[2]);o=(l,el|er) if l is not None and l==r else (None,w)
  else:
   cs=[self.term(a) for a in ch];unk=set().union(*(t[2] for t in cs));ev=set().union(*(t[1] for t in cs));
   if unk:o=(None,unk)
   else:
    obj=f.decl()(*(t[0] for t in cs));q,u=self.oracle(obj);o=(None,u) if q is None else (q,u|ev)
  self.memo[f]=o;return o

def make(kind):
 p=C(x,a,b,d) if kind=='C' else S(x,y,a,b)
 if kind=='C':opts=[TP(k,x,a,b,d),TP(k,x,b,a,d),TP(k,x,d,a,b)];vs=[x,a,b,d];sorts=[a<=b,b<=d]
 else: opts=[TA(x,y,a,b),TP(k,y,a,x,b),TP(k,y,b,x,a),TA(y,x,a,b),TP(k,x,a,y,b),TP(k,x,b,y,a)];vs=[x,y,a,b];sorts=[x<=y,a<=b]
 fields=[*[v>=0 for v in vs],*[v<=k for v in vs],*sorts];dom=And(*fields)
 s=Solver();s.add(dom);leaves=[];start=__import__('time').time()
 def rec(path):
  e=Eval(s);u,ua=e.prop(p);v,va=e.prop(Or(opts));
  if u is not None and v is not None:
   assert u!=v,(s.model(),u,v)
   idx=len(leaves);leaves.append((path,ua|va));return ('leaf',idx)
  pool=(ua if u is None else set())|(va if v is None else set())
  # Prefer input ordering and zero tests first, and reuse comparisons occurring in both formulas.
  def priority(f):
   t=txt(f);return (0 if f in ua and f in va else 1, len(t)+(16 if '%' in t else 0),t)
  cut=min(pool,key=priority);items=[]
  for val in (True,False):
   s.push();s.add(cut if val else Not(cut));items.append(rec([*path,(cut,val)]));s.pop()
  return ('split',cut,*items)
 tree=rec([]);print(kind,len(leaves),'maxdepth',max(len(h) for h,_ in leaves),'time',round(__import__('time').time()-start,2),flush=True)
 V=' '.join(str(v) for v in vs);gt=f'{kind} {V} ↔ ¬{kind}W k {V}'
 prefix=f'(k {V} : ℤ) '+ ' '.join(f'(d{i} : {txt(q)})' for i,q in enumerate(fields));dims=' '.join('d'+str(i) for i in range(len(fields)))
 def form(t,ok):return txt(t) if ok else '¬'+txt(t)
 defs='C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def'; ss=open('TwoRules.lean').read()
 def leafno(idx):
  hs,facts=leaves[idx];args=' '.join(f'(b{j} : {form(t,v)})' for j,(t,v) in enumerate(hs));out=[f'set_option maxHeartbeats 300000 in',f'theorem {kind}leaf{idx} {prefix} {args} : {gt} := by'];inds=[]
  for j,(f,o) in enumerate(sorted(facts,key=lambda t:(len(txt(t[0])),txt(t[0]),t[1]))):
   a=txt(f);h='true' if o else 'false';prop='True' if o else 'False';out.append(f'  have t{j} : {a} = {prop} := eq_{h} (by omega)');inds.append('t'+str(j))
  out.append(f'  simp only [{defs},'+','.join(inds)+',if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]')
  return out
 pro=['import TwoRules','namespace ExactTwo'];chunk=60
 for group in range((len(leaves)+chunk-1)//chunk):
  out=pro.copy()
  for idx in range(group*chunk,min(len(leaves),(group+1)*chunk)):out+=leafno(idx)
  out.append('end ExactTwo');Path(f'Arith{kind}{group}.lean').write_text('\n'.join(out)+'\n')
 out=[f'import Arith{kind}{g}' for g in range((len(leaves)+chunk-1)//chunk)]+['namespace ExactTwo',f'theorem correct{kind} {prefix} : {gt} := by']
 def emit(t,n):
  if t[0]=='leaf':out.append('  '*(1+n)+f'exact {kind}leaf{t[1]} k {V} {dims} '+ ' '.join(f'b{i}' for i in range(n)));return
  _,cut,l,r=t;out.append('  '*(1+n)+f'by_cases b{n} : {txt(cut)}');i=len(out);emit(l,n+1);out[i]=out[i][:2*n+2]+'· '+out[i][2*n+4:];i=len(out);emit(r,n+1);out[i]=out[i][:2*n+2]+'· '+out[i][2*n+4:]
 emit(tree,0);out.append('end ExactTwo');Path(f'Arith{kind}.lean').write_text('\n'.join(out)+'\n')

if __name__=='__main__':
 for knd in sys.argv[1:] or ['C','S']:make(knd)
