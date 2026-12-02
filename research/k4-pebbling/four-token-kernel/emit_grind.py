"""Reconstruct a row's scalar Lean obligations and their optional arithmetic/propositional proofs.

The checked-in J files contain an ordinary Lean translation of the minimized
propositional proof. This generator emits equivalent obligations with `grind`
as the propositional checker. SAT search selects hints only; Lean checks them.
"""
import argparse,time
from itertools import product
from pathlib import Path
import z3 as Z
from row_semantics import dom,dbm,V,VV,K,R,Sum,moves,when_move,child_win,formula,tree4,enc
Qs=[q for q in product(range(5),repeat=4) if sum(q)==4]
def ar(t):
 if Z.is_int_value(t):return str(t.as_long())
 if t.num_args()==0:return str(t)
 vs=[ar(x) for x in t.children()]
 op={Z.Z3_OP_ADD:'+', Z.Z3_OP_MUL:'*',Z.Z3_OP_MOD:'%',Z.Z3_OP_SUB:'-'}.get(t.decl().kind())
 if op:return '('+(' '+op+' ').join(vs)+')'
 if t.decl().kind()==Z.Z3_OP_UMINUS:return '(-'+vs[0]+')'
 raise ValueError(t)
def kids(t):
 return list(t.children())
def compound(t):
 return Z.is_and(t) or Z.is_or(t) or Z.is_not(t) or Z.is_app_of(t,Z.Z3_OP_ITE) or (Z.is_eq(t) and t.arg(0).sort()==Z.BoolSort())
def atom(t):
 if Z.is_true(t):return 'True'
 if Z.is_false(t):return 'False'
 op={Z.Z3_OP_LE:'≤',Z.Z3_OP_GE:'≥',Z.Z3_OP_LT:'<',Z.Z3_OP_GT:'>',Z.Z3_OP_EQ:'=',Z.Z3_OP_DISTINCT:'≠'}[t.decl().kind()]
 return '('+ar(t.arg(0))+' '+op+' '+ar(t.arg(1))+')'
def expr(t,ab={}):
 if not compound(t):return ab.get(t.sexpr(),atom(t))
 vs=[expr(x,ab) for x in kids(t)]
 if Z.is_app_of(t,Z.Z3_OP_ITE):return '(if '+vs[0]+' then '+vs[1]+' else '+vs[2]+')'
 if Z.is_not(t):return '(¬'+vs[0]+')'
 op=' ∧ ' if Z.is_and(t) else ' ∨ ' if Z.is_or(t) else ' ↔ '
 return '('+op.join(vs)+')'
def collect(g):
    out={}
    def walk(x):
        if x.get_id() in out:return
        if compound(x):
            for e in x.children():walk(e)
        elif not Z.is_true(x) and not Z.is_false(x):out[x.get_id()]=x
    walk(g)
    return list(out.values())
def get(i):
 q=Qs[i]; geo=dom(q);dm=dbm(geo)
 ds=Z.simplify(Z.And(*[VV[j]-VV[l]<=v for j,l,v in geo],K%2==1,Sum(*R)%2==0,4*(K+1)+Sum(*R)<=7*K+1),arith_lhs=True)
 ps=Z.simplify(formula(tree4[enc(q)],R),arith_lhs=True)
 rs=[Z.simplify(when_move(q,V,a,b,dm,child_win),arith_lhs=True) for a,b in moves(q)]
 tests=[Z.simplify(Z.Or(Z.Not(ps),r)) for r in rs]+[Z.simplify(Z.Or(ps,Z.Not(Z.And(*rs))))]
 return ds,tests
def make_evaluator(root,atoms):
 ids={a.get_id():i for i,a in enumerate(atoms)}
 ops=[];memo={}
 def walk(t):
  if t.get_id() in memo:return memo[t.get_id()]
  if t.get_id() in ids:op=('a',ids[t.get_id()])
  elif Z.is_false(t) or Z.is_true(t):op=('c',Z.is_true(t))
  else:
   vs=tuple(walk(x) for x in t.children()); op=(t.decl().kind(),vs)
  memo[t.get_id()]=len(ops);ops.append(op);return len(ops)-1
 target=walk(root)
 def witness(assignment):
  vs=[];supports=[]
  for op,i in ops:
   if op=='a':v=assignment[i];su={i+1 if v else -(i+1)}
   elif op=='c':v=i;su=frozenset()
   elif op==Z.Z3_OP_NOT:v=not vs[i[0]];su=supports[i[0]]
   elif op in (Z.Z3_OP_AND,Z.Z3_OP_OR):
    dist=(op==Z.Z3_OP_OR);w=[j for j in i if vs[j]==dist];v=dist if w else not dist
    if w:su=min((supports[j] for j in w),key=len)
    else:su=set().union(*(supports[j] for j in i))
   elif op==Z.Z3_OP_ITE:
    j=i[1] if vs[i[0]] else i[2];v=vs[j];su=supports[i[0]]|supports[j]
    if vs[i[1]]==vs[i[2]]:su=min([su,supports[i[1]]|supports[i[2]]],key=len)
   elif op==Z.Z3_OP_EQ:
    v=vs[i[0]]==vs[i[1]];su=supports[i[0]]|supports[i[1]]
   else:raise ValueError(op)
   vs.append(v);supports.append(su)
  assert vs[target]==False
  return sorted(supports[target], key=abs)
 return witness

def clauses(d,g,atoms,i,ix):
 start=time.monotonic(); abstractions=[Z.Bool('b'+str(x)) for x in range(len(atoms))];vmap={x.get_id():j for j,x in enumerate(abstractions)}
 abstract=Z.substitute(g,*zip(atoms,abstractions)); witness=make_evaluator(g,atoms)
 sat=Z.SolverFor('QF_FD');sat.add(Z.Not(abstract));arith=Z.Solver();arith.set('smt.core.minimize',True);arith.add(d)
 for a,b in zip(atoms,abstractions):arith.add(a==b)
 out=[]
 while sat.check()==Z.sat:
  m=sat.model();v=[Z.is_true(m.eval(k,model_completion=True)) for k in abstractions];labels=witness(v)
  lits=[abstractions[n-1] if n>0 else Z.Not(abstractions[-n-1]) for n in labels]
  if arith.check(*lits)!=Z.unsat:raise RuntimeError('arith SAT')
  core=arith.unsat_core();row=[1+vmap[x.arg(0).get_id() if Z.is_not(x) else x.get_id()] for x in core];row=[-n if Z.is_not(x) else n for n,x in zip(row,core)];out.append(row)
  sat.add(Z.Not(Z.And(*core)))
  if len(out)%250==0:print('progress',i,ix,len(atoms),len(out),round(time.monotonic()-start,2),flush=True)
 print('stored',i,ix,len(atoms),len(out),round(time.monotonic()-start,2),flush=True)
 return out
def produce(i,ix,d,g):
 atoms=collect(g); lab=f'{i}_{ix}';theorem='q4_'+lab
 gexpr=expr(g); dexpr=expr(d)
 hd='theorem '+theorem+' (k r0 r1 r2 r3 : ℤ) (domain : '+dexpr+') :\n'+gexpr+' := by\n'
 if Z.is_true(g):return hd+'  trivial\n'
 idx={a.sexpr():f'(p{j}=true)' for j,a in enumerate(atoms)}
 cls=clauses(d,g,atoms,i,ix);sig=' ('+' '.join('p'+str(j) for j in range(len(atoms)))+' : Bool)\n'
 for l,c in enumerate(cls):sig+=f'    (_g{l} : ¬('+' ∧ '.join(('¬' if n<0 else '')+f'(p{abs(n)-1}=true)' for n in c)+'))\n'
 lemma='private theorem boolean'+lab+sig+': '+expr(g,idx)+' := by\n  simp only [ite_prop_iff_or]\n  grind (splits := 10000) only\n'
 ints='  have proof := boolean'+lab+' '+' '.join(f'(decide {atom(a)})' for a in atoms)+'\n  simp only [decide_eq_true_eq] at proof\n  apply proof <;> clear proof <;> omega\n'
 return lemma+hd+ints

def main():
 ap=argparse.ArgumentParser();ap.add_argument('row',type=int,choices=range(35));ap.add_argument('output',type=Path);a=ap.parse_args()
 d,gs=get(a.row);source='import Mathlib.Data.Int.Basic\nimport Mathlib.Logic.Basic\nnamespace Q4Recurrence\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n'
 for i,g in enumerate(gs):source+=produce(a.row,i,d,g)+'\n'
 source+='end Q4Recurrence\n#print axioms Q4Recurrence.q4_'+str(a.row)+'_'+str(len(gs)-1)+'\n'
 a.output.write_text(source)
if __name__=='__main__':main()
