"""Independent exhaustive symbolic certificate for the 7k+1 layer of four-pile pebbling.

No finite cutoff on k or residues. No learned exclusions, reachable-state restrictions,
difference-bound pruning, or saturation-oracle assumptions enter the verification.
Run with z3-solver installed. --rank and --row select independent obligations.
"""
import argparse
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path
import time
import z3

K = z3.Int('k')
R = tuple(z3.Int(f'r{i}') for i in range(4))
ORDERS = tuple(permutations(range(4)))
RULES = {int(n):{tuple(map(int,q.split(','))): tree for q, tree in level.items()}
         for n,level in json.loads((Path(__file__).with_name('rules.json')).read_text()).items()}

def any_of(*terms):
    return z3.Or(*terms) if terms else z3.BoolVal(False)

def all_of(*terms):
    return z3.And(*terms) if terms else z3.BoolVal(True)

def weights(tree, residues):
    if isinstance(tree,bool):
        return z3.BoolVal(tree)
    (coefficients, threshold), left, right = tree
    values = residues if threshold == 'E' else (K, *residues)
    assert len(values) == len(coefficients)
    dot = sum(c*x for c,x in zip(coefficients, values) if c)
    cond = dot % 2 == 0 if threshold == 'E' else dot <= threshold
    return z3.If(cond, weights(left,residues), weights(right,residues))

def paired(q, r):
    return any_of(*[all_of(r[i]==r[j],r[x]==r[y]) for i,j,x,y in
        [(0,1,2,3),(0,2,1,3),(0,3,1,2)] if q[i]==q[j] and q[x]==q[y]])

def two_sorted(q, r):
    active=[r[i] for i in range(4) if q[i]]
    rest=[r[i] for i in range(4) if not q[i]]
    if len(active)==1:
        (x,)=active
        a,b,d=rest
        return any_of(d<=x,all_of(x+2<=d,b<d,b-a<=x,any_of(a+b<=x,(x+a+b)%2==0)))
    x,y=active
    a,b=rest
    return any_of(all_of(a==b,y<a),all_of(x==y,b<=x),
                 all_of(y+2<=b,y-x<=a,any_of((a+x+y)%2==0,x+y+2<=a)))

def at_five(q,r):
    # Piles with equal quotients can be permuted freely.
    terms=[]
    for i,j,s,t in ORDERS:
        order=(q[i],q[j],q[s],q[t])
        if order==(0,0,0,5):
            terms.extend([
                all_of(r[i]==0,r[j]==0,any_of(r[s]==0,
                    all_of(r[t]<=r[s],r[s]!=r[t]+2),all_of(r[s]==1,r[t]==K))),
                all_of(r[i]==0,r[j]==1,r[s]==1,r[t]==2),
                all_of(r[i]==1,r[j]==1,r[s]==1,any_of(r[t]==3,r[t]==K))])
        if order==(0,1,1,3):
            terms.append(all_of(r[j]==0,r[s]==0,
                any_of(all_of(r[i]==0,r[t]>=1),all_of(r[i]==1,r[t]==K))))
    return any_of(*terms)

def at_six(q,r):
    terms=[paired(q,r)]
    for i,j,s,t in ORDERS:
        order=(q[i],q[j],q[s],q[t])
        if order in ((0,1,1,4),(1,1,1,3)):
            terms.append(all_of(*(v==0 for v in r)))
        if order==(0,0,1,5):
            terms.append(all_of(r[i]==1,r[j]==1,r[s]==0,r[t]==0))
    return any_of(*terms)

@lru_cache(None)
def losing(q,r):
    n=sum(q)
    if n in (5,6):
        return z3.simplify(at_five(q,r) if n==5 else at_six(q,r))
    assert 2<=n<=4
    cases=[]
    for order in ORDERS:
        quot=tuple(q[i] for i in order)
        residues=tuple(r[i] for i in order)
        if n==2:
            claim=two_sorted(quot,residues)
        else:
            claim=weights(RULES[n][quot],residues)
        if z3.is_false(claim):
            continue
        # This is a full disjunction over all permutations, with ties broken by quotient.
        order_guard=[a<=b if qi<=qj else a<b for a,b,qi,qj in
                     zip(residues,residues[1:],quot,quot[1:])]
        cases.append(all_of(*order_guard,claim))
    return z3.simplify(any_of(*cases))

def outcomes(q,r,recipient):
    """Apply recipient to BOTH exact alternatives for every legal directed move."""
    result=[]
    for i,j in permutations(range(4),2):
        if q[i] == 0:
            continue
        q0=list(q); q0[i]-=1
        q1=q0.copy(); q1[j]+=1
        r0=list(r); r0[j]=K
        r1=list(r); r1[j]=z3.simplify(r[j]-1)
        result.append(z3.If(r[j]==0,recipient(tuple(q0),tuple(r0)),
                           recipient(tuple(q1),tuple(r1))))
    return result

@lru_cache(None)
def winning_child(q,r):
    if sum(q)==3:
        return z3.Not(losing(q,r))
    return z3.simplify(any_of(*outcomes(q,r,losing)))

def in_allowed(q,r):
    board=[(K+1)*a+x for a,x in zip(q,r)]
    matches=[paired(q,r)]
    for i,j,s,t in ORDERS:
        a,b,c,d=[board[v] for v in (i,j,s,t)]
        matches.extend([all_of(a==b,b==c,a<=K,d==a+4*K+2),
          all_of(a==0,b==0,c==K-2,d==6*K+3),all_of(a==0,b==0,c==K,d==6*K+1),
          all_of(a==1,b==K,c==3*K,d==3*K),
          all_of(a+b==K-1,c==3*K+1,d==3*K+1),
          all_of(a==K-1,b==K,K<=c,c<=K+2,d==5*K+2-c),
          all_of(a==K,b==K,K<=c,2*c<=3*K-1,d==5*K+1-c)])
    return any_of(*matches)

def obligations(n,q):
    assert sum(q)==n
    total = n*(K+1)+sum(R)
    domain=[K>=9,K%2==1,*(x>=0 for x in R),*(x<=K for x in R)]
    # Include every sequence of quotients, for boards in canonical residue order.
    if n in RULES:
        domain += [R[i] <= R[i+1] if q[i]<=q[i+1] else R[i]<R[i+1] for i in range(3)]
    else:
        # These two formulas explicitly permit all permutations. Pick the
        # representative ordered by quotient, then by residue for equal quotients.
        assert tuple(sorted(q)) == q
        domain += [R[i]<=R[i+1] for i in range(3) if q[i]==q[i+1]]
    prediction = weights(RULES[n][q],R) if n in RULES else losing(q,R)
    yield 'boundary',domain+[total==7*K+1,prediction,z3.Not(in_allowed(q,R))]
    if n==3:
        alternatives=outcomes(q,R,losing)
        # Loss iff no move to a losing child, including Q=2 after borrowing.
        yield 'move',domain+[prediction==any_of(*alternatives)]
    else:
        domain+=[total%2==0,total<=7*K+1]
        # In two moves, an even total decreases by two. A Q=3 first move is
        # handled directly by the verified all-parities Q=3 classification.
        choices=outcomes(q,R,winning_child)
        for i,can_win in enumerate(choices):
            yield f'reply{i}',domain+[prediction,z3.Not(can_win)]
        yield 'escape',domain+[z3.Not(prediction),*choices]

def second_solver(smt, timeout):
    import cvc5
    engine=cvc5.Solver()
    engine.setLogic('QF_LIA')
    engine.setOption('tlimit-per',str(1000*timeout))
    reader=cvc5.InputParser(engine)
    reader.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,smt,'obligation')
    while True:
        command=reader.nextCommand()
        if command.isNull():break
        result=command.invoke(engine,reader.getSymbolManager())
        if command.getCommandName()=='check-sat':return result.strip()
        if result.strip():raise RuntimeError(result)
    raise RuntimeError('missing check-sat')

def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--solver',choices=['z3','cvc5'],default='z3')
    arg.add_argument('--rank',type=int,choices=range(3,7))
    arg.add_argument('--row',type=int)
    arg.add_argument('--timeout',type=int,default=180,help='seconds per query, 0 for unlimited')
    arg.add_argument('--only',choices=['boundary','recurrence'])
    arg.add_argument('--smt-dir',type=Path)
    a=arg.parse_args()
    if a.smt_dir:a.smt_dir.mkdir(parents=True,exist_ok=True)
    if a.solver=='z3':print(f'Z3 {z3.get_version_string()}',flush=True)
    else:
        import cvc5
        print(f'cvc5 {cvc5.Solver().getVersion().decode()}',flush=True)
    for n in ([a.rank] if a.rank else range(3,7)):
        rows=[q for q in product(range(n+1),repeat=4) if sum(q)==n and (n in RULES or tuple(sorted(q))==q)]
        for idx,q in enumerate(rows):
            if a.row is not None and a.row!=idx:continue
            start=time.monotonic();checked=0
            for name,query in obligations(n,q):
                if a.only=='boundary' and name!='boundary' or a.only=='recurrence' and name=='boundary':continue
                solver=z3.SolverFor('QF_LIA')
                solver.set(timeout=1000*a.timeout)
                solver.add(*query)
                if a.smt_dir:(a.smt_dir/f'q{n}-{idx}-{name}.smt2').write_text(solver.to_smt2())
                if a.solver=='cvc5':
                    verdict=second_solver(solver.to_smt2(),a.timeout)
                    if verdict!='unsat':raise RuntimeError((n,q,name,verdict))
                else:
                    outcome=solver.check()
                    if outcome!=z3.unsat:
                        raise RuntimeError((n,q,name,outcome,solver.model() if outcome==z3.sat else solver.reason_unknown()))
                checked+=1
            print(f'Q{n} row {idx+1}/{len(rows)} {q}: {checked} UNSAT [{time.monotonic()-start:.1f}s]',flush=True)
            losing.cache_clear();winning_child.cache_clear()
if __name__=='__main__':main()
