"""Verify each reduced reply predicate against the independent, unpruned finite move tree."""
import argparse
from importlib.util import spec_from_file_location, module_from_spec
from itertools import product
from pathlib import Path
import z3
import row_semantics as reduced
root=Path(__file__).resolve().parent

def load_source(name, file):
    spec=spec_from_file_location(name,file)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

full=load_source('unpruned',root.parent/'all-token-proof'/'check.py')

def queries(row,q):
    domain=reduced.dom(q)
    M=reduced.dbm(domain)
    facts=[reduced.VV[i]-reduced.VV[j]<=bound for i,j,bound in domain]
    a=full.outcomes(q,full.R,full.winning_child)
    for (i,j),truth in zip(reduced.moves(q),a,strict=True):
        compact=reduced.when_move(q,reduced.V,i,j,M,reduced.child_win)
        s=z3.SolverFor('QF_LIA');s.add(*facts,compact!=truth)
        yield f'{row}-{i}-{j}',s

def main():
    p=argparse.ArgumentParser();p.add_argument('--row',type=int);p.add_argument('--smt-dir',type=Path);a=p.parse_args()
    if a.smt_dir:a.smt_dir.mkdir(parents=True,exist_ok=True)
    rows=[q for q in product(range(5),repeat=4) if sum(q)==4]
    for row,q in enumerate(rows):
        if a.row is not None and row!=a.row:continue
        count=0
        for name,solver in queries(row,q):
            if a.smt_dir:(a.smt_dir/(name+'.smt2')).write_text(solver.to_smt2())
            if solver.check()!=z3.unsat:raise RuntimeError((name,solver.model()))
            count+=1
        print(f'row {row} {q}: {count} equal predicate pairs',flush=True)
        full.losing.cache_clear();full.winning_child.cache_clear()
if __name__=='__main__':main()
