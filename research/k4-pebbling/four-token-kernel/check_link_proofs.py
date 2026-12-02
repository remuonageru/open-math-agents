"""Optional CPC/Ethos proof replay for equality of pruned and full reply predicates."""
from pathlib import Path
import argparse,sys,tempfile
from itertools import product
from check_links import queries,full
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'all-token-proof'))
from check_proofs import check_object

def main():
    p=argparse.ArgumentParser();p.add_argument('ethos',type=Path);p.add_argument('signature',type=Path);p.add_argument('--row',type=int);p.add_argument('--timeout',type=int,default=180);a=p.parse_args()
    rows=[q for q in product(range(5),repeat=4) if sum(q)==4]
    with tempfile.TemporaryDirectory() as td:
        for row,q in enumerate(rows):
            if a.row is not None and a.row!=row:continue
            n=size=0
            for name,solver in queries(row,q):
                size+=check_object(solver.to_smt2(),Path(td),a.ethos.resolve(),a.signature.resolve(),a.timeout)
                n+=1
            print(f'row {row} {q}: {n} correct proof objects, {size} bytes',flush=True)
            full.losing.cache_clear();full.winning_child.cache_clear()
if __name__=='__main__':main()
