"""Check cvc5's individual arithmetic proof objects with the independent Ethos kernel."""
import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import time
import cvc5,z3
from check import RULES,losing,winning_child,obligations

def check_object(source, directory, ethos, signature, timeout):
    problem=directory/'obligation.smt2'
    proof=directory/'obligation.eo'
    problem.write_text('(set-logic QF_LIA)\n'+source)
    prover=cvc5.Solver()
    prover.setLogic('QF_LIA')
    prover.setOption('produce-proofs','true')
    prover.setOption('proof-format-mode','cpc')
    prover.setOption('tlimit-per',str(timeout*1000))
    reader=cvc5.InputParser(prover)
    reader.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,source,'query')
    while True:
        command=reader.nextCommand()
        if command.isNull():raise RuntimeError('No check-sat command')
        response=command.invoke(prover,reader.getSymbolManager()).strip()
        if command.getCommandName()=='check-sat':
            if response!='unsat':raise RuntimeError(response)
            break
        if response:raise RuntimeError(response)
    # The Python binding returns a parenthesized list of Eunoia commands.
    output=prover.proofToString(prover.getProof()[0],cvc5.ProofFormat.CPC)
    if isinstance(output,str):output=output.encode()
    output=output.strip()
    assert output.startswith(b'(\n') and output.endswith(b'\n)')
    proof.write_bytes(output[2:-1])
    verified=subprocess.run([ethos,'--require-proof-of-false','--include='+str(signature),
        '--reference='+str(problem),str(proof)],capture_output=True,text=True,timeout=timeout)
    if verified.returncode or verified.stdout.strip()!='correct':
        raise RuntimeError((verified.returncode,verified.stdout,verified.stderr))
    return len(output)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('ethos',type=Path)
    ap.add_argument('signature',type=Path)
    ap.add_argument('--rank',type=int,choices=range(3,7))
    ap.add_argument('--row',type=int)
    ap.add_argument('--timeout',type=int,default=300)
    a=ap.parse_args()
    print('cvc5',cvc5.Solver().getVersion().decode(),flush=True)
    print('CPC signature SHA256',sha256(a.signature.read_bytes()).hexdigest(),flush=True)
    print('Ethos binary SHA256',sha256(a.ethos.read_bytes()).hexdigest(),flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        for n in ([a.rank] if a.rank else range(3,7)):
            rows=[q for q in product(range(n+1),repeat=4) if sum(q)==n and (n in RULES or tuple(sorted(q))==q)]
            for row,q in enumerate(rows):
                if a.row is not None and row!=a.row:continue
                count=size=0
                tick=time.monotonic()
                for name,query in obligations(n,q):
                    solver=z3.SolverFor('QF_LIA');solver.add(*query)
                    try: size+=check_object(solver.to_smt2(),Path(tmp),a.ethos.resolve(),a.signature.resolve(),a.timeout)
                    except Exception as e:raise RuntimeError((n,row,q,name)) from e
                    count+=1
                print(f'Q{n} row {row+1}/{len(rows)} {q}: {count} correct proof objects; {size} bytes; {time.monotonic()-tick:.1f}s',flush=True)
                losing.cache_clear()
                winning_child.cache_clear()
if __name__=='__main__':main()
