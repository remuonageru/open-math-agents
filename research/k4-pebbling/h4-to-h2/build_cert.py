from pathlib import Path
import pickle,sys

def tree(t):
    if isinstance(t,int):return f'.leaf {t}'
    i,l,r=t
    return f'.split {i//2} ({tree(l)}) ({tree(r)})'

qs=[int(x) for x in sys.argv[1:]] or list(range(15))
for q in qs:
    values=pickle.loads(Path(f'cert{q}.pkl').read_bytes())
    lines=['import H4Verify','namespace PebbleH4','set_option maxHeartbeats 100000000','set_option maxRecDepth 150000']
    for m in range(12):
        vs=values[12*m:12*(m+1)];ts=[tree(x) for x in vs]
        lines += [f'def cert{q}_{m} : Ix → Tree := ![',',\n'.join(ts)+']',f'theorem valid{q}_{m} : ∀ n : Ix, checkTree {q} {m} n kval tval (cert{q}_{m} n) = true := by', '  intro n; fin_cases n <;> decide +kernel']
    lines.extend([f'theorem cases{q} (m n : Ix) (u v : ℕ) : Case {q} m n (9+2*(u:ℤ)) v := by','  fin_cases m'])
    for m in range(12):lines += [f'  · change Case {q} {m} n (9+2*(u:ℤ)) v',f'    simpa only [ev_kval,ev_tval] using (tree_sound {q} {m} n kval tval _ (valid{q}_{m} n) u v)']
    lines+=['end PebbleH4'];Path(f'H4T{q}.lean').write_text('\n'.join(lines)+'\n')
