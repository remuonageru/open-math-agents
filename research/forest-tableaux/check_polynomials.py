"""Check the identities in Z[q] directly by enumerating two-row tableaux."""
from collections import Counter
from functools import cache
from itertools import combinations
import sys

@cache
def choose(top, bottom):
    if not 0 <= bottom <= top:
        return Counter()
    if bottom == 0 or bottom == top:
        return Counter({0: 1})
    return choose(top-1, bottom) + shift(choose(top-1, bottom-1), top-bottom)

def shift(p, amount):
    return Counter({i+amount: a for i, a in p.items()})

def subtract(lhs, rhs):
    out=lhs.copy()
    out.subtract(rhs)
    return Counter({i:a for i,a in out.items() if a})

def power_minus_one(p, k):
    return subtract(shift(p,k),p)

def tableaux(n):
    spectrum=Counter()
    for lower in combinations(range(3*n),n):
        # The j-th (zero-indexed) lower cell must follow at least j upper cells.
        if any(i<2*j for j,i in enumerate(lower)):
            continue
        s=set(lower)
        spectrum[sum(i for i in lower if i>0 and i-1 not in s)]+=1
    return spectrum

for n in range(1, int(sys.argv[1]) + 1):
    t=tableaux(n)
    b=choose(3*n,n)
    assert t==subtract(b,choose(3*n,n-2))
    f=subtract(choose(3*n+1,n),shift(choose(3*n+1,n-1),n+2))
    assert all(a>=0 for a in f.values())
    assert power_minus_one(f,2*n+2)==power_minus_one(choose(3*n+1,n),n+2)
    d=subtract(t,f)
    assert power_minus_one(power_minus_one(d,2*n+1),2*n+2)==power_minus_one(
        power_minus_one(power_minus_one(b,n-1),n),n+2)
    for k in [n,n+2]:
        residues=Counter()
        for exponent,coeff in d.items(): residues[exponent % k] += coeff
        assert not any(residues.values())
    print(n, sum(t.values()), max(t), 'OK')
