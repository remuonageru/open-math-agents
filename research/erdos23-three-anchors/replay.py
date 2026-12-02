"""Check the nonconsecutive two-anchor 25-vertex finite certificates with Python integers."""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

import sys
HERE = Path(__file__).resolve().parent / sys.argv[1]
ANCHORS = {"path":(0,2,1),"split":(0,1,3)}[sys.argv[1]]
VARIABLE = [(5+i, 5+(i+1)%5) for i in range(5)]
VARIABLE += [(10+i, 5+(ANCHORS[i]+k)%5) for i in range(3) for k in (0, 2, 3)]
VARIABLE += list(itertools.combinations(range(10,13),2))
FIXED = [(i, (i+1)%5) for i in range(5)]
FIXED += [(i, 5+(i+k)%5) for i in range(5) for k in (1, 4)]
FIXED += [(a, 10+i) for i,a in enumerate(ANCHORS)]
EDGES = VARIABLE + FIXED


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bit(mask, index):
    return (mask >> index) & 1


def check_bipartite(keep):
    color = {}
    for x in range(13):
        if not bit(keep, x) or x in color:
            continue
        color[x] = 0
        pending = [x]
        while pending:
            u = pending.pop()
            for a, b in EDGES:
                if u not in (a, b):
                    continue
                v = b if u == a else a
                if not bit(keep, v):
                    continue
                if v in color:
                    require(color[v] != color[u], "invalid induced bipartite row")
                else:
                    color[v] = 1 - color[u]
                    pending.append(v)


def forced_neighbors(cell):
    return [b if a == cell else a for a, b in FIXED if cell == a or cell == b]


def degree_upper(cell, size):
    # A vertex degree is at most 12. Across an actual edge the degree sum is at
    # most 20. The neighbors of a pentagon root are completely determined.
    return min([12]+[20-sum(size[k] for k in forced_neighbors(root))
                     for root in forced_neighbors(cell) if root < 5])


def evaluate_stars(size, terms):
    minimum = [0]*13
    count = 0
    for cell, population in enumerate(size):
        if not terms or not population:
            continue
        axes = [b if a == cell else a for a, b in VARIABLE if cell in (a, b)]
        axes = [a for a in axes if size[a]]
        star = [0]*13
        for a, b in FIXED:
            if a == cell:
                star[b] = size[b]
            if b == cell:
                star[a] = size[a]
        # Compile only the terms that depend on the cell's own neighborhood.
        local = []
        for weight, (tag, *args) in terms:
            if tag == "root":
                local.append((0, weight, args[0]))
            if tag == "flex":
                paint, keep = args
                if bit(keep, cell):
                    same = [j for j in range(13) if size[j] and bit(paint, j) == bit(paint, cell)]
                    local.append((1, weight, same))
            if tag == "link":
                root, edge = args
                if root == cell:
                    a, b = VARIABLE[edge]
                    local.append((2, weight, b if a == cell else a))
            if tag == "hall":
                a, b, c, threshold = args
                if cell == a:
                    local.append((3, weight, (b, c, threshold)))
                if cell == b:
                    local.append((4, -weight, (a, c, max(0, size[c]-threshold))))
        lowest = None
        for values in itertools.product(*(range(size[a]+1) for a in axes)):
            for a, n in zip(axes, values):
                star[a] = n
            degree = sum(star)
            if degree > degree_upper(cell, size):
                continue
            value = 0
            for mode, weight, arg in local:
                if mode == 0:
                    value += weight * degree * star[arg]
                elif mode == 1:
                    value += weight * max(0, 2*sum(star[j] for j in arg)-degree)
                elif mode == 2:
                    value += weight * star[arg]
                else:
                    other, center, threshold = arg
                    if (star[center] >= threshold if mode == 3 else star[center] <= threshold):
                        value += weight * star[other]
            lowest = value if lowest is None else min(value, lowest)
            count += 1
        if lowest is None:
            return None, count
        minimum[cell] = lowest
    return sum(s*x for s, x in zip(size, minimum)), count


def replay_certificate(size, rows):
    coeff = [0]*len(EDGES)
    rhs = 0
    stars = []
    for record, weight in rows:
        tag, *args = record
        require(isinstance(weight, int) and (tag == "link" or weight > 0), "invalid multiplier")
        if tag in ("low", "high", "root"):
            if tag == "root":
                a, = args
                sign = -size[a]
                rhs -= 26*weight*size[a]
                stars.append((weight, record))
            else:
                sign = -1 if tag == "low" else 1
                rhs += weight*(-100 if tag == "low" else 121)
            for i in range(len(EDGES)):
                coeff[i] += weight*sign
        elif tag in ("cut", "flex", "bip"):
            mask = args[0]
            if tag == "bip":
                check_bipartite(mask)
                test = lambda a, b: not (bit(mask, a) and bit(mask, b))
            else:
                test = lambda a, b: bit(mask, a) == bit(mask, b)
                if tag == "flex":
                    keep = args[1]
                    require(all(not(bit(keep, a) and bit(keep, b)) for a, b in EDGES), "flexible set has an edge")
                    stars.append((weight, record))
            for i, (a, b) in enumerate(EDGES):
                if test(a, b):
                    coeff[i] -= weight
            rhs -= weight*(51 if tag == "bip" else 26)
        elif tag == "rroot":
            # Sum degrees over all neighbors of the pentagon root j and subtract m.
            j, = args
            require(0 <= j < 5, "invalid pentagon root")
            neighbors = forced_neighbors(j)
            for edge, (a,b) in enumerate(EDGES):
                coeff[edge] += weight*((a in neighbors)+(b in neighbors)-1)
            rhs -= 26*weight
        elif tag == "ext":
            # Every adjacent pair has exterior of total vertex degree at least 52.
            j, = args
            require(0 <= j < 5, "invalid pentagon root")
            covered = set(forced_neighbors(j)) | set(forced_neighbors((j+1)%5))
            for edge, (a,b) in enumerate(EDGES):
                coeff[edge] -= weight*((a not in covered)+(b not in covered))
            rhs -= 52*weight
        elif tag == "top":
            j, = args
            require(0 <= j < 13, "invalid degree class")
            rhs += weight*size[j]*degree_upper(j, size)
            for edge, (a,b) in enumerate(EDGES):
                if j in (a,b):
                    coeff[edge] += weight
        elif tag == "tri":
            require(len(set(args)) == 3, "repeated triangle cell")
            for a, b, c in (args, args[1:]+args[:1], args[2:]+args[:2]):
                edge = (a, b) if (a,b) in EDGES else (b,a)
                coeff[EDGES.index(edge)] += weight*size[c]
            a, b, c = args
            rhs += 2*weight*size[a]*size[b]*size[c]
        elif tag == "link":
            a, edge = args
            require(a in VARIABLE[edge], "incidence equality uses wrong endpoint")
            coeff[edge] -= weight
            stars.append((weight, record))
        elif tag == "hall":
            a, b, c, threshold = args
            require(len({a,b,c}) == 3 and threshold >= 1, "invalid Hall row")
            stars.append((weight, record))
        else:
            raise ValueError(f"unknown rule {tag}")
    edge_floor = sum((min(0,w) if i < len(VARIABLE) else w)*size[a]*size[b]
                     for i, ((a,b),w) in enumerate(zip(EDGES,coeff)))
    star_floor, count = evaluate_stars(size, stars)
    if star_floor is None:
        return None, count
    gap = edge_floor + star_floor - rhs
    require(gap > 0, f"certificate gap {gap} for sizes {size}")
    return gap, count


def expand_tape(words):
    for word in words:
        label = word % (1<<24)
        length = 1+word//(1<<24)
        require(1<=length<=4096, "run length out of range")
        for j in range(length):
            yield label + (j if label >= 1<<20 else 0)


def main():
    limit = int((HERE/'exceptions.txt').read_text())
    require(3<=limit<=20,"invalid population limit")
    raw = {}
    for f in sorted(HERE.glob('certificates-*.jsonl')):
        for line in f.read_text().splitlines():
            ix,shape,rows=json.loads(line)
            require(ix not in raw,"duplicate weighted witness")
            raw[ix]=(shape,rows)
    tapes = {}
    for line in (HERE/'cuts.txt').read_text().splitlines():
        t,u,v,a,*words=map(int,line.split())
        require((t,u,v,a) not in tapes,"duplicate population band")
        tapes[t,u,v,a]=words
    tally=Counter()
    gaps=[]
    for t in range(1,limit+1):
        for u in range(1,t+1):
            for v in range(1,limit-t-u+1):
                n=20-t-u-v
                for a in range(n+1):
                    tape=iter(expand_tape(tapes.pop((t,u,v,a))))
                    for b in range(n-a+1):
                        for c in range(n-a-b+1):
                            for d in range(n-a-b-c+1):
                                e=n-a-b-c-d
                                key=[t,u,v,a,b,c,d,e]
                                size=[1]*5+key[3:]+key[:3]
                                label=next(tape)
                                reflection=(c,b,a,e,d) if ANCHORS[1]==2 else (b,a,e,d,c)
                                canonical=t>u or (a,b,c,d,e)<=reflection
                                if not canonical:
                                    require(label==4096,"missing reflection")
                                    tally['reflections']+=1
                                elif label<4096:
                                    price=sum(size[i]*size[j] for i,j in EDGES if bit(label,i)==bit(label,j))
                                    require(price<=(99 if label==0 else 25),"invalid density or cut")
                                    tally['cheap']+=1
                                elif 8192<=label<16384:
                                    mask=label-8192
                                    check_bipartite(mask)
                                    require(sum(size[i]*size[j] for i,j in EDGES if not (bit(mask,i) and bit(mask,j)))<=51,"bad extension cost")
                                    tally['bipartite']+=1
                                elif 16384<=label<24576:
                                    mask=label-16384
                                    require(all(not (bit(mask,i) and bit(mask,j)) for i,j in EDGES),"nonindependent")
                                    require(sum(size[j] for j in range(13) if bit(mask,j))>=13,"independent set too small")
                                    tally['large_independent']+=1
                                elif 24576<=label<24581:
                                    root=label-24576
                                    require(sum(size[k] for j in (root,(root+1)%5) for k in forced_neighbors(j))>20,"degree sum too small")
                                    tally['degree_pair']+=1
                                else:
                                    require(label>=1<<20,"unknown witness")
                                    archived,rows=raw.pop(label-(1<<20))
                                    require(archived==key,"mismatched profile")
                                    if rows=='empty':
                                        require(any(size[j] and sum(size[r] for r in forced_neighbors(j))>degree_upper(j,size) for j in range(13)),"nonempty neighborhood")
                                        gap,stars=None,0
                                    else:
                                        gap,stars=replay_certificate(size,rows)
                                    tally['empty' if gap is None else 'strong' if stars else 'coarse']+=1
                                    tally['stars']+=stars
                                    if gap is not None:gaps.append(gap)
                    require(next(tape,None) is None,"unused runs")
    require(not raw and not tapes,"unused certificate data")
    print(json.dumps(dict(sorted(tally.items()))|{"max_exceptions":limit,"minimum_gap":min(gaps,default=None)},indent=2))


if __name__=="__main__":
    main()
