"""Replay arithmetic proof trees on the three-anchor pentagon templates."""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

import sys
HERE = Path(__file__).resolve().parent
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


def replay_certificate(size, rows, assumptions):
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
        elif tag in ("repair", "maprepair", "edgeRepair"):
            if tag == "repair":
                mask,cell,mode = args
                require(0 <= mask < 8 and 5 <= cell < 13, "invalid sign pattern or cell")
                phase = list(range(5))*2 + [(a+(1 if bit(mask,i) else -1))%5 for i,a in enumerate(ANCHORS)]
                roots = [a if a<5 else b for a,b in FIXED if cell in (a,b) and min(a,b)<5]
                root = roots[0] if mode == -1 else mode
                require(root in roots, "vertex is not adjacent to the chosen root")
                flag = -1
            else:
                code,cell,root,mode,*rest = args
                flag = rest[0] if tag == "edgeRepair" else -1
                require(0 <= code < 5**13 and 0 <= cell < 13 and 0 <= root < 13 and root != cell,
                        "invalid arbitrary-pentagon map")
                phase = [(code//(5**i))%5 for i in range(13)]
            require(mode in (-1,root) and size[root]==1 and size[cell]>0, "invalid repair endpoint")
            if flag < 0:
                require((cell,root) in FIXED or (root,cell) in FIXED, "endpoints need a fixed edge")
            else:
                require(size[cell]==1 and 0 <= flag < len(VARIABLE) and
                        {cell,root}==set(VARIABLE[flag]), "conditional edge must have singleton endpoints")
            population=size[cell]
            rhs -= weight*(132*population if flag<0 else 100)
            for i,(a,b) in enumerate(EDGES):
                delta = 2 if phase[a]==phase[b] else int((phase[a]-phase[b])%5 in (2,3))
                in_cell = int(cell in (a,b))
                in_root = int(root in (a,b))
                coefficient = -population - 2*delta*(population-in_cell)*(1-in_root)
                coefficient -= in_cell if mode==-1 else population*in_root
                if i==flag:
                    coefficient += 32
                coeff[i] += weight*coefficient
        elif tag == "bound":
            edge, direction, pivot = args
            require(tuple(record) in assumptions, "bound outside its branch")
            require(0 <= edge < len(VARIABLE) and direction in (-1,1), "invalid integer split")
            coeff[edge] += weight*direction
            rhs += weight*direction*pivot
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



def replay_tree(size,tree,assumptions=()):
    if tree[0] == "leaf":
        require(len(tree)==2,"malformed leaf")
        gap, stars = replay_certificate(size,tree[1],assumptions)
        require(gap is not None and gap>0,"no positive contradiction")
        return 1,gap
    require(len(tree)==5 and tree[0]=="split","malformed split")
    _,edge,pivot,left,right=tree
    require(isinstance(edge,int) and 0<=edge<len(VARIABLE) and isinstance(pivot,int),"invalid split pivot")
    a,b = replay_tree(size,left,assumptions+(("bound",edge,1,pivot),))
    c,d = replay_tree(size,right,assumptions+(("bound",edge,-1,pivot+1),))
    return a+c,min(b,d)


def main():
    filename = Path(sys.argv[2])
    seen=set()
    stats=Counter()
    min_gap=None
    for line in filename.read_text().splitlines():
        idx,z,tree=json.loads(line)
        require(idx not in seen and len(z)==8 and all(isinstance(a,int) for a in z) and sum(z)==20 and min(z)>=0 and min(z[:3])>0,"bad profile")
        seen.add(idx)
        size=[1]*5+z[3:]+z[:3]
        leaves,gap=replay_tree(size,tree)
        stats[str(sum(z[:3]))+" exceptions"]+=1
        stats["profiles"]+=1
        stats["certificate leaves"]+=leaves
        min_gap=gap if min_gap is None else min(min_gap,gap)
    print(json.dumps(dict(stats)|{"minimum gap":min_gap},indent=2))


if __name__=="__main__":
    main()
