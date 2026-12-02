"""Find the best pentagon sign assignment by a unit-capacity minimum cut.

The argument is an undirected graph with vertices numbered 0 through n-1.
Its edge list and five distinct consecutive pentagon vertices are JSON arrays.
"""
import json
import sys
from collections import deque


def classify(n, edges, cycle):
    if len(cycle) != 5 or len(set(cycle)) != 5 or any(not 0 <= x < n for x in cycle):
        raise ValueError("expected five distinct cycle vertices")
    neighbors = [set() for _ in range(n)]
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n) or x == y or y in neighbors[x]:
            raise ValueError("expected a simple undirected edge list")
        neighbors[x].add(y)
        neighbors[y].add(x)
    if not all(cycle[(i+1)%5] in neighbors[x] for i, x in enumerate(cycle)):
        raise ValueError("the five supplied vertices do not form a pentagon")
    if any(neighbors[x] & neighbors[y] for x,y in edges):
        raise ValueError("the graph contains a triangle")
    exceptional = []
    label = []
    for x in range(n):
        seen = {i for i,y in enumerate(cycle) if y in neighbors[x]}
        if len(seen) == 1:
            exceptional.append(True)
            label.append(next(iter(seen)))
        else:
            matching = [i for i in range(5) if seen == {(i-1)%5, (i+1)%5}]
            if len(matching) != 1:
                raise ValueError("the pentagon does not dominate the graph")
            exceptional.append(False)
            label.append(matching[0])
    return exceptional, label


def network(n, edges, exc, anchor, keep):
    """Return a directed network. Source and sink occupy labels n and n+1."""
    cap = [[0]*(n+2) for _ in range(n+2)]
    for a, b in edges:
        if a not in keep or b not in keep:
            continue
        for x,y in ((a,b),(b,a)):
            if not exc[x]:
                continue
            dist = (anchor[y]-anchor[x]) % 5
            if dist in (2,3):
                force_plus = (dist==3) if exc[y] else (dist==2)
                if force_plus:
                    cap[n][x] += 1
                else:
                    cap[x][n+1] += 1
            if exc[y] and dist==4:
                cap[x][y] += 1
    return cap


def mincut(cap):
    """Integral augmenting paths, with the last residual reachability cut."""
    n = len(cap)-2
    source, sink = n,n+1
    residual = [row.copy() for row in cap]
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, capacity in enumerate(residual[x]):
                if capacity > 0 and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            value = sum(cap[x][y] for x in parent for y in range(n+2) if y not in parent)
            if value != flow:
                raise ArithmeticError("primal and dual network values disagree")
            return flow, set(parent)-{source}
        path = []
        y = sink
        while y != source:
            x = parent[y]
            path.append((x,y))
            y = x
        amount = min(residual[x][y] for x,y in path)
        for x,y in path:
            residual[x][y] -= amount
            residual[y][x] += amount
        flow += amount


def solve(n, edges, cycle, remove=()):
    exc, anchor = classify(n,edges,cycle)
    keep = set(range(n)) - set(remove)
    value, positive = mincut(network(n,edges,exc,anchor,keep))
    color = [(a + (1 if x in positive else -1))%5 if exc[x] else a for x,a in enumerate(anchor)]
    retained = [(x,y) for x,y in edges if x in keep and y in keep]
    bad = sum(2 if color[x]==color[y] else int((color[x]-color[y])%5 in (2,3)) for x,y in retained)
    if value != bad:
        raise ArithmeticError("independent phase score disagrees with minimum cut")
    sides = [[(i-k)%5 in (1,3) for i in color] for k in range(5)]
    losses = [sum(side[x]==side[y] for x,y in retained) for side in sides]
    if sum(losses) != len(retained)+2*value:
        raise ArithmeticError("five-cut score identity failed")
    return {"deficit": value, "phase": color, "cut_costs_on_retained_graph": losses}


def exhaustive_test():
    from itertools import combinations, product
    import random
    rng = random.Random(23025)
    comparisons = 0
    for _ in range(128):
        n = rng.randint(8,16)
        neighbors = [set() for _ in range(n)]
        edges = []
        def add(x,y):
            if y not in neighbors[x] and not (neighbors[x] & neighbors[y]):
                neighbors[x].add(y); neighbors[y].add(x); edges.append((x,y))
        for i in range(5):
            add(i,(i+1)%5)
        for x in range(5,n):
            a = rng.randrange(5)
            if rng.random() < 0.65:
                add(x,a)
            else:
                add(x,(a-1)%5); add(x,(a+1)%5)
        pairs=list(combinations(range(5,n),2))
        rng.shuffle(pairs)
        for x,y in pairs:
            if rng.random()<0.7: add(x,y)
        exc,a = classify(n,edges,range(5))
        for remove in ((), rng.choice(edges)):
            keep = set(range(n))-set(remove)
            report = solve(n,edges,range(5),remove)
            best = 1000000
            cells = [x for x in keep if exc[x]]
            for signs in product((-1,1), repeat=len(cells)):
                c=a.copy()
                for x,s in zip(cells,signs): c[x]=(c[x]+s)%5
                d=sum(2 if c[x]==c[y] else int((c[x]-c[y])%5 in (2,3)) for x,y in edges if x in keep and y in keep)
                best=min(best,d); comparisons+=1
            if report["deficit"] != best:
                raise ArithmeticError("exhaustive sign minimum disagrees")
    return {"graphs":128, "instances":256, "sign_assignments_tested":comparisons}


if __name__ == '__main__':
    if sys.argv[1:] == ['--self-test']:
        out = exhaustive_test()
    else:
        inp=json.load(sys.stdin)
        out=solve(inp['n'],inp['edges'],inp['cycle'],inp.get('remove',()))
    print(json.dumps(out,indent=2))
