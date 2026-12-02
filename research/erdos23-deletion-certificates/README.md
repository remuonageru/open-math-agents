# Directed constraints and repair certificates on a dominating pentagon

A triangle-free graph with a dominating pentagon has two types of nonroot vertices. A regular vertex of phase $i$ sees pentagon roots $i-1$ and $i+1$. An exceptional vertex anchored at $i$ sees root $i$ alone. Keep each regular vertex at phase $i$ and choose phase $i+1$ or $i-1$ at each exceptional vertex.

## The structural result

A neighbor of an exceptional vertex $x$ at anchor $i$ can force its sign. A regular neighbor at $i+2$ forces the positive sign, and a regular neighbor at $i-2$ forces the negative sign. An exceptional neighbor at $i-2$ forces the positive sign, and one at $i+2$ forces the negative sign. An edge between two exceptional vertices at consecutive anchors $i+1,i$ propagates a positive sign from the first vertex to the second. These are all the constraints.

On any retained subset of vertices, the regular assignment extends to a graph homomorphism into the pentagon exactly when no forced-positive vertex has a directed path to a forced-negative vertex. The path may have length zero. Sending every vertex reachable from a positive force to its positive phase gives an extension when there is no conflict. Deleting any adjacent pair in a counterexample consequently leaves a conflict path.

There is also an exact weighted version. Give each violated sign force or implication one unit, counted separately for every neighbor producing the force. Equivalently, an edge between phases at distance two costs one unit, and an equal-phase edge costs two. If $D$ is this deficit and $m$ is the number of edges, the total number of monochromatic edges across the five cyclic two-colorings is $m+2D$. If all five cuts lose at least 26 edges, $m+2D\ge130$.

Create a directed network with a source connected to each forced-positive vertex, each forced-negative vertex connected to a sink, and one arc for each positive implication. Capacities add when different neighbors generate the same force. The source side of any cut gives a positive assignment and its capacity equals $D$. Thus the minimum deficit equals the network's minimum cut capacity.

The Lean theorem also permits an arbitrary phase assignment $g$ after deleting adjacent vertices $p,q$. Let $D_{pq}(g)$ be the sum of the distance-two and equal-phase error units on remaining edges. A counterexample satisfies

$$m+d(q)+2D_{pq}(g)\ge132.$$

Reversing the ordered edge replaces $d(q)$ by $d(p)$. The proof develops the five opposed-pair cuts of @YOHSUKE-TAKAHASHI in upstream PR 20722. The two endpoints receive opposite colors and neighbors of the first use the original shadow words. In the residual graph a distance-two edge costs at most three monochromatic incidences across the five cuts, and an equal-phase edge costs at most five. [Original opposed-pair lemma](https://github.com/lefttosolve2/open-math-agents/pull/20722)

The included reduction separates the two nonconsecutive anchor case from the case where every dominating pentagon has at least three occupied exceptional anchors. The official checker accepted it. The evidence in this packet proves individual arithmetic subcases in the latter family.

## Three-anchor arithmetic certificates

The two configurations use root indices $(0,2,1)$ for `path` and $(0,1,3)$ for `split`. Profiles list the three exceptional populations followed by the five nonroot regular populations. In both templates, root vertices are numbered 0–4, regular cells 5–9, and exceptional cells 10–12. There are 17 potentially variable cell-pair edge counts. The fixed root incidences contribute exactly the products of the cell populations.

The seven- and eight-exception profile files contain individual proofs. Before packaging, each profile index and its exact size coordinates were cross-checked against the corresponding three-anchor enumeration. The lists need not include consecutive profile indices or cover an entire population band. Each profile row has the form `[index, populations, proof_tree]`. The tree is a leaf carrying a nonnegative integer combination of valid inequalities, or a split `["split", edge, k, left, right]`. The left branch assumes that the integer edge count is at most $k$. The right branch assumes it is at least $k+1$. The verifier checks that a leaf uses a branch bound only if it occurs on that branch and that its summed row has a strictly positive contradiction.

The common rows assume a counterexample to the 25-edge bound. A cell cut incurs at least 26 monochromatic edges. For three mutually permitted cell labels, counting triples of vertices gives the triangle row because each triple spans at most two edges. The rooted hypothesis sums neighboring degrees to at most $m-26$ for every vertex. A vertex of degree at least 13 has an independent neighborhood of size at least 13, a case settled by the large-independent-set lemma. The exterior bound for each adjacent pair forces the sum of degrees of its exterior to reach 52. Since each vertex has degree at most 12, the exterior contains at least five vertices. The two endpoint neighborhoods are disjoint, so the endpoint degrees sum to at most 20. These facts justify the upper degree rows for cells adjacent to a root of known degree. The graph-cell approach was suggested by @Stefan2git, and the large-independent-set proof is due to @synthrosai. [Independent-exception proof and supporting lemmas](https://github.com/remuonageru/open-math-agents/blob/1c13fd53346767da2a263a38d0c094e462871c86/proofs/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H1.lean)

The new `maprepair` row averages the deletion inequality over edges between a singleton root $r$ and a fixed-neighbor cell $B$ of population $s$. Encode the thirteen phase labels by $\sum_i 5^i g_i$. Let $I_B(f)$ indicate that edge type $f$ meets $B$, and similarly define $I_r(f)$. The number of retained copies of an error edge $f$, added over deletion partners in $B$, gives the coefficient $(s-I_B(f))(1-I_r(f))$. The degree term is either the sum of degrees in $B$ or $s$ times the singleton's degree. The optional `edgeRepair` row also permits a variable edge between singleton cells by using the universal $m\ge100$ lower bound when this edge is absent. The common edge, cut, triangle, neighborhood, and degree inequalities are evaluated inside `tree_replay.py`.

## Reproduce with Python 3.9 or later

```sh
python3 tree_replay.py path path-proofs.jsonl
python3 tree_replay.py split split-proofs.jsonl
python3 mincut.py --self-test
```

The two replay outputs can be compared directly with `path-result.json` and `split-result.json`. They count distinct arithmetic profiles and the leaf contradictions in those trees. The network self-test compares its result with explicit sign enumeration on 128 seeded graphs with and without one deleted edge endpoint pair. For an individual graph, pipe JSON with keys `n`, `edges`, and `cycle` into `python3 mincut.py`. Optional key `remove` lists vertices excluded from the graph.

The proof scripts require only the Python standard library. Floating-point optimization was used to discover the integer multipliers and is unnecessary for these verifications. The full three-anchor graph case remains open.
