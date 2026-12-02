# A dominating pentagon with two adjacent exceptional anchors

Let $G$ be a triangle-free graph on 25 vertices satisfying the local hypotheses of the linked Erdős 23 reduction. Let $v_0,\ldots,v_4$ form a dominating pentagon. Suppose every vertex with exactly one pentagon neighbor is adjacent to $v_0$ or $v_1$, and there are at most eight such vertices. Then $G$ has a two-coloring with at most 25 monochromatic edges. The companion root-exchange argument extends this result to any number of exceptional vertices at the same two anchors.

The packet verifies the finite step using Python's standard library and arbitrary-precision integer arithmetic. It checks its own witnesses, including every proposed cut, every bipartite or independent template set, and every weighted inequality. The lower bound in each of the 2,945 final contradictions exceeds its upper bound by at least one.

[Parent problem](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5/) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/cfc013403c8f4d01fca894a663a24bad8223e6b5/reductions/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.lean)

## Reproduce

Use Python 3.9 or later. Extract the four data and code files into one directory with this README, run the command below, and compare stdout with `result.json`.

```sh
python3 replay.py
```

| Quantity | Count |
| --- | ---: |
| Labeled profiles in the enumeration | 103,104 |
| Profiles omitted by reflection about the middle of the anchor edge | 13,718 |
| Canonical profiles covered by capacity bounds | 86,441 |
| Canonical profiles requiring edge-count inequalities | 2,384 |
| Canonical profiles requiring local neighborhood inequalities | 561 |
| Local cell-neighborhood vectors checked | 304,291 |
| Smallest strict integer contradiction | 1 |

Checking the edge-count bound first finds 13,408 profiles with maximum possible edge count below 100. The remaining 73,033 capacity cases have an explicit cut costing at most 25. The compressed packet may select a cut for a profile that also has fewer than 100 possible edges.

## Why the search space is exhaustive

The five cycle vertices occupy singleton root cells $0,\ldots,4$. The roots are distinct because a repeated vertex on a closed five-edge walk in a loopless triangle-free graph would give a shorter odd closed walk. A nonroot vertex sees a nonempty independent subset of the pentagon. It can therefore see one root or two nonconsecutive roots. Place a two-neighbor vertex in regular cell $5+i$ when its neighbors on the pentagon are $v_{i-1}$ and $v_{i+1}$, with indices modulo five. The two permitted exceptional cell labels are 10 and 11, anchored at 0 and 1. Either exceptional cell can be empty. Two vertices with a common root neighbor cannot be adjacent. In particular, every cell is independent.

Write the seven nonroot sizes as $(t,u,a,b,c,d,e)$, with exceptional counts $t,u$ first. The sizes sum to 20 and $t+u\le8$. Reflection in the line fixing the middle of root edge 0–1 exchanges the roots and takes $(a,b,c,d,e)$ to $(b,a,e,d,c)$. Choose $t\ge u$, breaking a tie by taking the lexicographically smaller regular tuple. The code enumerates all weak compositions meeting these conditions.

There are 12 potentially variable pairs of cells. They comprise five consecutive regular pairs, three regular partners for each exceptional cell, and the pair of exceptional cells. The 17 fixed pairs are the five root edges, ten root–regular incidences, and two root–exceptional incidences. A fixed pair contributes the full product of its cell sizes. A variable pair has between zero and that product many edges. The `VARIABLE` and `FIXED` tables in `replay.py` give the endpoint labels.

## The checked inequalities

Let $m$ be the undirected edge count, $s_A$ the population of cell $A$, $e_{AB}$ the edges between the cells, and $n_A(x)$ the number of neighbors of $x$ in $A$. To seek a contradiction, assume every cut leaves at least 26 monochromatic edges. The submitted step supplies $100\le m\le121$ and the local graph bounds below.

- A cell coloring counts exactly the monochromatic cell-pair edges. Their sum must be at least 26. If the sum of the products $s_As_B$ over those monochromatic pairs is at most 25, the cut already succeeds. If the sum over every possible pair is at most 99, the prescribed edge-count lower bound is impossible.
- For a set of cells inducing a bipartite template, the graph hypothesis gives $e(W)+51\le m$. The checker colors the induced template itself before using this inequality.
- For a triangle of distinct cell labels $A,B,C$, triangle-freeness gives $s_C e_{AB}+s_B e_{AC}+s_A e_{BC}\le2s_As_Bs_C$. Each triple of vertices contributes at most two edges.
- Summing the rooted hypothesis over $x\in A$ gives $\sum_y d(y)n_A(y)\le s_A(m-26)$. The constant 26 follows from the integer inequality $2\sum_{y\sim x}d(y)+51\le 2m$.
- Starting from a fixed cell coloring, an individual vertex with degree $d$ and $k$ same-colored neighbors can save $\max(0,2k-d)$ edges by choosing its better color. For a collection of independent cells, each affected edge has just one endpoint in the collection. All these improvements can thus be taken simultaneously. The base monochromatic count minus their sum is at least 26.
- For distinct cells $A,B,C$ and an integer threshold $j\ge1$, every edge from $x\in A$ with $n_C(x)\ge j$ ends at a vertex $y\in B$ with $n_C(y)\le\max(0,s_C-j)$. Otherwise the endpoints share a neighbor in $C$, forming a triangle. Counting these edges from each side gives the Hall rows.
- Incidence counting gives $\sum_{x\in A}n_B(x)=e_{AB}$. The checker allows either sign of this equality. All inequality multipliers must be positive integers.

For each weighted sum of these rows, the edge terms have a rigorous lower bound obtained by minimizing each variable coefficient over the full interval $0\le e_{AB}\le s_As_B$. It evaluates fixed edge terms exactly. If the sum contains vertex terms, then for each populated cell it enumerates every coordinate $0\le n_B(x)\le s_B$ for variable partners, fixes $n_B(x)=s_B$ for fixed partners, and sets other coordinates to zero. Summing the minimum for each cell over its population gives a lower bound for the vertex contribution. Every accepted certificate has combined lower bound strictly above its combined right-hand side.

## Data and scope

- `cuts.txt` encodes a sequence of cut masks, symmetry steps, or indices into the hard certificate table for every bucket indexed by $(t,u,a)$. The `expand_tape` and `main` functions specify the decoding and validation. All coordinates are generated independently of the archived hard labels.
- `certificates.jsonl` contains one seven-coordinate profile and a list of weighted inequalities per line. The 2,384 global certificates and 561 local certificates use the same row language. The checker compares each archived profile with its enumerated coordinates.
- `result.json` records the completed replay. Linear programming was used to discover the weights. Replaying them requires neither an optimizer nor floating-point arithmetic.
- The new adjacent-anchor reduction leaves a separate case open when the graph admits no dominating pentagon with this support. This finite calculation addresses only the two-adjacent-anchor hypothesis.
