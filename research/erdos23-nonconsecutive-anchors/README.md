# A dominating pentagon with two nonconsecutive exceptional anchors

Let G be a triangle-free graph on 25 vertices. Assume the edge-count, rooted, and bipartite-subset inequalities of the linked Erdős 23 reduction. Suppose G has a dominating pentagon and every vertex having exactly one neighbor on that pentagon sees root 0 or root 2. Then some bipartition of G leaves at most 25 monochromatic edges. The argument covers every possible number of exceptional vertices, including graphs where the exceptions have edges between them.

An independent Python verifier enumerates 129,844 profiles. Reflection exchanges the two anchors and accounts for 14,586 profiles. Of the remaining 115,258 profiles, capacity or an explicit cut handles 108,474, integral inequalities on edge counts handle 4,814, and integral inequalities on edge counts and vertex neighborhoods handle 1,970. The last group covers 1,158,346 neighborhood vectors. The smallest contradiction margin is one.

Run this command in the directory with Python 3.9 or later. It needs only the standard library.

    python3 replay.py

## How the counts represent the graph

Separate each pentagon root into its own cell. A nonroot with two root neighbors belongs to regular cell 5+i when those neighbors are i−1 and i+1 modulo five. A nonroot with one root neighbor belongs to cell 10 or 11, with anchors 0 and 2 respectively. This exhausts the vertices because the pentagon dominates and triangle-freeness forbids consecutive neighbors. Edges incident to a root are determined by the cells. Between nonroot cells a common adjacent root forbids any edge. Every other allowed pair has between zero and the product of its two cell sizes many edges. The verifier only uses upper bounds on these variable edges, never the assumption that all such edges are present.

A profile gives the two exceptional counts and five regular counts, totaling 20. Choose the orientation putting the larger exceptional count at root 0. For ties choose the lexicographically first of the two regular count vectors. Reflection reverses i to 2−i and sends the regular vector (a,b,c,d,e) to (c,b,a,e,d). The replay checks the symmetry decision, every explicit cut and the exact profile attached to every weighted certificate. The floating-point solver used to discover multipliers plays no role in checking them.

## Inequalities used by the certificates

The base rules use the graph edge count, monochromatic costs for cell colorings, bipartite subsets, triangle-free triplets, neighbor-degree sums, the exact incidence equalities, Hall-type neighbor restrictions and independently flippable vertex classes. The verifier forms integer linear combinations and tests all permitted local degree vectors. A detailed derivation of those rules is in the adjacent-anchor proof. [Common graph inequalities](../erdos23-adjacent-anchors/)

Three additional bounds make the enumeration over all exceptional counts practical. Write m for the number of undirected edges and d(x) for the degree. Assume for contradiction that every cut leaves at least 26 monochromatic edges.

* For any pentagon root p, the rooted hypothesis gives Σ_{x∈N(p)} d(x) ≤ m−26 by integrality. Every member of N(p) is identified by its cell. The verifier calls this row rroot.
* For an edge pq let R be the vertices adjacent to neither endpoint. The complement of R is the union of the two disjoint independent neighborhoods N(p), N(q). Fix their proper coloring and extend it by independent fair colors on R. The expected monochromatic edge count is half the number of edges incident with R, hence at most half the total degree of R. Every coloring costs at least 26, so this degree sum is at least 52. For pentagon edges R is known exactly from the cell labels. This gives the ext rows.
* If a vertex had degree at least 13, its neighbors would be an independent set of at least 13 vertices. The existing kernel-verified large-independent-set lemma supplies a 25-edge cut for any such triangle-free graph on 25 vertices. Thus every degree is at most 12. For every edge pq, the previous paragraph then gives |R|≥5. Triangle-freeness makes the two endpoint neighborhoods disjoint, giving d(p)+d(q)≤20. A cell adjacent to root p consequently has vertex degrees at most min(12,20−d(p)). The verifier uses this bound both to restrict actual possible vertex neighborhoods and to bound the sum of the degrees of a cell using its size. The latter are the top rows. [Checked large-independent-set lemma and attribution](https://github.com/remuonageru/open-math-agents/blob/1c13fd53346767da2a263a38d0c094e462871c86/proofs/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H1.lean)

Together with the adjacent-anchor proof and its root-exchange reduction, this establishes the cut whenever all single-neighbor exceptions lie on at most two of the pentagon's roots. This is a computer-assisted argument with an independent integer replay. The original 25-vertex problem also includes graphs outside this class. [Project target](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5/)
