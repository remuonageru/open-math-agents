# Three exceptional anchors on a dominating pentagon

Take a triangle-free graph on 25 vertices satisfying the edge-count and rooted inequalities of the Erdős 23 step. Suppose a pentagon dominates the graph. Each vertex having just one neighbor on the pentagon determines the anchor at that neighbor. This packet proves the 25-edge bipartising cut when exactly three roots are anchors, up to the number of exceptional vertices recorded in each directory's exceptions.txt.

There are two possible placements of three roots up to rotation and reflection. In path the ordered anchors are (0,2,1), three consecutive pentagon roots. In split they are (0,1,3), an adjacent pair and an isolated root. In each order the only reflection preserving the anchor set exchanges its first two entries. The verifier orders their exceptional counts, then uses the five regular-cell counts to break a tie.

Run both commands with Python 3.9 or later. The standard library suffices. Each run reconstructs every population vector in its stated range and verifies its own coverage count and arithmetic. Its output should match the corresponding result.json.

    python3 replay.py path
    python3 replay.py split

The underlying argument uses one cell for each of the five roots, five regular cells indexed by the two nonconsecutive root neighbors, and three further cells indexed by each exceptional vertex's only root neighbor. Triangle-freeness rules out every edge between cells with a common root neighbor. A finite profile fixes the potential capacity of every other edge type, as the product of the two cell sizes. A prescribed cell coloring, when its combined monochromatic capacity is at most 25, gives the required cut directly.

Other profiles use a certificate. A bipartite set of cells extends by random independent colors outside, making at most half the remaining edges monochromatic in expectation. An independent set of size 13 gives a cut by the kernel-checked large-independent-set lemma. In a counterexample every edge has endpoint degrees summing to at most 20. For the remaining profiles the certificates give nonnegative integer combinations of graph inequalities and signed combinations of exact incidence identities. The code checks every coefficient, every allowed local vertex-neighborhood vector, and the resulting strict contradiction. The prior two-anchor packet supplies the detailed derivations and credits for the common inequalities. [Two-anchor proof and lemmas](../erdos23-nonconsecutive-anchors/) · [Target](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5/)

Hard-profile IDs are addresses into the complete enumeration over up to 20 exceptional vertices. The verified subset can have gaps in these IDs. The verifier checks that every required profile is present exactly once, that its coordinates match the witness, and that no unused witness remains. All numbers describe mathematical integer certificates. The standalone project Lean theorem for arbitrary numbers and placements of exceptional vertices remains open.
