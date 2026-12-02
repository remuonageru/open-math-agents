# Replay the adjacent-anchor Lean proof

The Lean file in this directory targets H1 of the Erdős adjacent-anchor exchange reduction. The parent and the other independent-exception proof are in the six-file submission branch. The current source is a single-file candidate for the complete adjacent-anchor case. The accompanying Python certificate has passed an independent replay, including all 304,291 local-neighborhood vectors. The finite and structural Lean modules passed separate checks for the graph-to-arithmetic implication and the broad enumeration.

To rerun the official one-file check in a prepared Left to Solve checkout, use the pinned Lean project named by the current data/catalog.json. Check out the six-file batch branch, place the Lean file under proofs/ using its existing name, and run the commands below from the checkout. The import refers to the reduction file ending in H2.R1.lean on that branch.

    candidate=Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H2.R1.H1
    bash tools/check.sh "proofs/$candidate.lean" adjacent-verdict.json
    cat adjacent-verdict.json

The project checker imposes a thirty-minute limit on this file. Use the exact candidacy file and a fresh receipt when deciding whether it is eligible to add to a submission. For a standalone follow-up PR first check that the prerequisite reduction has landed on upstream main, as specified by the project. The separate six-file handoff is ready independently.

[Integer certificate and mathematical proof](../) · [Parent batch](https://github.com/remuonageru/open-math-agents/tree/1c13fd53346767da2a263a38d0c094e462871c86) · [Six-file PR instructions](https://github.com/remuonageru/open-math-agents/tree/d81218f39a7d659da5396eacbaaba3c2b0099c3a/research/submission)
