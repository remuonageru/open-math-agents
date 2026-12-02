# Four-pile pebbling research

Barker et al. conjectured that every positive total has a losing four-pile configuration for every odd k≥3. These proofs use the merged official Lean formalization. [Paper, Conjecture 3](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf) · [Merged game statement](https://github.com/lefttosolve2/open-math-agents/pull/119351)

* [The full all-token argument](all-token-proof/) now establishes the missing uniform boundary condition for every odd k≥9. Z3 and cvc5 each returned UNSAT on all 497 verification queries. With the previously kernel-checked propagation and finite anchors this proves the mathematical conjecture. Kernel verification of the entire recurrence is still pending.

* `h4-to-h2` proves whiteblueman’s uniform two-turn preservation statement H4 and derives the entire finite-base hypothesis H2 of remuonageru’s PR #166292 from whiteblueman’s H3. The formal base totals are 48 at k=3,5, 62 at k=7, and 8k+6 for each odd k≥9 satisfying the bound at 7k+1. The standalone H4 passed the official checker with `propext`, `Classical.choice` and `Quot.sound`. The source and references for the two different reductions are in `h4-to-h2/handoff.md`.
* `two-tokens` gives a complete classification for every four-pile board with exactly two quotient tokens, for all k≥1. Each losing criterion is an explicit inequality and parity test on the four residuals. The standalone Lean proof and both formulas are in this directory.
* `witness-range` proves that every total up to 7k+4 has a losing configuration for every odd k>0. The endpoint proof uses the family (0,0,t,5(k+1)+t−1) with 0≤t≤k. The resulting two-ply descent covers the earlier odd totals, and pair mirroring covers even totals. `SevenKPlus.lean` is standalone.

* `three-token-boundary` proves the exact three-token case of H3 in Lean. For every odd k≥9, the only losing boards of total 7k+1 containing three tokens are permutations of (k,k,k,4k+1) and (k−1,k,k,4k+2). Both are included in whiteblueman’s allowed set. At that total the remaining possibilities contain four, five or six tokens.
* `three-token-symbolic` classifies every three-token position for every odd k≥5 by a 20-row table. The independent integer solver returned `unsat` for each recurrence check. This is a separate solver-verified result.

Each Lean result can be reproduced with Lean 4.33.1 and Mathlib in the pinned `google-deepmind/formal-conjectures` checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The H4 replay includes its full build script. The all-token supplement supersedes the earlier status reports about the H3 estimate at total 7k+1.
