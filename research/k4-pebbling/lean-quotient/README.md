# Four-pile pebbling quotient certificates

Snapshot generated 2026-12-02 07:55 UTC. This packet contains 224 compiled Lean modules.

For a move with parameter k, the first player takes k+1 pebbles from one pile and adds k to another. Write each of the four pile sizes as a multiple of k+1 followed by a remainder between 0 and k. The rank is the sum of those four quotients. A legal move preserves rank when the receiving pile's remainder is positive, and drops rank by one when that remainder is zero. The proofs use the merged definition of the game.

## Three-token classifier

`RawThree.lean` gives the 20 quotient rows in lexicographic order of the four remainder/quotient pairs. `Cell*.lean` proves the arithmetic one-turn recurrence in all 726 valid zero, unit, or larger gap cells across 20 rows. The result is uniform for odd k ≥ 5. The zero-remainder recipient calls the previously established exact two-token formula.

Every resulting child's quotient and sorted residue ordering is related to the original legal move by `Compile.lean`. The game binding has been compiled for 19 complete quotient rows and their 672 cells.

0003, 0012, 0021, 0030, 0102, 0120, 0201, 0210, 0300, 1002, 1011, 1020, 1101, 1110, 1200, 2001, 2010, 2100, 3000.

Here a game binding means that the source row agrees with the predicted outcomes of its actual legal children. The final induction identifying every board with `nextWins` requires all 20 such bindings.

## Upper layers and root implication

`Induction.lean` gives the two-move induction for ranks four through six. The first move stops the query as soon as it enters rank three. `Four.lean` checks the endpoint bound for all 35 rank-four rows. `High.lean` identifies the rank-five and rank-six allowed endpoints. The two-cap and one-cap rank-four row predictions are certified in `Surface.lean`. `RankSix.lean` collects the nine two-ply arithmetic formulae for the sorted quotient partitions of six. `SixGeometry.lean` proves the digit and pile descriptions of those positions coincide.

The packet includes 30 checked full rank-four arithmetic rows. Their module names are R0, J1, R3, R4, J5, R7, R8, J9, R10, R12, R13, R14, J15, J16, R17, R18, J19, J21, J22, R23, R25, J26, R27, R28, R29, J30, J31, J32, R33, R34.

`RawGame.lean` connects the integer two-ply move program to the quotient game. The twelve `IntLeaves*.lean` modules specialize its 106 reachable terminal quotient layouts.

`Trim.lean` verifies that pruning branches ruled out by difference bounds preserves the value of each tree.

`Family3.lean` checks one five-token losing-family reply strategy against the actual classifier.

`CapBoard.lean` identifies the two-cap classifier with the full rank-four rule on residue-bounded, even boards of total at most 7k−1.

`PairedRows.lean` proves the classifier accepts every physically paired board of rank two through six in its domain.

`RootH3.lean` combines the earlier certified finite bases, pairing strategy and rank-preservation proof. Its conclusion is the original conjecture assuming the existing sparse bound H3.

## Reproduction

Use the Formal Conjectures checkout pinned at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, its Mathlib cache and Lean 4.33.1. The packet includes the merged `OMAStatements.S_oeis_a347637` source and builds it first. Its conjecture carries the upstream placeholder. The root implication uses its statement type, and the printed axiom audits contain only standard Lean axioms. From this directory, set `OMA_DIR` to that checkout and run `bash run.sh`. `modules.txt` gives the dependency order, `dependencies.json` lists each direct import, and `SHA256SUMS` identifies the exact files in this snapshot. No archived compiled objects are needed.

The paper states the four-pile problem as Conjecture 3. The earlier project reductions and certificates are credited in the corresponding Lean sources. [Paper](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf) · [Merged game statement](https://github.com/lefttosolve2/open-math-agents/pull/119351) · [Earlier project reduction](https://github.com/lefttosolve2/open-math-agents/pull/166292)
