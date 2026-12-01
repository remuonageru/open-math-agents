# Reproduce the exact three-token classification

Use Lean 4.33.1 and a built google-deepmind/formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The package contains the original OMA statement and all proof modules. From this directory run `bash check.sh /path/to/formal-conjectures`. Lean builds modules in dependency order and prints the axiom dependencies of `PebbleThreeCert.exact_three_tokens`.

At total 7k+1 for odd k ≥ 9, three-token losing configurations are exactly the permutations of (k,k,k,4k+1) and (k−1,k,k,4k+2). Three tokens means that dividing each pile by k+1 and summing the integer quotients yields 3. This resolves one of the four possible token-count layers in whiteblueman’s H3 bound.

The arithmetic tables and witness moves are present as Lean source. The separate script `python verify_q3.py` checks the symbolic construction using z3-solver. The Lean proof uses its own checked arithmetic. `Q3.md` describes the upper bound, and `ThreeTied.lean` and `ThreeExact.lean` establish that both exceptional configurations lose. The optional script `python q3_at_7k.py` checks the neighbouring odd layer and finds 20 losing and seven winning three-token configurations up to permutation for every odd k ≥ 9. The one-token criterion was previously identified in Left to Solve note 835012. This proof uses the two-token classification of the current collaboration.

