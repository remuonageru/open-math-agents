# The exact two-token outcome

Fix k≥1 and write each pile size as q(k+1)+r, with 0≤r≤k. The sum of the four quotients q is the number of tokens. The following criteria describe every losing position with exactly two tokens. All vertex permutations give the same outcome.

* If both tokens occupy one pile, let x be that pile’s residual and order the other three residuals a≤b≤d. The board loses if d≤x. It also loses if d≥x+2, d>b and b−a≤x and, in addition, either a+b≤x or x+a+b is even. All remaining boards win.
* If the two tokens occupy different piles, order their residuals x≤y and order the passive residuals a≤b. The board loses if a=b>y, if x=y≥b, or if b≥y+2 and a≥y−x and, in addition, either a+x+y is even or a≥x+y+2. All remaining boards win.

`ExactTwo.col_loses_iff` and `ExactTwo.split_loses_iff` prove these statements against the merged game definition. A move to a positive residual transfers a token and decreases the recipient’s residual by one. A move to a zero residual removes a token and resets that residual to k. The one-token base is the strict-minimum criterion recorded in Left to Solve note #835012. Strong induction on total reduces the two assertions to their explicit successor recurrences. The 97 integer arithmetic cases in `TwoTokenExact.lean` are proved in Lean. The generator used Z3 to select comparisons. The standalone proof checks without Z3.

Compile with Lean 4.33.1 in the pinned formal-conjectures project after building `OMAStatements.S_oeis_a347637`. Run `lake env lean /path/to/TwoTokenExact.lean`. The publication-ready file imports only that statement and Mathlib. Optional generator scripts reproduce the arithmetic cases and structured move lemmas, and `two_exact.py` independently checks the outcome recursion for a supplied finite list of k values.
