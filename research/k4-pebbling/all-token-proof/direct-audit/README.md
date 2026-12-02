# Independent semantic review of the K₄ pebbling proof

The target is Conjecture 3 of Barker et al. For each odd k ≥ 3 and every prescribed positive total, some four-pile board loses for the first player. The merged statement and game definitions are due to OriRune. The proof combines the paired-board strategy of remuonageru's PR #166292, whiteblueman's sparse endpoint and propagation scheme (note #881663 and PR #167611), and the new quotient/residue classifications. The H3 hypothesis belongs to whiteblueman's R1. Remuonageru's separate R1 uses the name H2 for the high even base.

## Game semantics and exact domains

Write each pile uniquely as (k+1)qᵢ+rᵢ, 0 ≤ rᵢ ≤ k. The quotient rank is Q=Σqᵢ. A move from i to a distinct j requires qᵢ>0. It reduces qᵢ by one, retaining rᵢ. If rⱼ>0 it increases qⱼ by one and subtracts one from rⱼ. If rⱼ=0 it leaves qⱼ unchanged and sets rⱼ to k. These two branches are exhaustive. The total drops by one and the rank drops by zero or one. Recurrence on total therefore terminates and computes the normal-play outcome, including the no-move case. 

The base Q=2 is a previously kernel-proved classification. If both tokens are on one pile, sort the three other residuals. If they are split, sort the two occupied residuals and the two unoccupied residuals separately. The two_sorted procedure filters a list already sorted by residual, preserving each needed ordering. Its integer inequalities use ordinary differences in expressions such as b−a, with a≤b. Its parity conditions coincide with parity on natural numbers.

The Q=3 and Q=4 rows sort by (rᵢ,qᵢ). The edge condition rᵢ≤rᵢ₊₁ for qᵢ≤qᵢ₊₁, or rᵢ<rᵢ₊₁ otherwise, expresses exactly this ordering. Tied pairs have identical coordinates. There are 20 ordered four-part weak compositions of three and 35 of four. The Q=5 and Q=6 predicates permit all permutations by construction, so the six and nine quotient partitions respectively suffice. Within each equal quotient group, residual order selects a representative. Paired boards permit all three ways to pair four indices. Because every residual is strictly less than k+1, equal piles are precisely equal quotient–residual pairs.

At Q=3 the verifier tests every legal move, in both residual branches. The move obligation rejects the equivalence of the prediction with existence of a predicted losing child. Its unsatisfiability proves that the prediction is true exactly when all children are predicted wins. This holds for both parities and every total in the rank. The children have Q=2 or Q=3.

At Q=4,5,6 the induction domain is even total at most 7k+1. Every positive source rank has at least one legal move. A child of rank three is a win iff its Q=3 loss prediction is false. Every other child has rank at least four, and is a win iff at least one reply reaches a losing board. The grandchildren have rank at least three and even total two smaller. Checking each reply implication when the source prediction is true and checking the negation of the converse under the escape obligation establish both directions. This explains why the algorithm needs no odd-total upper-rank classifier. At total 7k+1 the rank must be 3–6: rank at most two implies total at most 6k+2, and rank at least seven implies total at least 7k+7. The endpoint total is even for odd k.

## Endpoint and passage to all totals

The boundary test takes every predicted loss at total 7k+1 and requires membership in a paired family, the triple family (t,t,t,t+4k+2) with t≤k, or one of the six designated endpoint families, up to permutation. In the fifth family c=k+t, so k≤c≤k+2 exactly encodes 0≤t≤2 and d=5k+2−c gives d=4k+2−t. In the sixth family 2c≤3k−1 makes 5k+1−c nonnegative. Other families in the full allowed predicate live at totals 7k+3, 7k+5 or 8k+4. This proves precisely the implication required by H3.

Starting from H3, whiteblueman's H4 keeps all losing boards inside the allowed family at subsequent even totals: from an outside board use the H4 move. Any winning reply to this first move would reach a loss two pebbles lower, inside the family by induction, contrary to H4. Thus the outside board has a losing child and must win. At even total 8k+6 only paired allowed boards remain. This supplies the base at k≥9. Kernel-checked finite bases at k=3,5,7 use totals 48,48,62. The resulting statement is definitionally the H2 of PR #166292. The supplied H1 of that PR propagates the paired-only characterization upward on even layers. Mirroring produces a paired losing board at every even total. The one-pile boards at arbitrarily high odd totals lose, and the two-step descent lemma transfers the existence of a losing board down to every smaller odd total. These steps cover the target's positive totals and also prove existence at zero.

The unbounded arithmetic check consists of 40, 310, 57 and 90 unsatisfiable negated assertions at Q=3,4,5,6, respectively. Z3 and cvc5 independently solve these same 497 formulas. Their agreement tests solver behavior. The direct enumeration below checks the independently coded rule-to-game interpretation. The project submission requires a self-contained Lean proof of its exact target; the SMT argument and the verified Lean pieces have distinct verification scopes.

## Direct brute-force replay

Run these commands from this directory. The C++ program only needs the checked-in trees.hpp and a C++17 compiler. The first command regenerates that header from ../rules.json. Sorted raw piles index the game states. The program enumerates every feasible quadruple, subtracts k+1 and adds k directly, and consults only the preceding total. Its solver never calls the model's quotient transitions or symbolic recurrence.

```sh
python compile_trees.py
c++ -std=c++17 -O3 finite.cpp -o /tmp/pebble-game-audit
/tmp/pebble-game-audit 35
```

All 14 odd values 9≤k≤35 completed. The dynamic program computed 29,642,838 sorted boards through total 7k+3 and checked the predictions for 18,207,090 of them. This includes all rank-two and rank-three boards at each tested k and all even-total rank-four through rank-six boards up to 7k+1. At the endpoint, all 952 actual losses lay in the announced family. A discrepancy would terminate at the first counterexample.

| Rank | Boards compared | Actual losses |
|---:|---:|---:|
| 2 | 3,117,919 | 1,111,887 |
| 3 | 6,115,116 | 2,338,229 |
| 4 | 4,969,050 | 396,206 |
| 5 | 3,647,938 | 2,282 |
| 6 | 357,067 | 1,666 |

The 32-bit replay key uses eight bits per pile. This run's largest possible pile is 248. Keep the limit at 35 or below unless the key is widened.
