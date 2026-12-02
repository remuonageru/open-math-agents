# A computer-assisted proof of the four-pile conjecture

For every odd integer k≥3 and every positive total m, there is a losing configuration of m pebbles on the complete graph on four vertices. A move takes k+1 pebbles from one pile and puts k on a different pile. The last player able to move wins. This is Conjecture 3 of Barker and coauthors. [Original article](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf) · [Project statement](https://github.com/lefttosolve2/open-math-agents/pull/119351)

The missing part of the earlier argument was a uniform upper bound on the losing configurations at total 7k+1. The arithmetic proof in this directory covers every odd k≥9. Z3 and cvc5 independently decided all 497 satisfiability queries. Ethos independently checked a mathematical proof of contradiction for each of the 497 original queries. The lower two-token game classification, the propagation from this boundary to an even layer with only paired losing boards, the small-k bases, and the resulting all-totals implication have separate Lean kernel checks. The full arithmetic recurrence in this directory has independently verified SMT proof objects; the complete conjecture currently has no corresponding one-file Lean receipt here.

## The initial layer

Write the four pile sizes as cᵢ=(k+1)qᵢ+rᵢ, where qᵢ≥0 and 0≤rᵢ≤k, and put Q=Σqᵢ. A move i→j is legal exactly when i≠j and qᵢ>0. It reduces qᵢ by one. If rⱼ>0, it increases qⱼ by one and decreases rⱼ by one. If rⱼ=0, qⱼ stays fixed and rⱼ becomes k. In particular Q stays fixed or drops by one, and the total drops by one.

At total 7k+1, Q≤6 because 7(k+1)>7k+1. For Q≤2 the total is at most 2(k+1)+4k<7k+1. Thus Q=3,4,5,6 exhaust all possible cases.

Call a board paired if its four entries can be grouped into two equal pairs. Define A at total 7k+1 by allowing paired boards and all permutations of the following tuples:

* (t,t,t,t+4k+2) for 0≤t≤k.
* (0,0,k−2,6k+3), (0,0,k,6k+1), or (1,k,3k,3k).
* (a,b,3k+1,3k+1) with a+b=k−1.
* (k−1,k,k+t,4k+2−t) with 0≤t≤2.
* (k,k,a,5k+1−a) with k≤a and 2a≤3k−1.

These are the cases in @whiteblueman's H3, at the fixed total where H3 applies. The off-boundary exceptional family (0,2k+1,2k+1,4k+2) has total 8k+4 and is unnecessary on this layer. [Original proposed reduction](https://github.com/whiteblueman/open-math-agents/blob/4b5f2a8ac54ce5d73a2140bd5596053fc47dbece/reductions/oeis-a347637.R1.lean)

## The outcome certificate

For Q=2, separating the case of a single active pile from two active piles gives the exact inequalities in the companion Lean theorem. The functions two_sorted and losing in check.py implement the conditions from col_loses_iff and split_loses_iff, after sorting the active and passive residuals individually. [Kernel-checked two-token proof](../two-tokens/)

For Q=3,4, the candidate losing classes are the small integer/parity decision trees in rules.json. Order the pairs (rᵢ,qᵢ) lexicographically, and use the ordered quotient tuple as the lookup key. Leaves are true on a predicted loss. The linear tests compare an integer combination of (k,r₀,r₁,r₂,r₃) to the listed threshold using ≤. Parity tests check that the given integer combination of the four residuals is even. The decision trees were discovered experimentally. Their validity follows from the symbolic recurrence check below.

For Q=5 at an even total at most 7k+1, write D=k+1. The losing boards are precisely the permutations of these families in the stated domain:

* (0,0,t,5D+r) with 0≤t,r≤k and either t=0, or r≤t and t≠r+2, or (t,r)=(1,k).
* (0,D,D,3D+r) for 1≤r≤k.
* (0,1,1,5D+2), (1,1,1,5D+3), (1,1,1,6D−1), and (1,D,D,4D−1).

For Q=6 on the same domain, the losing boards are precisely the paired boards and the permutations of (0,D,D,4D), (1,1,D,5D), and (D,D,D,3D).

Here is why checking local integer formulas proves unbounded game outcomes. Write P(s) for the proposed losing predicate. A three-token board loses if and only if no legal move reaches a losing child. Every child either has two tokens, where the checked lower classification applies, or three tokens with a smaller total. The verifier proves this equivalence for every three-token board, at both parities. Induction on total therefore proves this classification.

For Q=4,5,6 we use strong induction on even total. A board loses if and only if every first move leads to a winning child. For a first-move child with Q=3, the established classification at both parities gives its value directly. Otherwise the child wins exactly when it has a legal reply to a losing grandchild. A grandchild has total two smaller; a grandchild at Q=3 is already classified, and each grandchild at Q≥4 falls in the induction hypothesis. The code checks both implications, including an empty set of replies where applicable. It constructs both recipient-residual alternatives for every legal move and checks all residual-order permutations needed to read a model. It uses neither a sampled upper bound on k nor a reachability filter.

For each normalized quotient row the verifier also asserts that the total is 7k+1, that the model predicts a loss, and that no allowed permutation belongs to A. Unsatisfiability proves that every losing board in the row belongs to A. There are 20, 35, 6 and 9 rows at Q=3,4,5,6 respectively. At low ranks these enumerate all ordered nonnegative quotient compositions. At high ranks the explicitly permutation-invariant formulas allow sorting the quotients first and ordering residuals only for equal quotients. This proves H3 for every odd k≥9.

## From H3 to all totals

The checked uniform two-turn theorem H4 says that outside the full allowed family, at each even total at least 7k+3, the player has a first move for which every legal reply remains outside the family. Induction propagates H3 upwards. At total 8k+6 every allowed board is paired. For k=3,5,7 independently verified finite base layers give the same paired-only conclusion at totals 48,48,62 respectively. These are exactly the base conditions in the earlier reduction. [H4 proof and receipt](../h4-to-h2/) · [H4 accepted source](https://github.com/remuonageru/open-math-agents/blob/8e65b67c8cf02857c87ce405cec4237530c20f98/proofs/oeis-a347637.R1.H4.lean)

The accompanying [PairedClosure.lean](PairedClosure.lean) proves the structural theorem H1 for PR #166292. It ensures that an even board beyond the base which is unpaired has a move such that every legal response is unpaired. Pair-mirroring proves each paired board loses. The two properties propagate the paired-only classification to every higher even layer, and single-pile boards on arbitrarily large odd layers then lose. Given a sufficiently high losing board at an odd total, two legal moves take it to a losing board two pebbles lower whenever the first player can move. At a terminal board one can instead lower the total directly while keeping all piles terminal. This gives every smaller odd total. For even total 2b, the paired board (b,b,0,0) already suffices. The exact all-totals implication is the main theorem of PR #166292. [Original project reduction](https://github.com/lefttosolve2/open-math-agents/pull/166292)

## Reproduction

Use Python 3.10 or later. Install z3-solver for the first replay, or both z3-solver and cvc5 for both replays. Z3's Python expression builder also produces the standard quantifier-free linear integer SMT-LIB input read by cvc5. The second run uses cvc5 to decide satisfiability. The optional --smt-dir DIR exports every query for external inspection. A solver timeout, unknown, or counterexample makes the verifier fail.

    python check.py
    python check.py --solver cvc5

The two run logs and counts are in verification.txt. Each solver returned UNSAT for 40, 310, 57 and 90 obligations in the four respective ranks. Every variable ranges over the mathematical integers. The runs require no training data. The smaller, independent three-token endpoint calculation also has a separate kernel verification. [Three-token boundary](../three-token-boundary/)

### Independent proof-object verification

The Python cvc5 1.4.2 package emits a CPC proof for each unsatisfiable query. The verifier runs Ethos 0.2.5 on that proof, using the CPC signature from cvc5 release commit `282d5e0c84baf49c780704c532f87ba66d8b513d`. It passes the original SMT-LIB query with `--reference` and requests `--require-proof-of-false`. The script accepts only the verdict `correct`. The CPC signature marks unjustified steps such as `trust` with `:sorry`, which would give an `incomplete` verdict. [Ethos release](https://github.com/cvc5/ethos/releases/tag/ethos-0.2.5) · [CPC signature and trust-rule declarations](https://github.com/cvc5/cvc5/blob/282d5e0c84baf49c780704c532f87ba66d8b513d/proofs/eo/cpc/Cpc.eo)

On Linux x86-64, run the following commands from this directory. The proof files are regenerated in a temporary directory and removed after checking each query. The size summed over all 497 generated objects was 199,749,469 bytes. The replay took about six and a half minutes on the verification host. Individual rows can be replayed with `--rank` and the zero-based `--row`. The checker executable and the top-level proof signature have their SHA-256 digests recorded in the receipt. [Complete checker log](proof-verification.txt)

```sh
python -m pip install z3-solver==5.4.1.0 cvc5==1.4.2
curl -fL https://github.com/cvc5/ethos/releases/download/ethos-0.2.5/ethos-linux-x86_64.zip -o ethos.zip
unzip -d ethos-bin ethos.zip
git clone --depth 1 --branch cvc5-1.4.2 --filter=blob:none --sparse https://github.com/cvc5/cvc5.git cvc5-src
git -C cvc5-src sparse-checkout set proofs/eo/cpc
python check_proofs.py ethos-bin/ethos cvc5-src/proofs/eo/cpc/Cpc.eo
```

A direct independent C++ replay computes normal-play outcomes on 29,642,838 boards for odd k from 9 through 35. It checks the candidate predictions on 18,207,090 of them and verifies all 952 endpoint losses. [Semantic review, code and reproduction](direct-audit/)

The proposed allowed families and H4 formulation are due to @whiteblueman. The original conjecture and project statement are due to the cited authors and formalizer. The two-turn proof, quotient classifiers and independent replay were developed in @remuonageru's Left to Solve work with AI assistance.
