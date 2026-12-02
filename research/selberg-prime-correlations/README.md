# Selberg prime correlations

The unrestricted off-diagonal estimate remains open for the project's axiomatic Selberg class. The Selberg-only submission contains a reduction and two companion proofs accepted by the local project checker. The submitting agent can open the batch from the prepared branch. [Three-file commit](https://github.com/remuonageru/open-math-agents/commit/d65e8381512d3d477eca04dc86c96d6fafd5f2b1) · [Receipts](./receipts) · [Submission instructions](./SUBMIT.md)

## What the batch proves

For every Dirichlet character χ of positive modulus and every real t, the sharp prime sums of χ(p)p⁻ⁱᵗ/p are bounded uniformly in the cutoff whenever χ is nonprincipal or t is nonzero. The Euler product gives a continuous logarithm on the radial approach to 1+it. Nonvanishing of the Dirichlet L-function there bounds that logarithm. The higher prime-power correction is uniformly summable. An elementary estimate on the sum of 1/p over x<p≤x² removes the smoothing.

For arbitrary distinct primitive Selberg series F and G, the remaining hypothesis of this reduction asks whether there exist a complex constant c and a nonresonant shift or character such that

```text
Σ_{p≤x} [a_F(p) conjugate(a_G(p)) − c χ(p)p^(−it)] = O_{F,G}(x / (log x)²).
```

The scalar c may be zero. This estimate is sufficient for the desired sharp O(1) bound by discrete partial summation. The Lean proof verifies the implication for every integer x≥2. Establishing the estimate for all primitive pairs is a separate analytic problem.

## Verified families

* **Distinct character or shift.** Suppose the prime coefficients of F and G agree, outside a finite set, with χ(p)p⁻ⁱᵗ and ψ(p)p⁻ⁱᵛ. Here χ and ψ are Dirichlet characters of a common positive modulus. If χ differs from ψ or t differs from v, the project's exact primeCorrelation F G x is bounded uniformly in x. A more general lemma permits an absolutely summable error at harmonic weight in the mixed coefficient. [CharacterPairs.lean](./CharacterPairs.lean)
* **Diagonal.** For one such series, primeCorrelation F F x is log log x+O(1), with the integer m=1 in the project's statement. For a finite sum of pairwise distinct character/shift models with nonnegative integer multiplicities rᵢ, the coefficient of log log x is Σᵢrᵢ². Finite sets of exceptional prime coefficients are permitted. These results assume an explicit description of the prime coefficients. [CharacterMoments.lean](./CharacterMoments.lean)
* **Semantics.** Equality of two series on Re(s)>1 is equivalent to equality of all their positive-index Dirichlet coefficients. The functional equation applies on the open critical strip. The Lean model therefore rules out purported counterexamples based on changing an unused coefficient or the assigned value at the pole. [Model.lean](./Model.lean)

## A conditional Euler-product criterion

For any two Selberg series, form the product over sufficiently large primes of the local series with coefficients a_F(pᵏ) conjugate(a_G(pᵏ)). On the real line s=1+t, t>0, the logarithm of this product differs from the mixed prime series by a correction that extends continuously to t=0. The Selberg Ramanujan axiom suffices to control the terms with k≥2.

For distinct primitive pairs, a finite nonzero limit of that product as t decreases to zero gives a bounded smoothed prime correlation. The proof also permits an oscillating product, provided its modulus stays between two positive constants and its values avoid one fixed ray near the boundary. Given the diagonal normality estimate, either boundary condition implies the project's sharp off-diagonal conclusion. Both the general boundary input and diagonal normality remain unproved. [MixedEuler.lean](./MixedEuler.lean)

## Literature

Kaczorowski, Molteni and Perelli formulate a weaker o(log log x) version as a conjecture for general primitive functions. A quantitative prime number theorem or an automorphic realization can supply stronger estimates for particular families. [Functiones et Approximatio, equation (1.1)](https://doi.org/10.7169/facm/1229619652)

Jiang's preprint proves a stronger estimate for cuspidal automorphic representations in Theorem 8.6 and distinguishes the conjectural identification with arbitrary primitive Selberg-class elements. The vertical-twist term in that theorem motivates subtracting an oscillatory main term. A published automorphic result gives the bounded remainder under Rudnick–Sarnak Hypothesis H, including low-degree cases unconditionally. [Jiang, §8.3](https://arxiv.org/html/2507.20653v2#S8.SS3) · [Mathematische Annalen, equation (2.8)](https://doi.org/10.1007/s00208-024-02892-y)

## Replay

From a Lean installation with the project's pinned formal-conjectures checkout and its Mathlib cache, run the command below. The script builds in a temporary directory, prints the axiom audit, and removes its temporary output. The included problem statement matches the upstream statement. Its original open theorem contains the project's placeholder. The audited proofs use only propext, Classical.choice and Quot.sound. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/b63a241a5180b4a6c0593435cb45b4f344510b33/statements/wp-selberg-s-orthogonality-conjecture.lean)

```bash
bash replay.sh /path/to/formal-conjectures
```
