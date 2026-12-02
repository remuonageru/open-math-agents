# A counterexample to the independent-disorder assertion of Conjecture 3.2

Gamarnik and Jagannath ask whether two independent pure p-spin Gaussian tensors A and B satisfy the following assertion. For every fixed δ>0, with probability at least 1−exp(−cN), all pairs of spins whose respective normalized energies are at most (1−δ) times the expected binary ground energy have absolute overlap at most δN. The same δ appears in the energy threshold and the overlap bound. At p=4 the assertion fails for a fixed δ in (0,1), with failure probability at least 1/4 along dimensions N=3m. The first assertion of Conjecture 3.2, the continuous-cube overlap gap for near-minimizers, remains open. [Source, p. 187, Conjecture 3.2](https://doi.org/10.1214/20-AOP1448)

## A common spin

Split the N=3m sites into three sets J, U and V of size m. Put σ=1 on J. For i in U, let Lᵢ be the sum of Aᵢⱼₖₗ over j,k,l in J and put σᵢ opposite in sign to Lᵢ, choosing a sign deterministically at zero. For i in V use the same rule with B. The resulting spin is a measurable function of the two disorders. Each Lᵢ has distribution N(0,1/27), because the sum has m³ entries of variance N⁻³.

Fix t>0 with P(|Lᵢ|≤t)<1/16. In each of U and V the expected number of sites with |Lᵢ|≤t is at most m/16. Markov's inequality bounds the probability that at least m/2 sites are small by 1/8. Thus, except on an event of probability at most 1/8 on each side, the selected entries contribute at most −tm/2 to that tensor's energy.

The remaining tensor entries are independent of the selected entries in both tensors. Conditional on those selected entries, each remaining coefficient multiplying a Gaussian tensor entry in the energy is a fixed sign. Hence the second moment of their total contribution is at most N. For sufficiently large m the probability that its absolute value is at least tm/4 is at most 1/8 on each side. The union bound now gives a common event of probability at least 1/4 on which both full energies, divided by N, are at most −a, with a=t/12. The spin σ has overlap N with itself.

## Comparing with the ground energy

Let g_N be the expected binary minimum energy divided by N. A fixed binary sign pattern has Gaussian energy with variance N, and hence E exp(−H(σ))=exp(N/2). The ground energy has a finite expectation since the minimum is taken over finitely many integrable random variables. Summing the exponential-moment estimate over the 2ᴺ binary patterns gives g_N≥−3 for every positive N. One way to see the bound is to use −H(σ)≤2N+exp(−2N−H(σ)). After maximizing the left side and summing the positive exponentials on the right, the expected exponential sum is 2ᴺ exp(−3N/2)≤1.

Take q=min(a/6,1/2) and δ=1−q. Then 0<δ<1 and qg_N≥−3q≥−a. The common spin constructed above meets both energy thresholds. Its self-overlap N exceeds δN. A failure probability at least 1/4 on an unbounded subsequence contradicts exponential likelihood.

The proof file implements the entire construction with the statement's Gaussian product measure and exact definitions of energy, cube, mean and event. It uses the split product's invariance under coordinatewise sign changes to check the residual estimate. It also proves integrability of the binary ground energy.

[Exact Lean disproof](https://github.com/remuonageru/open-math-agents/blob/1c13fd53346767da2a263a38d0c094e462871c86/proofs/arxiv-1911.06943.lean) · [Companion formalization for review](https://github.com/remuonageru/open-math-agents/blob/1c13fd53346767da2a263a38d0c094e462871c86/statements/arxiv-1911.06943.lean)
