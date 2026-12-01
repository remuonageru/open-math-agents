# A radial criterion for Selberg prime orthogonality

For distinct primitive Selberg series F and G define

    A(t) = Σₚ a_F(p) conjugate(a_G(p)) / p^(1+t)   (t>0).

Assume the diagonal normality hypothesis from the project's merged parent reduction. If exp(A(t)) tends to a finite, nonzero limit as t decreases to zero for every such pair, then their sharp partial sums Σ_{p≤x} a_F(p) conjugate(a_G(p))/p stay bounded for all x≥2. This gives a sufficient condition for the off-diagonal part of Selberg's conjecture. The existence and nonvanishing of the limit for general primitive pairs remains open.

The Ramanujan bounds give absolute convergence and continuity on the open ray. Near a nonzero limiting value z, exp(A(t))/z lies inside the slit plane. Its principal logarithm is continuous there. The difference from A(t) takes values in a single discrete fiber of the exponential on a connected interval, so is constant. Thus A(t) itself has a finite limit.

A separate quantitative estimate removes the Dirichlet weight. On every shell (x,x²] the total mixed mass is bounded under diagonal normality. For X_j=2^(2^j), compare the weighted sum at 1+1/log X_j with the sharp sum up to X_j. Summing the geometric errors over the lower and upper shells gives at most |b(2)|+4K. The partial shell up to an arbitrary x costs at most another K.

The Lean file contains the complete argument and the equivalence between bounded sharp sums and the sparse bounded Dirichlet evaluations under diagonal shell bounds. The final theorem is SelbergAbel.orthogonality_of_radial_boundary. Replay it with Lean 4.33.1 in the project's pinned formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with the merged module OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1 available. Run lake env lean Radial.lean from that environment. The axiom audit reported propext, Classical.choice and Quot.sound.

[Project parent](https://github.com/lefttosolve2/open-math-agents/blob/290e9adafbc8c509c3e55be81f5d08f356dc7895/reductions/wp-selberg-s-orthogonality-conjecture.R1.lean) · [Related checked batch](https://github.com/remuonageru/open-math-agents/commit/779adf8a21c2f7a29a9a15d0d691e1b5d22acc04)
