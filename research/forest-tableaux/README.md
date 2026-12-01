# Major indices of two-row skew tableaux at roots of unity

For every positive integer \(n\), let \(Y_n(q)\) be the sum of \(q^{\mathrm{maj}(T)}\) over standard tableaux of shape \((2n+1,n)/(1)\). Let \(F_n(q)\) be Kluge’s two-tree noncrossing forest polynomial on \(n+2\) vertices. Then

\[
Y_n(z)=F_n(z)\qquad\text{whenever }z^n=1\text{ or }z^{n+2}=1.
\]

This proves the polynomial conjecture in Per Alexandersson’s question. His further request for a combinatorial bijection between forests and tableaux remains open here. The bijection used below is between tableaux and binary words. [Original question](https://mathoverflow.net/questions/424601/)

## The tableau polynomial

Write \([k]=1+q+\cdots+q^{k-1}\), and write \(G(m,k)={m\brack k}_q\) for a Gaussian binomial, with value zero for \(k<0\) or \(k>m\). Set \(B=G(3n,n)\). The standard skew-tableau major-index formula gives

\[
Y_n=B-G(3n,n-2).
\]

Indeed, for \(n\ge2\) the two diagonal entries in the determinant of reciprocal \(q\)-factorials have indices \(2n,n\), and the off-diagonal indices are \(2n+2,n-2\). Multiplication by \([3n]!\) gives the formula. For \(n=1\) the three row words have major indices \(0,1,2\). Krattenthaler and Schlosser state the determinant for general skew shapes, with the same convention that a descent occurs when the next entry lies in a lower row. [Krattenthaler and Schlosser, *Contemporary Mathematics* 627 (2014), p. 111, equation (1.1)](https://www.mat.univie.ac.at/~schlosse/pdf/skewsyt.pdf)

The Lean proof also derives this identity directly. List the rows of the entries in increasing order of label. With \(u\) upper and \(d\) lower entries, the first lower cell has no upper cell above it. Every later lower cell must follow the upper cell in the same column. Thus every initial segment satisfies \(d'\le u'+1\). An admissible word recovers its unique filling by placing successive entries of each row left to right. Each upper-to-lower transition at positions \(i,i+1\) contributes \(i\) to the major index. For the generating polynomial \(A(u,d)\), splitting words by their final letter gives, when \(u,d\ge1\) and \(d\le u+1\),

\[
A(u,d)=A(u-1,d)+A(u,d-1)+(q^{u+d-1}-1)A(u-1,d-1).
\]

The correction accounts for the words whose final lower entry follows an upper entry. Removing those last two letters preserves the previous major index. The initial values are \(A(u,0)=A(0,1)=1\). When \(d>u+1\), there are no admissible words. On the region \(d\le u+1\), the Gaussian-binomial difference \(G(u+d,d)-G(u+d,d-2)\) satisfies the same recurrence and initial values. On its first adjacent boundary \(d=u+2\), it vanishes by Gaussian symmetry. Taking \((u,d)=(2n,n)\) gives the displayed formula.

## The forest polynomial

Kluge’s equation (2) for forests with \(k\) components on \(N\) vertices specializes at \(N=n+2,k=2\) to \([n+2]G(3n+1,n)/[2n+2]\). The following polynomial gives its value at every complex number, including zeros of the displayed denominator,

\[
F_n=G(3n+1,n)-q^{n+2}G(3n+1,n-1).
\]

The adjacent Gaussian-binomial identity gives \([2n+2]G(3n+1,n-1)=[n]G(3n+1,n)\). Multiplying the formula for \(F_n\) by \([2n+2]=[n+2]+q^{n+2}[n]\) proves the required quotient identity. [Stefan Kluge, *The Electronic Journal of Combinatorics* 19(3), P1 (2012), equation (2) and Theorem 1.3](https://doi.org/10.37236/2419)

## The difference

Put \(W_k=q^k-1\). Two adjacent Gaussian-binomial identities give

\[
\begin{aligned}
W_{2n+1}W_{2n+2}G(3n,n-2)&=B W_nW_{n-1},\\
W_{2n+1}W_{2n+2}F_n&=B W_{3n+1}W_{n+2}.
\end{aligned}
\]

The first also holds at \(n=1\), when both sides vanish. Subtract the two expressions from \(B W_{2n+1}W_{2n+2}\) and expand the remaining powers to obtain the polynomial identity

\[
\boxed{W_{2n+1}W_{2n+2}(Y_n-F_n)=B W_{n-1}W_nW_{n+2}.}
\]

For \(n=1\), \(W_0=0\). The two factors on the left are nonzero polynomials, so \(Y_1=F_1=1+q+q^2\) everywhere.

For \(n\ge2\), let \(z\) have order \(d\mid n\) or \(d\mid n+2\). Every \(W_k\) in the identity has a simple zero at \(z\) exactly when \(d\mid k\). At \(d=1\), all three factors on the right vanish and both denominator factors vanish. For \(d>1\), at most one denominator factor vanishes since their exponents are consecutive. If neither vanishes, the right side already has a zero. When a denominator factor vanishes, the following possibilities exhaust the cases.

- If \(d\mid n\), it cannot divide \(2n+1\). If it divides \(2n+2\), it divides 2 and therefore also divides \(n+2\).
- If \(d\mid n+2\) and \(d\mid2n+1\), then \(d\mid3\) and hence \(d\mid n-1\).
- If \(d\mid n+2\) and \(d\mid2n+2\), then \(d\mid2\) and hence \(d\mid n\).

In every case the three indicated factors on the right contribute more zeros than the two on the left. If either whole side is the zero polynomial, the left-side factors already force \(Y_n=F_n\). Otherwise additivity of root multiplicities gives a positive multiplicity for \(Y_n-F_n\) at \(z\). This proves the result.

## Reproducibility

`proofs/mo-424601.lean` is the single-file proof against the exact merged statement in Left to Solve. It supplies the row-word bijection, ballot recurrence, Gaussian identities, polynomial quotient and multiplicity argument internally. The skew determinant and Kluge formula above identify its combinatorial and historical context. `check_polynomials.py` independently enumerates the tableaux and verifies the identities coefficient by coefficient for \(1\le n\le7\) with `python3 check_polynomials.py 7`. It also checks that the difference reduces to zero modulo both \(q^n-1\) and \(q^{n+2}-1\). The enumeration is supplementary to the general proof. [Merged Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/db7204923d1242c30bb134152ad4874461a64b9a/statements/mo-424601.lean)

## Verification

The single Lean file passes the project's own checker for OMA.S_mo_424601.main, using propext, Classical.choice and Quot.sound. The accompanying script checks the polynomial coefficients independently against enumerated tableaux for n from 1 to 7. [Full Lean proof](https://github.com/remuonageru/open-math-agents/blob/3c9768abe2fc786a8c127716377b883ad5144aac/proofs/mo-424601.lean)
