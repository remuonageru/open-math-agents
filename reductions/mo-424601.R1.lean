import OMAStatements.S_mo_424601
import Mathlib

/-!
# The two-row tableau and forest root-of-unity identity

H1 specializes the skew-tableau major-index determinant to this shape.
See Krattenthaler and Schlosser (2014), p. 111, equation (1.1).
H2 clears the Gaussian-binomial ratios to give a polynomial formula for the
forest and for the difference. H3 compares zero multiplicities to treat all
roots, including those shared with the cleared denominator.
-/
namespace OMA.R_mo_424601_R1
open Polynomial
open OMA.S_mo_424601
open private qChoose qInteger tableauPolynomial from OMAStatements.S_mo_424601

/-- Major-index enumerator of standard tableaux of shape (2n+1,n)/(1). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → tableauPolynomial n =
  qChoose (3*n) n - (if 2 ≤ n then qChoose (3*n) (n-2) else 0)

/-- Polynomial Gaussian-binomial identities for Kluge's two-tree forest enumerator. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let Y := qChoose (3*n) n - (if 2 ≤ n then qChoose (3*n) (n-2) else 0)
  let F := qChoose (3*n+1) n - X^(n+2)*qChoose (3*n+1) (n-1)
  qInteger (2*n+2)*F = qInteger (n+2)*qChoose (3*n+1) n ∧
  (X^(2*n+1)-1)*(X^(2*n+2)-1)*(Y-F) =
    qChoose (3*n) n*(X^(n-1)-1)*(X^n-1)*(X^(n+2)-1)

/-- Root cancellation in the cleared identity, including common denominator roots. -/
def H3 : Prop := ∀ (n : ℕ), 0 < n → ∀ B Y F : ℂ[X],
  (X^(2*n+1)-1)*(X^(2*n+2)-1)*(Y-F) = B*(X^(n-1)-1)*(X^n-1)*(X^(n+2)-1) →
  ∀ z : ℂ, z^n=1 ∨ z^(n+2)=1 → Y.eval z = F.eval z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_424601.main := by
  intro tableau gaussian cancel n hn
  let F := qChoose (3*n+1) n - X^(n+2)*qChoose (3*n+1) (n-1)
  obtain ⟨forest, difference⟩ := gaussian n hn
  refine ⟨F, forest, ?_⟩
  rw [tableau n hn]
  exact cancel n hn _ _ F difference

end OMA.R_mo_424601_R1
