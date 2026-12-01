import OMAReductions.R_mo_424601_R1
import Mathlib

/-! Algebraic cancellation for the root-of-unity identity in MathOverflow 424601. -/
namespace ForestCyclicSieving

open Polynomial

private def dividesIndicator (d k : ℕ) : ℕ := if d ∣ k then 1 else 0

private theorem vanishing_count (n d : ℕ) (hn : 2 ≤ n) (hd : d ∣ n ∨ d ∣ n+2) :
    dividesIndicator d (2*n+1) + dividesIndicator d (2*n+2) <
      dividesIndicator d (n-1) + dividesIndicator d n + dividesIndicator d (n+2) := by
  by_cases h : d = 1
  · simp [h, dividesIndicator]
  have one_false : ¬ d ∣ 1 := by simpa using h
  have f₁ : d ∣ n → ¬ d ∣ 2*n+1 := by
    intro h₁ h₂
    apply one_false
    simpa using Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ 2)
  have f₂ : d ∣ n → d ∣ 2*n+2 → d ∣ n+2 := by
    intro h₁ h₂
    have ha := Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ 2)
    exact dvd_add h₁ (by simpa using ha)
  have f₃ : d ∣ n+2 → d ∣ 2*n+1 → d ∣ n-1 := by
    intro h₁ h₂
    have ha := Nat.dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
    have hthree : d ∣ 3 := by
      convert ha using 1
      omega
    have hb := Nat.dvd_sub h₁ hthree
    convert hb using 1
    omega
  have f₄ : d ∣ n+2 → d ∣ 2*n+2 → d ∣ n := by
    intro h₁ h₂
    have ha := Nat.dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂
    have htwo : d ∣ 2 := by
      convert ha using 1
      omega
    simpa using Nat.dvd_sub h₁ htwo
  have separate : d ∣ 2*n+1 → ¬ d ∣ 2*n+2 := by
    intro h₁ h₂
    apply one_false
    have hb := Nat.dvd_sub h₂ h₁
    convert hb using 1
    omega
  unfold dividesIndicator
  split_ifs <;> omega

private noncomputable def unityPolynomial (n : ℕ) : ℂ[X] := X^n - 1

private theorem unityPolynomial_ne_zero {n : ℕ} (hn : 0 < n) : unityPolynomial n ≠ 0 := by
  simpa [unityPolynomial] using (X_pow_sub_C_ne_zero hn (1:ℂ))

private theorem unityPolynomial_multiplicity {n : ℕ} (hn : 0 < n) (z : ℂ) :
    rootMultiplicity z (unityPolynomial n) = dividesIndicator (orderOf z) n := by
  have hsep : (unityPolynomial n).Separable := by
    simpa [unityPolynomial] using
      (separable_X_pow_sub_C (n := n) (1:ℂ) (by exact_mod_cast hn.ne') one_ne_zero)
  have hroot : (unityPolynomial n).IsRoot z ↔ z^n = 1 := by
    simp [unityPolynomial, Polynomial.IsRoot, sub_eq_zero]
  by_cases h : orderOf z ∣ n
  · have hpos := (rootMultiplicity_pos (unityPolynomial_ne_zero hn)).2
      (hroot.2 (orderOf_dvd_iff_pow_eq_one.1 h))
    have hle := rootMultiplicity_le_one_of_separable hsep z
    simp [dividesIndicator, h]
    omega
  · simp [dividesIndicator, h, rootMultiplicity_eq_zero
      (show ¬ (unityPolynomial n).IsRoot z from fun hz => h (orderOf_dvd_iff_pow_eq_one.2 (hroot.1 hz)))]

private theorem mult_of_mul {P Q : ℂ[X]} (z : ℂ) (hp : P ≠ 0) (hq : Q ≠ 0) :
    rootMultiplicity z (P*Q) = rootMultiplicity z P + rootMultiplicity z Q :=
  rootMultiplicity_mul (mul_ne_zero hp hq)

/-- A polynomial identity, with all denominators cleared, implies the required equality
at every nth and (n+2)th root of unity, including the roots where the quotient has a removable
singularity. B, Y and F will be the central Gaussian binomial, tableau and forest polynomials. -/
theorem evaluate_at_roots (n : ℕ) (hn : 0 < n) (B Y F : ℂ[X])
    (H : (X^(2*n+1)-1)*(X^(2*n+2)-1)*(Y-F)
      = B*(X^(n-1)-1)*(X^n-1)*(X^(n+2)-1)) (z : ℂ) (hz : z^n=1 ∨ z^(n+2)=1) :
    Y.eval z = F.eval z := by
  change unityPolynomial (2*n+1) * unityPolynomial (2*n+2) * (Y-F)
      = B * unityPolynomial (n-1) * unityPolynomial n * unityPolynomial (n+2) at H
  have h₁ := unityPolynomial_ne_zero (n := 2*n+1) (by omega)
  have h₂ := unityPolynomial_ne_zero (n := 2*n+2) (by omega)
  by_cases hY : Y-F = 0
  · simp [sub_eq_zero.mp hY]
  have hL := mul_ne_zero (mul_ne_zero h₁ h₂) hY
  have hR := H ▸ hL
  have hB := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hR).1).1).1
  have hP := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hR).1).1
  have hQ := (mul_ne_zero_iff.mp hR).1
  have hn' : 2 ≤ n := by
    by_contra h
    have he : n = 1 := by omega
    simp [he, unityPolynomial] at hR
  have hsmall := unityPolynomial_ne_zero (n := n-1) (by omega)
  have hmid := unityPolynomial_ne_zero hn
  have hlast := unityPolynomial_ne_zero (n := n+2) (by omega)
  have heq := congrArg (rootMultiplicity z) H
  rw [mult_of_mul z (mul_ne_zero h₁ h₂) hY, mult_of_mul z h₁ h₂,
    mult_of_mul z hQ hlast, mult_of_mul z hP hmid, mult_of_mul z hB hsmall,
    unityPolynomial_multiplicity (by omega), unityPolynomial_multiplicity (by omega),
    unityPolynomial_multiplicity (by omega), unityPolynomial_multiplicity hn,
    unityPolynomial_multiplicity (by omega)] at heq
  have count := vanishing_count n (orderOf z) hn'
    (hz.imp orderOf_dvd_iff_pow_eq_one.2 orderOf_dvd_iff_pow_eq_one.2)
  have hpos : 0 < rootMultiplicity z (Y-F) := by omega
  have hr := (rootMultiplicity_pos hY).1 hpos
  simpa [Polynomial.IsRoot, sub_eq_zero] using hr



end ForestCyclicSieving

theorem OMA.solution : OMA.R_mo_424601_R1.H3 := ForestCyclicSieving.evaluate_at_roots
