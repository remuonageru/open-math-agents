import OMAReductions.R_mo_424601_R1
import Mathlib
-- Credit: @remuonageru
/-! Gaussian-binomial identities for the Pascal normalization in MO 424601. -/
namespace ForestGaussian
open Polynomial Finset
noncomputable section

open OMA.S_mo_424601
open private qChoose qInteger from OMAStatements.S_mo_424601

def fac : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => qInteger (k+1) * fac k

def G (u d : ℕ) := qChoose (u+d) d

theorem qInteger_add (u d : ℕ) : qInteger (u+d)=qInteger u+ X^u*qInteger d := by
  induction d with
  | zero => simp [qInteger]
  | succ d ih =>
    change qInteger ((u+d)+1) = _
    simp only [qInteger,sum_range_succ] at ih ⊢
    rw [ih,mul_add,pow_add,add_assoc]

theorem qInteger_ne_zero (k : ℕ) : qInteger (k+1) ≠ 0 := by
  intro h
  have hh := congrArg (eval (1:ℂ)) h
  simp [qInteger] at hh
  exact (show (k:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k) hh

theorem fac_ne_zero (k : ℕ) : fac k ≠ 0 := by
  induction k with
  | zero => simp [fac]
  | succ k ih => exact mul_ne_zero (qInteger_ne_zero k) ih

theorem above {m k : ℕ} (h : m<k) : qChoose m k=0 := by
  induction m generalizing k with
  | zero => cases k <;> simp_all [qChoose]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k => simp [qChoose, ih (k:=k+1) (by omega), ih (k:=k) (by omega)]

theorem g_bottom (u : ℕ) : G u 0=1 := by cases u <;> rfl
theorem g_left (d : ℕ) : G 0 d=1 := by
  have h (k : ℕ) : qChoose k k=1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [qChoose,above (m:=k) (k:=k+1) (by omega),ih]
  simpa [G] using h d

theorem g_pascal (u d : ℕ) :
    G (u+1) (d+1)=G u (d+1)+X^(u+1)*G (u+1) d := by
  simp only [G]
  rw [show (u+1)+(d+1)=(u+(d+1))+1 by omega, qChoose]
  rw [show u+(d+1)-d=u+1 by omega,show u+(d+1)=u+1+d by omega]

/-- No division by a polynomial is needed in the factorial formula. -/
theorem factorial (u d : ℕ) : G u d * fac u * fac d=fac (u+d) := by
  induction u generalizing d with
  | zero => simp [g_left,fac]
  | succ u top =>
    induction d with
    | zero => simp [g_bottom,fac]
    | succ d side =>
      have L := top (d+1)
      have R := side
      have hsum := qInteger_add (u+1) (d+1)
      have eq : u+(d+1)=u+1+d := by omega
      rw [g_pascal]
      calc
        _ = qInteger (u+1)*(G u (d+1)*fac u*fac (d+1)) +
            X^(u+1)*qInteger (d+1)*(G (u+1) d*fac (u+1)*fac d) := by
               simp only [fac];ring
        _ = (qInteger (u+1)+X^(u+1)*qInteger (d+1))*fac (u+1+d) := by rw [L,R,eq];ring
        _ = _ := by rw [←hsum]; rfl

theorem g_symm (u d : ℕ) : G u d=G d u := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne_zero u) (fac_ne_zero d))
  calc
    _ = fac (u+d) := by rw [←mul_assoc,factorial]
    _ = fac (d+u) := by rw [Nat.add_comm u d]
    _ = _ := by rw [mul_comm (fac u) (fac d),←mul_assoc,factorial]

theorem g_raise_left (u d : ℕ) :
    qInteger (u+1) * G (u+1) d = qInteger (u+d+1) * G u d := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne_zero u) (fac_ne_zero d))
  have L := factorial (u+1) d
  have R := factorial u d
  calc
    _ = G (u+1) d * fac (u+1) * fac d := by rw [fac];ring
    _ = fac (u+d+1) := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using L
    _ = _ := by rw [fac,←R];ring

theorem g_raise_right (u d : ℕ) :
    qInteger (d+1) * G u (d+1) = qInteger (u+d+1) * G u d := by
  simpa only [g_symm (d+1) u,g_symm d u,Nat.add_comm d u] using g_raise_left d u

theorem choose_raise_right (m k : ℕ) (h : k ≤ m) :
    qInteger (k+1) * qChoose (m+1) (k+1) = qInteger (m+1) * qChoose m k := by
  simpa only [G,←Nat.add_assoc,Nat.sub_add_cancel h]
    using g_raise_right (m-k) k

theorem choose_raise_left (m k : ℕ) (h : k ≤ m) :
    qInteger (m+1-k) * qChoose (m+1) k = qInteger (m+1) * qChoose m k := by
  have a : m+1-k=m-k+1 := by omega
  have b : m-k+1+k=m+1 := by omega
  simpa only [G,a,b,Nat.sub_add_cancel h] using g_raise_left (m-k) k

theorem qInteger_geom (n : ℕ) : (X-1) * qInteger n = X^n-1 := by
  induction n with
  | zero => simp [qInteger]
  | succ n ih =>
    simp only [qInteger,sum_range_succ] at ih ⊢
    rw [mul_add,ih,pow_succ]
    ring

theorem g_power_ratio (u d : ℕ) :
    (X^(u+1)-1)*G (u+1) d = (X^(u+d+1)-1)*G u d := by
  rw [←qInteger_geom,←qInteger_geom,mul_assoc,g_raise_left,←mul_assoc]

end
end ForestGaussian
namespace ForestGaussian
open Polynomial
noncomputable section

def W (k : ℕ) : ℂ[X] := X^k-1

open OMA.S_mo_424601
open private qChoose qInteger from OMAStatements.S_mo_424601

lemma raise_power (m k : ℕ) (h : k ≤ m) :
    W (m+1-k)*qChoose (m+1) k=W (m+1)*qChoose m k := by
  simp only [W,←qInteger_geom,mul_assoc,choose_raise_left m k h]

lemma same_row (m k : ℕ) (h : k+1 ≤ m) :
    qInteger (m-k)*qChoose m k=qInteger (k+1)*qChoose m (k+1) := by
  let u := m-(k+1)
  have a : u+1=m-k := by dsimp [u];omega
  have b : u+1+k=m := by dsimp [u];omega
  have c : u+(k+1)=m := by dsimp [u];omega
  simpa only [G,b,c,a,Nat.sub_add_cancel (show k ≤ m by omega)] using (g_raise_left u k).trans (g_raise_right u k).symm

lemma same_power (m k : ℕ) (h : k+1 ≤ m) :
    W (m-k)*qChoose m k=W (k+1)*qChoose m (k+1) := by
  simp only [W,←qInteger_geom,mul_assoc,same_row m k h]

def corrected (n : ℕ) := if 2 ≤ n then qChoose (3*n) (n-2) else 0
def forest (n : ℕ) := qChoose (3*n+1) n-X^(n+2)*qChoose (3*n+1) (n-1)

lemma quotient_identity (n : ℕ) (hn : 0<n) :
    qInteger (2*n+2)*forest n=qInteger (n+2)*qChoose (3*n+1) n := by
  have h := same_row (3*n+1) (n-1) (by omega)
  rw [show 3*n+1-(n-1)=2*n+2 by omega,show n-1+1=n by omega] at h
  have sum := qInteger_add (n+2) n
  rw [show n+2+n=2*n+2 by omega] at sum
  dsimp [forest]
  calc
    _ = qInteger (2*n+2)*qChoose (3*n+1) n -
          X^(n+2)*(qInteger (2*n+2)*qChoose (3*n+1) (n-1)) := by ring
    _ = _ := by rw [h,sum];ring

lemma corrected_weight (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*corrected n = W n * W (n-1)*qChoose (3*n) n := by
  by_cases h : 2 ≤ n
  · have h1 := same_power (3*n) (n-1) (by omega)
    have h2 := same_power (3*n) (n-2) (by omega)
    rw [show 3*n-(n-1)=2*n+1 by omega,show n-1+1=n by omega] at h1
    rw [show 3*n-(n-2)=2*n+2 by omega,show n-2+1=n-1 by omega] at h2
    simp only [corrected,if_pos h]
    rw [mul_assoc,h2,mul_left_comm,h1];ring
  · have e : n=1 := by omega
    subst n; simp [W,corrected]

lemma forest_weight (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*forest n = W (3*n+1)*W (n+2)*qChoose (3*n) n := by
  have h := congrArg (fun P : ℂ[X] => (X-1)*P) (quotient_identity n hn)
  simp only [←mul_assoc,qInteger_geom] at h
  change W (2*n+2)*forest n = W (n+2)*qChoose (3*n+1) n at h
  have r := raise_power (3*n) n (by omega)
  rw [show 3*n+1-n=2*n+1 by omega] at r
  rw [mul_assoc,h,mul_left_comm,r];ring

lemma exponents (q : ℂ[X]) (n : ℕ) (hn : 0<n) :
    (q^(2*n+1)-1)*(q^(2*n+2)-1) - (q^n-1)*(q^(n-1)-1) -
    (q^(3*n+1)-1)*(q^(n+2)-1) = (q^(n-1)-1)*(q^n-1)*(q^(n+2)-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one,
    Nat.mul_comm 2 k,Nat.mul_comm 3 k,pow_add,pow_mul,pow_one]
  ring

theorem factorization (n : ℕ) (hn : 0<n) :
    W (2*n+1)*W (2*n+2)*(qChoose (3*n) n-corrected n-forest n)=
      qChoose (3*n) n*W (n-1)*W n*W (n+2) := by
  have h := exponents (X : ℂ[X]) n hn
  change W (2*n+1)*W (2*n+2)-W n*W (n-1)-W (3*n+1)*W (n+2) =
    W (n-1)*W n*W (n+2) at h
  rw [mul_sub,mul_sub,corrected_weight n hn,forest_weight n hn]
  linear_combination (qChoose (3*n) n)*h

end
end ForestGaussian

theorem OMA.solution : OMA.R_mo_424601_R1.H2 := by
  intro n hn
  exact ⟨ForestGaussian.quotient_identity n hn,ForestGaussian.factorization n hn⟩
