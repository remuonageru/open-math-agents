import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch0_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : (a > 0)) : Reply k (layout 0 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ ((((-2) * b) + ((-1) * c)) ≤ (-2))) ∧ (¬ ((((-1) * a) + ((-2) * b)) ≤ (-3)))))) ∨ ((b = 0) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-2)) ∧ (((c % 2) = 0) ∨ (0 ≥ c))))) ∨ ((¬ (a ≤ (-1))) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (c ≤ 0)) ∧ (b = a) ∧ (a ≤ c) ∧ (c ≤ (1 + b))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 10 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (b) (((-1) + a)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch0_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : (a = 0)) : Reply k (layout 0 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((b = 0) ∧ (¬ (k ≤ c)) ∧ (¬ (a ≤ ((-1) + c)))) := by omega
  have hc := choices
  refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (c) (k) ((1 + a)) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,2,3,0]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch0_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 0 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((c = 0) ∧ (b ≤ a) ∧ (a ≤ k)) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + b)) ∧ (b ≤ a)) ∨ ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (b) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,1,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch0_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 0 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  exfalso; omega

private theorem branch0_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : (b > 0)) : Reply k (layout 0 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch0_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 0 k a b c) (edge : (b = 0)) : Reply k (layout 0 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((-2) ≥ c) ∨ ((c % 2) = 0))) ∨ ((c = a) ∧ (k ≤ c)))) ∨ ((¬ (a ≤ 0)) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-2)) ∧ (((c % 2) = 0) ∨ (0 ≥ c))))) ∨ ((¬ (a ≤ 0)) ∧ (a ≤ (1 + c)) ∧ (a ≤ ((-1) + k)) ∧ (((a = ((-1) + k)) ∧ (¬ (a ≤ ((-1) + c)))) ∨ ((a = (1 + c)) ∧ (k ≤ ((-1) + a))) ∨ ((k ≥ (2 + c)) ∧ ((2 * a) ≥ c) ∧ (((c % 2) = 0) ∨ (0 ≥ c))))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + a)) (c) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed0 : RowClosed 0 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch0_30_1 k a b c hk odd hd edge
    · exact branch0_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch0_31_1 k a b c hk odd hd edge
    · exact branch0_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch0_32_1 k a b c hk odd hd edge
    · exact branch0_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert
