import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch2_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : (a > 0)) : Reply k (layout 2 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ ((((-2) * b) + ((-1) * c)) ≤ (-2))) ∧ (¬ ((((-1) * a) + ((-2) * b)) ≤ (-3)))))) ∨ ((c = 0) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((b = ((-1) + a)) ∧ (k ≤ b)) ∨ ((k ≥ (1 + a)) ∧ (b ≥ (-2)) ∧ (((b % 2) = 0) ∨ (0 ≥ b))))) ∨ ((¬ (b ≤ 0)) ∧ (c = a) ∧ (b ≤ a) ∧ (a ≤ (1 + c))) ∨ ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 11 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 2 (c) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch2_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : (a = 0)) : Reply k (layout 2 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((c = 0) ∧ (¬ (k ≤ b)) ∧ (¬ (a ≤ ((-1) + b)))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (b) (k) ((1 + a)) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,2,0,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch2_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 2 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ k)) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ a)) := by omega
  rcases choices with hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch2_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 2 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  exfalso; omega

private theorem branch2_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : (c > 0)) : Reply k (layout 2 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 2 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch2_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 2 k a b c) (edge : (c = 0)) : Reply k (layout 2 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ a) ∧ (a ≤ k) ∧ (((b = a) ∧ (k ≤ b)) ∨ ((k ≥ (2 + a)) ∧ (b ≥ 0) ∧ (((-2) ≥ b) ∨ ((b % 2) = 0))))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((b = ((-1) + a)) ∧ (k ≤ b)) ∨ ((k ≥ (1 + a)) ∧ (b ≥ (-2)) ∧ (((b % 2) = 0) ∨ (0 ≥ b))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed2 : RowClosed 2 := by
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
  · by_cases edge : a>0
    · exact branch2_20_1 k a b c hk odd hd edge
    · exact branch2_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch2_21_1 k a b c hk odd hd edge
    · exact branch2_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch2_23_1 k a b c hk odd hd edge
    · exact branch2_23_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
