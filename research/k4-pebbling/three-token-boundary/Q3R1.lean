import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch1_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (a > 0)) : Reply k (layout 1 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 3 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (a = 0)) : Reply k (layout 1 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch1_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 1 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 17 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 1 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch1_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (c > 0)) : Reply k (layout 1 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((¬ ((((-1) * b) + c) ≤ 2)) ∨ ((((-1) * k) + a) ≤ (-1)))) := by omega
  have hc := choices
  refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 20 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (c = 0)) : Reply k (layout 1 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch1_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (a > 0)) : Reply k (layout 1 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 4 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (a = 0)) : Reply k (layout 1 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch1_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 1 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 14 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 1 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch1_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (b > 0)) : Reply k (layout 1 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 1 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch1_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 1 k a b c) (edge : (b = 0)) : Reply k (layout 1 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-2)) ∧ (((c % 2) = 0) ∨ (0 ≥ c))))) ∨ ((¬ (a ≤ 0)) ∧ (a ≤ (1 + c)) ∧ (a ≤ ((-1) + k)) ∧ (((k ≥ (2 + c)) ∧ ((2 * a) ≥ c) ∧ (((c % 2) = 0) ∨ (0 ≥ c))) ∨ ((a = (1 + c)) ∧ (k ≤ ((-1) + a))) ∨ ((a = ((-1) + k)) ∧ (¬ (a ≤ ((-1) + c)))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + a)) (c) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed1 : RowClosed 1 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at H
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
    · exact branch1_20_1 k a b c hk odd hd edge
    · exact branch1_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch1_21_1 k a b c hk odd hd edge
    · exact branch1_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch1_23_1 k a b c hk odd hd edge
    · exact branch1_23_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch1_30_1 k a b c hk odd hd edge
    · exact branch1_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch1_31_1 k a b c hk odd hd edge
    · exact branch1_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch1_32_1 k a b c hk odd hd edge
    · exact branch1_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert
