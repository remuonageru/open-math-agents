import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch8_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 8 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 17 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 8 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch8_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (b > 0)) : Reply k (layout 8 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (b = 0)) : Reply k (layout 8 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((c = a) ∧ (k ≤ c)) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ ((-2) ≥ c))))) := by omega
  have hc := choices
  refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (c) (a) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,1,3,0]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (c > 0)) : Reply k (layout 8 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((¬ ((((-1) * b) + c) ≤ 2)) ∨ ((((-1) * k) + a) ≤ (-1)))) := by omega
  have hc := choices
  refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 20 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (c = 0)) : Reply k (layout 8 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch8_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (a > 0)) : Reply k (layout 8 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) ∨ ((¬ (a ≤ 1)) ∧ (c = a) ∧ (b ≤ ((-2) + a)) ∧ (a ≤ (2 + c))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (c) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (a = 0)) : Reply k (layout 8 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch8_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 8 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((¬ ((((-1) * b) + a) ≤ 2)) ∨ ((((-1) * k) + a) ≤ (-1)))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 20 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 8 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch8_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (b > 0)) : Reply k (layout 8 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 1 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch8_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 8 k a b c) (edge : (b = 0)) : Reply k (layout 8 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((c = a) ∧ (k ≤ c)) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ ((-2) ≥ c))))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (c) (a) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,1,3,0]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed8 : RowClosed 8 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch8_01_1 k a b c hk odd hd edge
    · exact branch8_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch8_02_1 k a b c hk odd hd edge
    · exact branch8_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch8_03_1 k a b c hk odd hd edge
    · exact branch8_03_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch8_30_1 k a b c hk odd hd edge
    · exact branch8_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch8_31_1 k a b c hk odd hd edge
    · exact branch8_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch8_32_1 k a b c hk odd hd edge
    · exact branch8_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert
