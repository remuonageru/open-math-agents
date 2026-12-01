import Q3Base


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch20_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (a > 0)) : Reply k (layout 20 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a)) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (a = 0)) : Reply k (layout 20 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch20_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (b > 0)) : Reply k (layout 20 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 17 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (b = 0)) : Reply k (layout 20 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a ≤ (1 + c)) ∧ (a ≤ k) ∧ (((a = k) ∧ (¬ (a ≤ c))) ∨ ((a = (1 + c)) ∧ (k ≤ ((-1) + a))) ∨ ((k ≥ (2 + c)) ∧ ((2 * a) ≥ (1 + c)) ∧ ((((1 + c) % 2) = 0) ∨ ((-1) ≥ c))))) ∨ ((¬ (a ≤ 0)) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ k) ∧ ((a = k) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-1)) ∧ ((((1 + c) % 2) = 0) ∨ ((-1) ≥ c))))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + a)) (c) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (((-1) + a)) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (c > 0)) : Reply k (layout 20 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ (¬ ((((-1) * b) + c) ≤ 1)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((b = 0) ∧ (a ≤ k) ∧ ((k ≤ ((-1) + c)) ∨ ((k ≥ (1 + c)) ∧ (¬ (k ≤ a)) ∧ (1 ≤ c) ∧ (((2 * a) ≤ ((-1) + c)) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ (((((-1) * k) + a) ≤ (-1)) ∨ (¬ ((((-1) * b) + c) ≤ 1)))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 8 (((-1) + a)) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (((-1) + c)) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 18 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (c = 0)) : Reply k (layout 20 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch20_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (a > 0)) : Reply k (layout 20 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (b ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((b = 0) ∧ (c ≤ a) ∧ (a ≤ (1 + k)) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ ((((1 + c) % 2) = 0) ∨ ((-3) ≥ c))) ∨ ((c = a) ∧ (k ≤ c)))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (((-1) + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (a = 0)) : Reply k (layout 20 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch20_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 20 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b = ((-1) + c)) ∧ (a ≤ (1 + b)) ∧ ((((-1) * k) + b + ((-1) * a)) ≤ (-3))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) ∨ ((¬ (a ≤ 1)) ∧ (a = c) ∧ (b ≤ ((-2) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ 0)) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 4 (b) (((-1) + a)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 20 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch20_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (b > 0)) : Reply k (layout 20 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ (-1)))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 14 (((-1) + a)) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch20_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 20 k a b c) (edge : (b = 0)) : Reply k (layout 20 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (c ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ ((((1 + c) % 2) = 0) ∨ (c ≥ (1 + (2 * a))))) ∨ ((c = k) ∧ (¬ (c ≤ a))))) ∨ ((¬ (k ≤ 0)) ∧ (k ≤ (1 + a)) ∧ (c ≤ a) ∧ (((c = a) ∧ (¬ (c ≤ a))) ∨ ((k = (1 + a)) ∧ (a ≤ ((-1) + k))))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + a)) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + k)) (a) (c) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,0,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed20 : RowClosed 20 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch20_10_1 k a b c hk odd hd edge
    · exact branch20_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch20_12_1 k a b c hk odd hd edge
    · exact branch20_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch20_13_1 k a b c hk odd hd edge
    · exact branch20_13_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch20_30_1 k a b c hk odd hd edge
    · exact branch20_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch20_31_1 k a b c hk odd hd edge
    · exact branch20_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch20_32_1 k a b c hk odd hd edge
    · exact branch20_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch21_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a > 0)) : Reply k (layout 21 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ (k ≥ 2)) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) := by omega
  rcases choices with hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (((-1) + a)) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a = 0)) : Reply k (layout 21 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (b > 0)) : Reply k (layout 21 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((b = 1) ∧ (c ≤ a) ∧ (a ≤ k)) ∨ ((¬ (b ≤ 1)) ∧ (b ≤ (2 + c)) ∧ (c ≤ a)) := by omega
  rcases choices with hc|hc
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (b = 0)) : Reply k (layout 21 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ (a ≤ ((-1) + k))) := by omega
  have hc := choices
  refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) (a)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (c > 0)) : Reply k (layout 21 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (c = 0)) : Reply k (layout 21 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a > 0)) : Reply k (layout 21 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ (1 + k)) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ (((-3) ≥ c) ∨ (((1 + c) % 2) = 0))) ∨ ((c = a) ∧ (k ≤ c)))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((¬ (b ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (((-1) + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a = 0)) : Reply k (layout 21 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 21 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b = ((-1) + c)) ∧ (a ≤ (1 + b)) ∧ ((((-1) * k) + b + ((-1) * a)) ≤ (-3))) ∨ ((¬ (a ≤ 1)) ∧ (a = c) ∧ (b ≤ ((-2) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ 0)) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 4 (b) (((-1) + a)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 21 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (c > 0)) : Reply k (layout 21 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((c = 1) ∧ (b ≤ a) ∧ (a ≤ k)) ∨ ((¬ (c ≤ 1)) ∧ (c ≤ (2 + b)) ∧ (b ≤ a)) ∨ ((¬ (c ≤ 1)) ∧ (b ≤ ((-2) + c)) ∧ (c ≤ (2 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ 0)) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (b) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,1,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-2) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (c = 0)) : Reply k (layout 21 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a > 0)) : Reply k (layout 21 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 4 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (a = 0)) : Reply k (layout 21 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 21 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,0,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 21 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  exfalso; omega

private theorem branch21_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (b > 0)) : Reply k (layout 21 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((b = 1) ∧ (c ≤ a) ∧ (a ≤ k)) ∨ ((¬ (b ≤ 1)) ∧ (b ≤ (2 + c)) ∧ (c ≤ a)) := by omega
  rcases choices with hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch21_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 21 k a b c) (edge : (b = 0)) : Reply k (layout 21 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ (a ≤ ((-1) + k))) := by omega
  have hc := choices
  refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) (a)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed21 : RowClosed 21 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) + a) - b) ≤ (-1)) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch21_10_1 k a b c hk odd hd edge
    · exact branch21_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch21_12_1 k a b c hk odd hd edge
    · exact branch21_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch21_13_1 k a b c hk odd hd edge
    · exact branch21_13_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch21_20_1 k a b c hk odd hd edge
    · exact branch21_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch21_21_1 k a b c hk odd hd edge
    · exact branch21_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch21_23_1 k a b c hk odd hd edge
    · exact branch21_23_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch21_30_1 k a b c hk odd hd edge
    · exact branch21_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch21_31_1 k a b c hk odd hd edge
    · exact branch21_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch21_32_1 k a b c hk odd hd edge
    · exact branch21_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch22_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (a > 0)) : Reply k (layout 22 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ (1 + k)) ∧ (((c = a) ∧ (k ≤ c)) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ (((-3) ≥ c) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (b ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0) ∧ ((((-1) * k) + b) ≤ (-2))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (((-1) + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (a = 0)) : Reply k (layout 22 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch22_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (b > 0)) : Reply k (layout 22 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ (-1)))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 14 (((-1) + a)) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (b = 0)) : Reply k (layout 22 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (c ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ ((((1 + c) % 2) = 0) ∨ (c ≥ (1 + (2 * a))))) ∨ ((c = k) ∧ (¬ (c ≤ a))))) ∨ ((¬ (k ≤ 0)) ∧ (k ≤ (1 + a)) ∧ (c ≤ a) ∧ (((k = (1 + a)) ∧ (a ≤ ((-1) + k))) ∨ ((c = a) ∧ (¬ (c ≤ a))))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + a)) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + k)) (a) (c) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,0,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (c > 0)) : Reply k (layout 22 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((c = 1) ∧ (b ≤ a) ∧ (a ≤ k)) ∨ ((¬ (c ≤ 1)) ∧ (c ≤ (2 + b)) ∧ (b ≤ a)) ∨ ((¬ (c ≤ 1)) ∧ (b ≤ ((-2) + c)) ∧ (c ≤ (2 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ 0)) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (b) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,1,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-2) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (c = 0)) : Reply k (layout 22 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch22_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (a > 0)) : Reply k (layout 22 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (((-1) + a)) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 24 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (a = 0)) : Reply k (layout 22 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch22_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 22 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ k) ∧ ((k ≤ ((-1) + a)) ∨ ((k ≥ (1 + a)) ∧ (¬ (k ≤ a)) ∧ (c ≥ 1) ∧ ((c ≤ (-1)) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ (-1)))) ∨ ((¬ (b ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((¬ ((((-1) * b) + a) ≤ 1)) ∨ ((((-1) * k) + a) ≤ (-1)))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (((-1) + a)) (c) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,0,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 14 (((-1) + a)) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 18 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 22 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch22_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (b > 0)) : Reply k (layout 22 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((b = 1) ∧ (k ≤ a) ∧ (c ≤ a) ∧ (((k = a) ∧ (a ≤ k)) ∨ ((c = a) ∧ (¬ (c ≤ a))))) ∨ ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (k) (a) (c) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,0,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch22_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 22 k a b c) (edge : (b = 0)) : Reply k (layout 22 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 1) ∧ (((-1) ≥ c) ∨ (((1 + c) % 2) = 0))) ∨ ((c = (1 + a)) ∧ (k ≤ ((-1) + c))))) ∨ ((¬ (k ≤ 0)) ∧ (k ≤ (1 + a)) ∧ (c ≤ a) ∧ (((k = (1 + a)) ∧ (a ≤ ((-1) + k))) ∨ ((c = a) ∧ (¬ (c ≤ a))))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + c)) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + k)) (a) (c) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,0,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed22 : RowClosed 22 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch22_10_1 k a b c hk odd hd edge
    · exact branch22_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch22_12_1 k a b c hk odd hd edge
    · exact branch22_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch22_13_1 k a b c hk odd hd edge
    · exact branch22_13_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch22_30_1 k a b c hk odd hd edge
    · exact branch22_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch22_31_1 k a b c hk odd hd edge
    · exact branch22_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch22_32_1 k a b c hk odd hd edge
    · exact branch22_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch23_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (a > 0)) : Reply k (layout 23 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 4 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (a = 0)) : Reply k (layout 23 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch23_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (b > 0)) : Reply k (layout 23 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((b = 1) ∧ (c ≤ a) ∧ (a ≤ k)) ∨ ((¬ (b ≤ 1)) ∧ (b ≤ (2 + c)) ∧ (c ≤ a)) := by omega
  rcases choices with hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (b = 0)) : Reply k (layout 23 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ (a ≤ ((-1) + k))) := by omega
  have hc := choices
  refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) (a)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (c > 0)) : Reply k (layout 23 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (c = 0)) : Reply k (layout 23 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch23_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (a > 0)) : Reply k (layout 23 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (((-1) + a)) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 24 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (a = 0)) : Reply k (layout 23 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch23_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 23 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ k) ∧ ((k ≤ ((-1) + a)) ∨ ((k ≥ (1 + a)) ∧ (¬ (k ≤ a)) ∧ (c ≥ 1) ∧ ((c ≤ (-1)) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (b ≤ 0)) ∧ (a = c) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ (((((-1) * k) + a) ≤ (-1)) ∨ (¬ ((((-1) * b) + a) ≤ 1)))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ (-1)))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (((-1) + a)) (c) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,0,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 18 (a) (((-1) + b)) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 14 (((-1) + a)) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 23 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch23_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (c > 0)) : Reply k (layout 23 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((¬ ((k + ((-1) * a) + c) ≤ 2)) ∨ ((((-1) * k) + a + c) ≤ 1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-2) * b) + ((-1) * c)) ≤ (-3)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 16 (((-1) + a)) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 12 (((-1) + a)) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch23_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 23 k a b c) (edge : (c = 0)) : Reply k (layout 23 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at hd
  exfalso; omega

theorem closed23 : RowClosed 23 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch23_10_1 k a b c hk odd hd edge
    · exact branch23_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch23_12_1 k a b c hk odd hd edge
    · exact branch23_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch23_13_1 k a b c hk odd hd edge
    · exact branch23_13_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch23_20_1 k a b c hk odd hd edge
    · exact branch23_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch23_21_1 k a b c hk odd hd edge
    · exact branch23_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch23_23_1 k a b c hk odd hd edge
    · exact branch23_23_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
