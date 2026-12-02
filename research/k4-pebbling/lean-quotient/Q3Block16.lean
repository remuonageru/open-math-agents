import Q3Base


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch16_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 16 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  have choices : ((b = 0) ∧ (c ≤ k) ∧ ((k ≤ a) ∨ ((c = k) ∧ (¬ (c ≤ a))) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))))) ∨ ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ (-1))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((((-1) * k) + b) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((¬ ((k + ((-1) * a) + c) ≤ 1)) ∨ ((((-1) * k) + a + c) ≤ 0))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (a) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (a) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 16 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch16_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 16 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  exfalso; omega

private theorem branch16_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : (b > 0)) : Reply k (layout 16 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch16_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : (b = 0)) : Reply k (layout 16 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ (((c = k) ∧ (¬ (c ≤ a))) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))) ∨ (k ≤ a))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (k ≤ (1 + a)) ∧ (((k = (1 + a)) ∧ (¬ (k ≤ a))) ∨ ((c = (1 + a)) ∧ (a ≤ ((-2) + c))))) ∨ ((c = 0) ∧ (¬ (k ≤ a))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (a) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + c)) (a) (k) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,3,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.one (a) ((1 + a)) (k) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch16_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : (c > 0)) : Reply k (layout 16 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 25 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch16_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 16 k a b c) (edge : (c = 0)) : Reply k (layout 16 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at hd
  have choices : ((b = 0) ∧ (¬ (k ≤ a))) := by omega
  have hc := choices
  refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (a) ((1 + a)) (k) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed16 : RowClosed 16 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch16_01_1 k a b c hk odd hd edge
    · exact branch16_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch16_02_1 k a b c hk odd hd edge
    · exact branch16_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch16_03_1 k a b c hk odd hd edge
    · exact branch16_03_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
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

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch17_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : (a > 0)) : Reply k (layout 17 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a)) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch17_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : (a = 0)) : Reply k (layout 17 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  exfalso; omega

private theorem branch17_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 17 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a)) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,0,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch17_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 17 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  exfalso; omega

private theorem branch17_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : (b > 0)) : Reply k (layout 17 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + ((-1) * b) + c) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 17 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch17_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 17 k a b c) (edge : (b = 0)) : Reply k (layout 17 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a ≤ (1 + c)) ∧ (a ≤ k) ∧ (((a = k) ∧ (¬ (a ≤ c))) ∨ ((a = (1 + c)) ∧ (k ≤ ((-1) + a))) ∨ ((k ≥ (2 + c)) ∧ ((2 * a) ≥ (1 + c)) ∧ (((-1) ≥ c) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (a ≤ 0)) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ k) ∧ ((a = k) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-1)) ∧ (((-1) ≥ c) ∨ (((1 + c) % 2) = 0))))) := by omega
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

theorem closed17 : RowClosed 17 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ ((((-k) - b) + c) ≤ (-2)) at H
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
    · exact branch17_30_1 k a b c hk odd hd edge
    · exact branch17_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch17_31_1 k a b c hk odd hd edge
    · exact branch17_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch17_32_1 k a b c hk odd hd edge
    · exact branch17_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch18_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (a > 0)) : Reply k (layout 18 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a)) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch18_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (a = 0)) : Reply k (layout 18 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch18_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 18 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a)) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (((-1) + a)) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,0,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch18_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 18 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch18_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (c > 0)) : Reply k (layout 18 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ (¬ ((((-1) * b) + c) ≤ 1)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((b = 0) ∧ (a ≤ k) ∧ ((k ≤ ((-1) + c)) ∨ ((k ≥ (1 + c)) ∧ (¬ (k ≤ a)) ∧ (1 ≤ c) ∧ (((2 * a) ≤ ((-1) + c)) ∨ (((1 + c) % 2) = 0))))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((¬ ((((-1) * b) + c) ≤ 1)) ∨ ((((-1) * k) + a) ≤ (-1)))) := by omega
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

private theorem branch18_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (c = 0)) : Reply k (layout 18 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch18_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (a > 0)) : Reply k (layout 18 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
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

private theorem branch18_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (a = 0)) : Reply k (layout 18 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch18_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 18 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ (k ≥ 2)) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ 0)) := by omega
  rcases choices with hc|hc
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (((-1) + a)) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch18_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 18 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  exfalso; omega

private theorem branch18_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (b > 0)) : Reply k (layout 18 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (b ≤ 1)) ∧ (b ≤ (2 + c)) ∧ (c ≤ a)) ∨ ((b = 1) ∧ (c ≤ a) ∧ (a ≤ k)) := by omega
  rcases choices with hc|hc
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-2) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch18_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 18 k a b c) (edge : (b = 0)) : Reply k (layout 18 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ (a ≤ ((-1) + k))) := by omega
  have hc := choices
  refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) (a)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed18 : RowClosed 18 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1)))) at H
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
    · exact branch18_20_1 k a b c hk odd hd edge
    · exact branch18_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch18_21_1 k a b c hk odd hd edge
    · exact branch18_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch18_23_1 k a b c hk odd hd edge
    · exact branch18_23_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch18_30_1 k a b c hk odd hd edge
    · exact branch18_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch18_31_1 k a b c hk odd hd edge
    · exact branch18_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch18_32_1 k a b c hk odd hd edge
    · exact branch18_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch19_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : (a > 0)) : Reply k (layout 19 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) ∨ ((b = 0) ∧ (c ≤ ((-1) + a)) ∧ ((a ≤ k) ∨ ((a ≥ (2 + k)) ∧ ((a + ((-1) * c)) ≤ (1 + k)) ∧ (((c + a) ≤ (1 + k)) ∨ (((1 + k + c + a) % 2) = 0))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (((-1) + a)) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (((-1) + a)) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch19_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : (a = 0)) : Reply k (layout 19 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  exfalso; omega

private theorem branch19_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : ((a + 0) > 0)) : Reply k (layout 19 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) ∨ ((b = 0) ∧ (c ≤ ((-1) + a)) ∧ ((a ≤ k) ∨ ((a ≥ (2 + k)) ∧ ((a + ((-1) * c)) ≤ (1 + k)) ∧ (((c + a) ≤ (1 + k)) ∨ (((1 + k + c + a) % 2) = 0))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (((-1) + a)) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (((-1) + a)) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,2,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch19_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : ((a + 0) = 0)) : Reply k (layout 19 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  exfalso; omega

private theorem branch19_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : (c > 0)) : Reply k (layout 19 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  have choices : ((b = 0) ∧ (c ≤ (1 + a)) ∧ (a ≤ k)) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (((-1) + c)) (a) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 19 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch19_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 19 k a b c) (edge : (c = 0)) : Reply k (layout 19 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at hd
  exfalso; omega

theorem closed19 : RowClosed 19 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+0≤k ∧ (0+b+c)%2=1 ∧ True at H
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
    · exact branch19_20_1 k a b c hk odd hd edge
    · exact branch19_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 0)>0
    · exact branch19_21_1 k a b c hk odd hd edge
    · exact branch19_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch19_23_1 k a b c hk odd hd edge
    · exact branch19_23_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
