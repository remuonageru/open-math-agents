import Q3R12


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch13_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 13 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ (((((-1) * k) + a) ≤ (-1)) ∨ (¬ ((((-1) * b) + a) ≤ 2)))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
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

private theorem branch13_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 13 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch13_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (b > 0)) : Reply k (layout 13 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 1 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (b = 0)) : Reply k (layout 13 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((c = a) ∧ (k ≤ c)) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((-2) ≥ c) ∨ ((c % 2) = 0))))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (c) (a) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,1,3,0]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (c > 0)) : Reply k (layout 13 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 1)) ∧ (b ≤ ((-2) + c)) ∧ (c ≤ (2 + a))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 0 (a) (b) (((-2) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (c = 0)) : Reply k (layout 13 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch13_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (a > 0)) : Reply k (layout 13 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1)) ∧ (((((-1) * k) + c) ≤ (-1)) ∨ (¬ ((((-1) * b) + a) ≤ 2)))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 20 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (a = 0)) : Reply k (layout 13 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch13_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 13 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 13 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch13_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (b > 0)) : Reply k (layout 13 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch13_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 13 k a b c) (edge : (b = 0)) : Reply k (layout 13 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ ((k ≤ a) ∨ ((c = k) ∧ (¬ (c ≤ a))) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (a) (a) (c) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,3,2]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed13 : RowClosed 13 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch13_01_1 k a b c hk odd hd edge
    · exact branch13_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch13_02_1 k a b c hk odd hd edge
    · exact branch13_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch13_03_1 k a b c hk odd hd edge
    · exact branch13_03_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch13_30_1 k a b c hk odd hd edge
    · exact branch13_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch13_31_1 k a b c hk odd hd edge
    · exact branch13_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch13_32_1 k a b c hk odd hd edge
    · exact branch13_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert


namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch14_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 14 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 21 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 14 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch14_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (b > 0)) : Reply k (layout 14 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  have hc := choices
  refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (b = 0)) : Reply k (layout 14 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ (((c = k) ∧ (¬ (c ≤ a))) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))) ∨ (k ≤ a))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (k ≤ (1 + a)) ∧ (((k = (1 + a)) ∧ (¬ (k ≤ a))) ∨ ((c = (1 + a)) ∧ (a ≤ ((-2) + c))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (a) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + c)) (a) (k) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,3,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (c > 0)) : Reply k (layout 14 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 21 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (c = 0)) : Reply k (layout 14 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch14_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (a > 0)) : Reply k (layout 14 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1)) ∧ (((((-1) * k) + c) ≤ (-1)) ∨ (¬ ((((-1) * b) + a) ≤ 2)))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 20 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (a = 0)) : Reply k (layout 14 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch14_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 14 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 14 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch14_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (c > 0)) : Reply k (layout 14 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 25 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch14_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 14 k a b c) (edge : (c = 0)) : Reply k (layout 14 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

theorem closed14 : RowClosed 14 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch14_01_1 k a b c hk odd hd edge
    · exact branch14_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch14_02_1 k a b c hk odd hd edge
    · exact branch14_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch14_03_1 k a b c hk odd hd edge
    · exact branch14_03_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch14_20_1 k a b c hk odd hd edge
    · exact branch14_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch14_21_1 k a b c hk odd hd edge
    · exact branch14_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch14_23_1 k a b c hk odd hd edge
    · exact branch14_23_0 k a b c hk odd hd (by omega)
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

private theorem branch15_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 15 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + ((-1) * b) + a) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 15 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch15_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (b > 0)) : Reply k (layout 15 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  have hc := choices
  refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (b = 0)) : Reply k (layout 15 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (c ≤ (2 + a)) ∧ (a ≤ k) ∧ (((c = (2 + a)) ∧ (k ≤ ((-1) + c))) ∨ ((k ≥ (3 + a)) ∧ (c ≥ 2) ∧ (((-2) ≥ c) ∨ ((c % 2) = 0))))) ∨ ((¬ (k ≤ 0)) ∧ (k ≤ (2 + a)) ∧ (c ≤ a) ∧ (((k = (2 + a)) ∧ (a ≤ ((-1) + k))) ∨ ((c = a) ∧ (¬ (c ≤ (1 + a)))))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (k ≤ (1 + a)) ∧ (((c = (1 + a)) ∧ (a ≤ ((-2) + c))) ∨ ((k = (1 + a)) ∧ (¬ (k ≤ a))))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + c)) ((1 + a)) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + k)) ((1 + a)) (c) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,0,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (((-1) + c)) (a) (k) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,3,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (c > 0)) : Reply k (layout 15 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((((-1) * k) + b) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 22 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (c = 0)) : Reply k (layout 15 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch15_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (a > 0)) : Reply k (layout 15 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1)) ∧ ((¬ ((((-1) * b) + a) ≤ 2)) ∨ ((((-1) * k) + c) ≤ (-1)))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 20 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (a = 0)) : Reply k (layout 15 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

private theorem branch15_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (b > 0)) : Reply k (layout 15 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (b = 0)) : Reply k (layout 15 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))) ∨ ((c = k) ∧ (¬ (c ≤ a))) ∨ (k ≤ a))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (k ≤ (1 + a)) ∧ (((k = (1 + a)) ∧ (¬ (k ≤ a))) ∨ ((c = (1 + a)) ∧ (a ≤ ((-2) + c))))) := by omega
  rcases choices with hc|hc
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

private theorem branch15_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (c > 0)) : Reply k (layout 15 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 25 (a) (b) (((-1) + c))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch15_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 15 k a b c) (edge : (c = 0)) : Reply k (layout 15 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at hd
  exfalso; omega

theorem closed15 : RowClosed 15 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (¬ (((-b) + c) ≤ 0)) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch15_01_1 k a b c hk odd hd edge
    · exact branch15_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch15_02_1 k a b c hk odd hd edge
    · exact branch15_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch15_03_1 k a b c hk odd hd edge
    · exact branch15_03_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch15_10_1 k a b c hk odd hd edge
    · exact branch15_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch15_12_1 k a b c hk odd hd edge
    · exact branch15_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch15_13_1 k a b c hk odd hd edge
    · exact branch15_13_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
