import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch6_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (a > 0)) : Reply k (layout 6 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b = a) ∧ (a ≤ c) ∧ (c ≤ (1 + b)) ∧ ((((-1) * k) + b + ((-1) * c)) ≤ (-3))) ∨ ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1)) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (b) (((-1) + a)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 6 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (a = 0)) : Reply k (layout 6 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch6_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (b > 0)) : Reply k (layout 6 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((((-1) * k) + b) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 23 (a) (((-1) + b)) (c)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (b = 0)) : Reply k (layout 6 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ ((a ≤ ((-2) + k)) ∨ ((a ≥ k) ∧ ((a + ((-1) * c)) ≤ ((-1) + k)) ∧ (((c + a) ≤ ((-1) + k)) ∨ (((1 + k + c + a) % 2) = 0))))) := by omega
  have hc := choices
  refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) ((1 + a))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (c > 0)) : Reply k (layout 6 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((¬ (a ≤ (-1))) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + c) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (c = 0)) : Reply k (layout 6 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch6_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (a > 0)) : Reply k (layout 6 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b = c) ∧ (a ≤ b) ∧ (k ≥ 3)) ∨ ((¬ (a ≤ (-1))) ∧ (c = a) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ (1 + c)) ∧ ((((-1) * k) + c + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 17 (b) (((-1) + a)) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 24 (c) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 7 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (a = 0)) : Reply k (layout 6 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch6_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 6 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((((-1) * k) + b) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (a) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 6 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

private theorem branch6_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (c > 0)) : Reply k (layout 6 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ (-1))) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  rcases choices with hc|hc
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 24 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 24 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch6_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 6 k a b c) (edge : (c = 0)) : Reply k (layout 6 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at hd
  exfalso; omega

theorem closed6 : RowClosed 6 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch6_10_1 k a b c hk odd hd edge
    · exact branch6_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch6_12_1 k a b c hk odd hd edge
    · exact branch6_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch6_13_1 k a b c hk odd hd edge
    · exact branch6_13_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch6_20_1 k a b c hk odd hd edge
    · exact branch6_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch6_21_1 k a b c hk odd hd edge
    · exact branch6_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch6_23_1 k a b c hk odd hd edge
    · exact branch6_23_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
