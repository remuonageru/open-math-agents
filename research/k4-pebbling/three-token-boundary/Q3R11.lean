import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch11_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 11 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((c = 0) ∧ (b ≤ a) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (b ≥ 0) ∧ (((b % 2) = 0) ∨ ((-2) ≥ b))) ∨ ((b = a) ∧ (k ≤ b)))) ∨ ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 11 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  exfalso; omega

private theorem branch11_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (b > 0)) : Reply k (layout 11 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((((-1) * k) + b) ≤ (-1))) := by omega
  have hc := choices
  refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 23 (a) (((-1) + b)) (c)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (b = 0)) : Reply k (layout 11 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (k ≤ 0)) ∧ (c ≤ a) ∧ ((a ≤ ((-2) + k)) ∨ ((a ≥ k) ∧ ((a + ((-1) * c)) ≤ ((-1) + k)) ∧ (((c + a) ≤ ((-1) + k)) ∨ (((1 + k + c + a) % 2) = 0))))) := by omega
  have hc := choices
  refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (((-1) + k)) (c) (a) ((1 + a))
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c > 0)) : Reply k (layout 11 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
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

private theorem branch11_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c = 0)) : Reply k (layout 11 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ a) ∧ (a ≤ k) ∧ ((k ≤ a) ∨ ((k ≥ (2 + a)) ∧ (¬ (k ≤ a)) ∧ (b ≥ 0) ∧ ((b ≤ 0) ∨ ((b % 2) = 0))))) := by omega
  have hc := choices
  refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (a) (b) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,0,1,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_10_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (a > 0)) : Reply k (layout 11 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ ((((-2) * b) + ((-1) * c)) ≤ (-2))) ∧ (¬ ((((-1) * a) + ((-2) * b)) ≤ (-3)))))) ∨ ((¬ (a ≤ 1)) ∧ (c = a) ∧ (b ≤ ((-2) + a)) ∧ (a ≤ (2 + c))) ∨ ((¬ (a ≤ (-1))) ∧ (c = b) ∧ (a ≤ c) ∧ ((((-1) * k) + c + ((-1) * a)) ≤ (-2))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 11 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨2,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (c) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (c) (((-1) + a)) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,1,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_10_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (a = 0)) : Reply k (layout 11 k a b c) 1 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((c = 0) ∧ (¬ (k ≤ b)) ∧ (¬ (a ≤ ((-1) + b)))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (b) (k) ((1 + a)) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,2,0,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_12_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (b > 0)) : Reply k (layout 11 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (c ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) ∨ ((b = 1) ∧ (c ≤ a) ∧ ((a ≤ ((-1) + k)) ∨ ((a ≥ (1 + k)) ∧ ((a + ((-1) * c)) ≤ k) ∧ (((c + a) ≤ k) ∨ (((k + c + a) % 2) = 0))))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (c) (a) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_12_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (b = 0)) : Reply k (layout 11 k a b c) 1 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ (((c = k) ∧ (¬ (c ≤ a))) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))) ∨ (k ≤ a))) := by omega
  have hc := choices
  refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (a) (a) (c) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,3,2]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_13_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c > 0)) : Reply k (layout 11 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_13_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c = 0)) : Reply k (layout 11 k a b c) 1 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ a) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (b ≥ 0) ∧ (((-2) ≥ b) ∨ ((b % 2) = 0))) ∨ ((b = a) ∧ (k ≤ b)))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (b) (a) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,1,0,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (a > 0)) : Reply k (layout 11 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((a = 1) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((a ≤ ((-1) + k)) ∨ ((a ≥ (1 + k)) ∧ (¬ (a ≤ ((-1) + c))) ∧ ((c + ((-1) * b)) ≤ k) ∧ (((b + c) ≤ k) ∨ (((k + b + c) % 2) = 0))))) ∨ ((¬ (a ≤ 1)) ∧ (c = a) ∧ (a ≤ (2 + b)) ∧ (b ≤ c)) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ 1)) ∧ (c = a) ∧ (b ≤ ((-2) + a)) ∧ (a ≤ (2 + c))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (b) (c) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,1,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 2 (c) (((-2) + a)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 12 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (c) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (a = 0)) : Reply k (layout 11 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ k) ∧ ((k ≤ a) ∨ ((k ≥ (2 + a)) ∧ (¬ (k ≤ c)) ∧ ((c + ((-1) * b)) ≤ a) ∧ (((b + c) ≤ a) ∨ (((a + b + c) % 2) = 0))))) := by omega
  have hc := choices
  refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoCol (a) (b) (c) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![3,0,1,2]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 11 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((b = 0) ∧ (c ≤ k) ∧ (((c = k) ∧ (¬ (c ≤ a))) ∨ (k ≤ a) ∨ ((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2)) ∧ ((((-1) * k) + b) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (a) (a) (c) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (a) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 11 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  exfalso; omega

private theorem branch11_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c > 0)) : Reply k (layout 11 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ ((((-1) * k) + b) ≤ (-2))) ∨ ((¬ (a ≤ (-1))) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + c) ≤ (-1))) := by omega
  rcases choices with hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 22 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 23 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch11_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 11 k a b c) (edge : (c = 0)) : Reply k (layout 11 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at hd
  have choices : ((b = 0) ∧ (¬ (k ≤ a))) := by omega
  have hc := choices
  refine ⟨1,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (a) ((1 + a)) (k) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

theorem closed11 : RowClosed 11 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2))))) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch11_01_1 k a b c hk odd hd edge
    · exact branch11_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch11_02_1 k a b c hk odd hd edge
    · exact branch11_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch11_03_1 k a b c hk odd hd edge
    · exact branch11_03_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch11_10_1 k a b c hk odd hd edge
    · exact branch11_10_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : b>0
    · exact branch11_12_1 k a b c hk odd hd edge
    · exact branch11_12_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch11_13_1 k a b c hk odd hd edge
    · exact branch11_13_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch11_20_1 k a b c hk odd hd edge
    · exact branch11_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch11_21_1 k a b c hk odd hd edge
    · exact branch11_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch11_23_1 k a b c hk odd hd edge
    · exact branch11_23_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · exact (ne rfl).elim

end PebbleThreeCert
