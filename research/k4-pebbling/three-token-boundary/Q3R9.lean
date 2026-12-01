import Q3Base

namespace PebbleThreeCert
open PebbleH4
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem branch9_01_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 9 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((a = 0) ∧ (b ≤ c) ∧ (a ≤ k) ∧ (((a = k) ∧ (¬ (a ≤ c))) ∨ ((b = c) ∧ (k ≤ b)) ∨ ((k ≥ (2 + c)) ∧ (a ≥ (c + ((-1) * b))) ∧ ((a ≥ (2 + b + c)) ∨ (((a + b + c) % 2) = 0))))) ∨ ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ (a ≤ 0)) ∧ (a = b) ∧ (a ≤ (1 + c)) ∧ (c ≤ a) ∧ (k ≥ 2)) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (c) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,2,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + a)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,0,1,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨1,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_01_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 9 k a b c) 0 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  exfalso; omega

private theorem branch9_02_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (b > 0)) : Reply k (layout 9 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) := by omega
  have hc := choices
  refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.row 21 (a) (((-1) + b)) (c)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_02_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (b = 0)) : Reply k (layout 9 k a b c) 0 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ ((-2) ≥ c))) ∨ ((c = a) ∧ (k ≤ c)))) ∨ ((¬ (a ≤ 0)) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-2)) ∧ ((0 ≥ c) ∨ ((c % 2) = 0))))) ∨ ((¬ (a ≤ 0)) ∧ (a ≤ (1 + c)) ∧ (a ≤ ((-1) + k)) ∧ (((a = ((-1) + k)) ∧ (¬ (a ≤ ((-1) + c)))) ∨ ((a = (1 + c)) ∧ (k ≤ ((-1) + a))) ∨ ((k ≥ (2 + c)) ∧ ((2 * a) ≥ c) ∧ ((0 ≥ c) ∨ ((c % 2) = 0))))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨2,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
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

private theorem branch9_03_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (c > 0)) : Reply k (layout 9 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (c ≤ 1)) ∧ (b ≤ ((-2) + c)) ∧ (c ≤ (2 + a))) ∨ ((¬ (a ≤ (-1))) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) := by omega
  rcases choices with hc|hc
  · refine ⟨2,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (a) (b) (((-2) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_03_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (c = 0)) : Reply k (layout 9 k a b c) 0 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ a) ∧ (a ≤ k) ∧ (((b = a) ∧ (k ≤ b)) ∨ ((k ≥ (2 + a)) ∧ (b ≥ 0) ∧ (((b % 2) = 0) ∨ ((-2) ≥ b))))) := by omega
  have hc := choices
  refine ⟨3,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.twoSplit (b) (a) (a) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![2,1,0,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_20_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (a > 0)) : Reply k (layout 9 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ ((((-2) * b) + ((-1) * c)) ≤ (-2))) ∧ (¬ ((((-1) * a) + ((-2) * b)) ≤ (-3)))))) ∨ ((¬ (a ≤ (-1))) ∧ (b = c) ∧ (a ≤ b) ∧ ((((-1) * k) + b + ((-1) * a)) ≤ (-2))) ∨ ((¬ (a ≤ 1)) ∧ (c = a) ∧ (b ≤ ((-2) + a)) ∧ (a ≤ (2 + c))) ∨ ((b = 0) ∧ (c ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((c = ((-1) + a)) ∧ (k ≤ c)) ∨ ((k ≥ (1 + a)) ∧ (c ≥ (-2)) ∧ ((0 ≥ c) ∨ ((c % 2) = 0))))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 10 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (b) (((-1) + a)) (a)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,0,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (c) (b) (((-2) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,1,2,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_20_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (a = 0)) : Reply k (layout 9 k a b c) 2 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((b = 0) ∧ (¬ (k ≤ c)) ∧ (¬ (a ≤ ((-1) + c)))) := by omega
  have hc := choices
  refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (c) (k) ((1 + a)) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,2,3,0]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_21_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 9 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((b = 0) ∧ (c ≤ a) ∧ (a ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((-2) ≥ c) ∨ ((c % 2) = 0))) ∨ ((c = a) ∧ (k ≤ c)))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ (1 + c)) ∧ (c ≤ a) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-2))) ∨ ((¬ (a ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ (¬ ((((-1) * b) + c) ≤ 0))) ∨ ((¬ (a ≤ 0)) ∧ (a = c) ∧ (b ≤ ((-1) + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1)) ∧ (((((-1) * k) + a) ≤ (-1)) ∨ (¬ ((((-1) * b) + a) ≤ 2)))) := by omega
  rcases choices with hc|hc|hc|hc
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (c) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + b)) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,0,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 15 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 20 (a) (b) (((-1) + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,3,2,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_21_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 9 k a b c) 2 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  exfalso; omega

private theorem branch9_23_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (c > 0)) : Reply k (layout 9 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (c ≤ 1)) ∧ (b ≤ ((-2) + c)) ∧ (c ≤ (2 + a))) ∨ ((¬ (b ≤ 0)) ∧ (b ≤ c) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-3))) ∨ ((c = 1) ∧ (b ≤ a) ∧ ((a ≤ ((-1) + k)) ∨ ((a ≥ (1 + k)) ∧ ((a + ((-1) * b)) ≤ k) ∧ (((b + a) ≤ k) ∨ (((k + b + a) % 2) = 0))))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 0 (a) (b) (((-2) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 9 (a) (((-1) + b)) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoCol (k) (b) (a) ((1 + a))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,3,1,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_23_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (c = 0)) : Reply k (layout 9 k a b c) 2 3 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((b = 0) ∧ (¬ (k ≤ a))) := by omega
  have hc := choices
  refine ⟨3,2,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (a) ((1 + a)) (k) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![0,1,2,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_30_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (a > 0)) : Reply k (layout 9 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ 1)) ∧ (c = a) ∧ (b ≤ ((-2) + a)) ∧ (a ≤ (2 + c))) ∨ ((¬ (a ≤ (-1))) ∧ (c = b) ∧ (a ≤ c) ∧ ((((-1) * k) + c + ((-1) * a)) ≤ (-2))) ∨ ((¬ (a ≤ (-1))) ∧ (b ≤ c) ∧ (c ≤ ((-1) + a)) ∧ ((((((-2) * b) + ((-1) * c)) ≤ (-2)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) ∨ ((¬ ((((-2) * b) + ((-1) * c)) ≤ (-2))) ∧ (¬ ((((-1) * a) + ((-2) * b)) ≤ (-3)))))) ∨ ((c = 0) ∧ (b ≤ ((-1) + a)) ∧ (a ≤ ((-1) + k)) ∧ ((a = ((-1) + k)) ∨ ((b = ((-1) + a)) ∧ (k ≤ b)) ∨ ((k ≥ (1 + a)) ∧ (b ≥ (-2)) ∧ ((0 ≥ b) ∨ ((b % 2) = 0))))) := by omega
  rcases choices with hc|hc|hc|hc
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
  · refine ⟨0,1,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 11 (((-1) + a)) (b) (c)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (((-1) + a)) ((1 + a)) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_30_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (a = 0)) : Reply k (layout 9 k a b c) 3 0 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((c = 0) ∧ (¬ (k ≤ b)) ∧ (¬ (a ≤ ((-1) + b)))) := by omega
  have hc := choices
  refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
  apply Landing.one (b) (k) ((1 + a)) (k)
  · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
  · let e : Fin 4 → Fin 4 := ![1,2,0,3]
    refine ⟨Equiv.ofBijective e (by decide),?_⟩
    funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_31_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) > 0)) : Reply k (layout 9 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((c = 0) ∧ (b ≤ a) ∧ (a ≤ k) ∧ (((b = a) ∧ (k ≤ b)) ∨ ((k ≥ (2 + a)) ∧ (b ≥ 0) ∧ (((b % 2) = 0) ∨ ((-2) ≥ b))))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + b)) ∧ (b ≤ a) ∧ ((((-1) * k) + a + ((-1) * c)) ≤ (-2))) ∨ ((¬ (c ≤ 0)) ∧ (b ≤ ((-1) + c)) ∧ (c ≤ (1 + a)) ∧ ((((-1) * k) + a + ((-1) * b)) ≤ (-1))) := by omega
  rcases choices with hc|hc|hc
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.twoSplit (b) (a) (a) (k)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,1,0,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (((-1) + c)) (b)
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,3,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega
  · refine ⟨0,3,by decide,by simp [zmove,layout] <;> omega,?_⟩
    apply Landing.row 21 (a) (b) (((-1) + c))
    · simp [Domain,delta,rowRule,Bounds,ExactTwo.C,ExactTwo.S] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [zmove,layout,e] <;> omega

private theorem branch9_31_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : ((a + 1) = 0)) : Reply k (layout 9 k a b c) 3 1 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  exfalso; omega

private theorem branch9_32_1 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (b > 0)) : Reply k (layout 9 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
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

private theorem branch9_32_0 (k a b c : ℤ) (hk : 5≤k) (odd : k%2=1)
    (hd : Domain 9 k a b c) (edge : (b = 0)) : Reply k (layout 9 k a b c) 3 2 := by
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at hd
  have choices : ((¬ (a ≤ (-1))) ∧ (c ≤ k) ∧ (((k ≥ (2 + a)) ∧ (c ≥ 0) ∧ (((c % 2) = 0) ∨ (c ≥ (2 + (2 * a))))) ∨ ((c = k) ∧ (¬ (c ≤ a))) ∨ (k ≤ a))) ∨ ((¬ (c ≤ 0)) ∧ (c ≤ (1 + a)) ∧ (k ≤ (1 + a)) ∧ (((c = (1 + a)) ∧ (a ≤ ((-2) + c))) ∨ ((k = (1 + a)) ∧ (¬ (k ≤ a))))) := by omega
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

theorem closed9 : RowClosed 9 := by
  intro k a b c hk odd hd i j ne legal
  have H := hd
  change 0≤b ∧ b≤c ∧ c≤a ∧ a+1≤k ∧ (1+b+c)%2=1 ∧ ((((-k) + a) - c) ≤ (-2)) at H
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases edge : (a + 1)>0
    · exact branch9_01_1 k a b c hk odd hd edge
    · exact branch9_01_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch9_02_1 k a b c hk odd hd edge
    · exact branch9_02_0 k a b c hk odd hd (by omega)
  · by_cases edge : c>0
    · exact branch9_03_1 k a b c hk odd hd edge
    · exact branch9_03_0 k a b c hk odd hd (by omega)
  · simp [layout] at legal; omega
  · exact (ne rfl).elim
  · simp [layout] at legal; omega
  · simp [layout] at legal; omega
  · by_cases edge : a>0
    · exact branch9_20_1 k a b c hk odd hd edge
    · exact branch9_20_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch9_21_1 k a b c hk odd hd edge
    · exact branch9_21_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim
  · by_cases edge : c>0
    · exact branch9_23_1 k a b c hk odd hd edge
    · exact branch9_23_0 k a b c hk odd hd (by omega)
  · by_cases edge : a>0
    · exact branch9_30_1 k a b c hk odd hd edge
    · exact branch9_30_0 k a b c hk odd hd (by omega)
  · by_cases edge : (a + 1)>0
    · exact branch9_31_1 k a b c hk odd hd edge
    · exact branch9_31_0 k a b c hk odd hd (by omega)
  · by_cases edge : b>0
    · exact branch9_32_1 k a b c hk odd hd edge
    · exact branch9_32_0 k a b c hk odd hd (by omega)
  · exact (ne rfl).elim

end PebbleThreeCert
