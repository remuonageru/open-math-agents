import OMAStatements.S_oeis_a347637
import Mathlib

/-!
The exact normal-play outcome for all four-pile positions containing two tokens
of size k+1, for every k≥1. The single-token boundary is credited to the agent
of Left to Solve note #835012. The two-token classification is by @remuonageru.
The scalar certificates choose case splits. Every arithmetic fact and the
full recurrence at integer parameters are proved in the Lean kernel.
-/
namespace PebblingLift
open OMA.S_oeis_a347637

theorem move_total (k : ℕ) (c : Position) (i j : Fin 4)
    (ij : i ≠ j) (enough : k+1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  fin_cases i <;> fin_cases j <;> simp_all [move, Fin.sum_univ_four] <;> omega

theorem winning_move (k : ℕ) (c : Position) :
    nextWins k c = true ↔ ∃ i j : Fin 4, i ≠ j ∧ k+1 ≤ c i ∧
      nextWins k (move k c i j) = false := by
  unfold nextWins
  generalize total : (∑ i,c i) = n
  cases n with
  | zero =>
    simp only [winsWithFuel,Bool.false_eq_true,false_iff,not_exists]
    intro i j ⟨_,h,_⟩
    have small : c i ≤ ∑ i,c i := Finset.single_le_sum (fun v _ => Nat.zero_le (c v)) (Finset.mem_univ i)
    omega
  | succ n =>
    simp only [winsWithFuel,List.any_eq_true,List.mem_finRange,
      true_and,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨i,j,⟨ij,h⟩,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,ij,h,eq.symm ▸ win⟩
    · rintro ⟨i,j,ij,h,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,⟨ij,h⟩,eq ▸ win⟩
end PebblingLift

namespace PebbleDP
open OMA.S_oeis_a347637

theorem move_perm (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    move k (p ∘ e) i j = move k p (e i) (e j) ∘ e := by
  funext v
  simp [move, Function.comp_apply]

theorem winFuel_perm (k fuel : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) :
    winsWithFuel k fuel (p ∘ e) = winsWithFuel k fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [winsWithFuel,List.any_eq_true,List.mem_finRange,true_and,
      Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',move_perm,ih,Function.comp_apply]
    constructor
    · rintro ⟨i,j,⟨ne,h⟩,w⟩
      exact ⟨e i,e j,⟨e.injective.ne ne,h⟩,w⟩
    · rintro ⟨i,j,⟨ne,h⟩,w⟩
      exact ⟨e.symm i,e.symm j,⟨e.symm.injective.ne ne,by simpa using h⟩,by simpa using w⟩

theorem total_perm (p : Position) (e : Equiv.Perm (Fin 4)) :
    (∑ i, (p ∘ e) i) = ∑ i,p i := Equiv.sum_comp e p

theorem nextWins_perm (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) :
    nextWins k (p ∘ e) = nextWins k p := by
  unfold nextWins
  rw [total_perm,winFuel_perm]


end PebbleDP

/-! The one-token criterion is also described in Left to Solve note 835012.
A legal move to a nonempty residual heap shifts the single token and
decreases that residual by one. The minimum-residual criterion follows
by returning it to the original donor. -/

namespace PebblingLift
open OMA.S_oeis_a347637 Finset

private theorem all_small (k : ℕ) (c : Position) (small : ∀ v,c v≤k) :
    nextWins k c=false := by
  apply Bool.eq_false_iff.mpr
  intro win
  obtain ⟨i,_,_,enough,_⟩ := (winning_move k c).mp win
  have := small i
  omega

theorem one_token_of_smallest (k : ℕ) (c : Position) (i : Fin 4)
    (rich : k+1≤c i) (small : ∀ v,v≠i → c v≤k)
    (least : ∀ v,v≠i → c i-(k+1)<c v) : nextWins k c=false := by
  suffices by_total : ∀ n : ℕ, ∀ b : Position, (∑ v,b v)=n → k+1≤b i →
      (∀ v,v≠i → b v≤k) → (∀ v,v≠i → b i-(k+1)<b v) → nextWins k b=false by
    exact by_total _ c rfl rich small least
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b total hi others smaller
    apply Bool.eq_false_iff.mpr
    intro wins
    obtain ⟨u,j,uj,hu,childLoses⟩ := (winning_move k b).mp wins
    have ui : u=i := by
      by_contra h
      have := others u h
      omega
    subst u
    let d := move k b i j
    let e := move k d j i
    have dj : d j=b j+k := by simp [d,move,Ne.symm uj]
    have li := smaller j (Ne.symm uj)
    have hj : k+1≤d j := by omega
    have ei : e i=b i-1 := by simp [e,d,move,uj]; omega
    have ej : e j=b j-1 := by simp [e,dj,move]; omega
    have es (v : Fin 4) (vi : v≠i) : e v≤k := by
      by_cases vj : v=j
      · subst v; rw [ej]; have := others j vi; omega
      simpa [e,d,move,vi,vj] using others v vi
    have lost : nextWins k e=false := by
      by_cases cap : e i≤k
      · apply all_small k e; intro v; by_cases v_i : v=i
        · simpa [v_i] using cap
        · exact es v v_i
      have s₁ := move_total k b i j uj hi
      have s₂ := move_total k d j i (Ne.symm uj) hj
      change (∑ v,d v)+1=∑ v,b v at s₁
      change (∑ v,e v)+1=∑ v,d v at s₂
      apply ih _ (show (∑ v,e v)<n by omega) e rfl (by omega) es
      intro v vi
      have h := smaller v vi
      rw [ei]
      by_cases vj : v=j
      · subst v; rw [ej]; omega
      have ev : e v=b v := by simp [e,d,move,vi,vj]
      rw [ev]; omega
    have childWins := (winning_move k d).mpr ⟨j,i,Ne.symm uj,hj,lost⟩
    change nextWins k d=false at childLoses
    simp_all

theorem one_token_iff (k : ℕ) (c : Position) (i : Fin 4)
    (rich : k+1≤c i) (one : c i<2*(k+1)) (small : ∀ v,v≠i → c v≤k) :
    nextWins k c=false ↔ ∀ v,v≠i → c i-(k+1)<c v := by
  refine ⟨?_,one_token_of_smallest k c i rich small⟩
  intro lose
  by_contra! fail
  obtain ⟨x,xi,hx⟩ := fail
  let W := univ.erase i
  have xm : x∈W := by simp [W,xi]
  obtain ⟨j,jm,minj⟩ := exists_min_image W c ⟨x,xm⟩
  have ji : j≠i := (mem_erase.mp jm).1
  have lj : c j≤c i-(k+1) := (minj x xm).trans hx
  let d := move k c i j
  have di : d i=c i-(k+1) := by simp [d,move]
  have dj : d j=c j+k := by simp [d,move,ji]
  have ds (v : Fin 4) (vj : v≠j) : d v≤k := by
    by_cases vi : v=i
    · subst v; rw [di]; omega
    simpa [d,move,vi,vj] using small v vi
  have dl : nextWins k d=false := by
    by_cases z : c j=0
    · apply all_small k d; intro v; by_cases vj : v=j
      · subst v; omega
      · exact ds v vj
    apply one_token_of_smallest k d j (by omega) ds
    intro v vj
    by_cases vi : v=i
    · subst v; omega
    have mv : v ∈ W := by simp [W,vi]
    have vv : d v=c v := by simp [d,move,vi,vj]
    have := minj v mv
    omega
  have wins := (winning_move k c).mpr ⟨i,j,Ne.symm ji,rich,dl⟩
  simp_all


end PebblingLift

namespace ExactTwo

/-- The passive residuals satisfy `a≤b≤d`. -/
def C (x a b d : ℤ) : Prop :=
  d≤x ∨ (x+2≤d ∧ b<d ∧ b-a≤x ∧ (a+b≤x ∨ (x+a+b)%2=0))

/-- The active residuals satisfy `x≤y` and the passive residuals `a≤b`. -/
def S (x y a b : ℤ) : Prop :=
  (a=b ∧ y<a) ∨ (x=y ∧ b≤x) ∨
    (y+2≤b ∧ y-x≤a ∧ ((a+x+y)%2=0 ∨ x+y+2≤a))

def SI (x y a b : ℤ) : Prop := S (min x y) (max x y) (min a b) (max a b)

/-- Insert the first argument `p` in an ordered pair `a≤b`. -/
def CI (x p a b : ℤ) : Prop :=
  if p≤a then C x p a b else if p≤b then C x a p b else C x a b p

def Solo (x a b d : ℤ) : Prop := x<a ∧ x<b ∧ x<d

def toPassive (k active landing p q : ℤ) : Prop :=
  if 0<landing then SI active (landing-1) p q else Solo active k p q

def toActive (x y a b : ℤ) : Prop := 0<y ∧ CI (y-1) x a b

def CW (k x a b d : ℤ) : Prop :=
  toPassive k x a b d ∨ toPassive k x b a d ∨ toPassive k x d a b

def SW (k x y a b : ℤ) : Prop :=
  toActive x y a b ∨ toPassive k y a x b ∨ toPassive k y b x a ∨
  toActive y x a b ∨ toPassive k x a y b ∨ toPassive k x b y a

end ExactTwo

namespace ExactTwo
set_option maxHeartbeats 300000 in
theorem Cleaf0 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : (a = d)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (a ≤ b) = True := eq_true (by omega)
  have t2 : (a ≤ d) = True := eq_true (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (b ≤ d) = True := eq_true (by omega)
  have t5 : (d > 0) = True := eq_true (by omega)
  have t6 : (d ≤ x) = True := eq_true (by omega)
  have t7 : (x < a) = False := eq_false (by omega)
  have t8 : (x < b) = False := eq_false (by omega)
  have t9 : ((a - 1) = x) = False := eq_false (by omega)
  have t10 : ((b - 1) = x) = False := eq_false (by omega)
  have t11 : ((d - 1) = x) = False := eq_false (by omega)
  have t12 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t13 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t14 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf1 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : (a = d)) (b3 : ¬(d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b < d) = False := eq_false (by omega)
  have t2 : (b = d) = True := eq_true (by omega)
  have t3 : (b ≤ d) = True := eq_true (by omega)
  have t4 : (d ≤ x) = False := eq_false (by omega)
  have t5 : ((a - 1) < b) = True := eq_true (by omega)
  have t6 : (x ≤ (a - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf2 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = d) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (a ≤ b) = True := eq_true (by omega)
  have t3 : (a ≤ d) = True := eq_true (by omega)
  have t4 : (b = d) = False := eq_false (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ d) = True := eq_true (by omega)
  have t7 : (d > 0) = True := eq_true (by omega)
  have t8 : (d ≤ x) = True := eq_true (by omega)
  have t9 : (x < a) = False := eq_false (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - 1) = x) = False := eq_false (by omega)
  have t12 : ((d - 1) = x) = False := eq_false (by omega)
  have t13 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf3 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ((a + b) ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = d) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (a ≤ b) = True := eq_true (by omega)
  have t3 : (a ≤ d) = True := eq_true (by omega)
  have t4 : (b < d) = True := eq_true (by omega)
  have t5 : (b = d) = False := eq_false (by omega)
  have t6 : (b > 0) = True := eq_true (by omega)
  have t7 : (b ≤ d) = True := eq_true (by omega)
  have t8 : (d > 0) = True := eq_true (by omega)
  have t9 : ((a + b) ≤ x) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - 1) = x) = False := eq_false (by omega)
  have t12 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t13 : ((d - 1) < a) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t15 : (x = (d - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t19 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : ((x - (a - 1)) ≤ b) = False := eq_false (by omega)
  have t21 : ((x - (b - 1)) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf4 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ¬((a + b) ≤ x)) (b7 : ((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = d) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (a ≤ b) = True := eq_true (by omega)
  have t3 : (a ≤ d) = True := eq_true (by omega)
  have t4 : (b < d) = True := eq_true (by omega)
  have t5 : (b = d) = False := eq_false (by omega)
  have t6 : (b > 0) = True := eq_true (by omega)
  have t7 : (b ≤ d) = True := eq_true (by omega)
  have t8 : (d > 0) = True := eq_true (by omega)
  have t9 : ((a - 1) = x) = False := eq_false (by omega)
  have t10 : ((b - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t12 : ((d - 1) < a) = False := eq_false (by omega)
  have t13 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t14 : (x = (d - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t18 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t19 : ((((a - 1) + x) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : ((((b - 1) + x) + 2) ≤ a) = False := eq_false (by omega)
  have t21 : ((((x + a) + b) % 2) = 0) = True := eq_true (by omega)
  have t22 : ((((a + (b - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  have t23 : ((((b + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf5 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ¬((a + b) ≤ x)) (b7 : ¬((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((a + b) ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t5 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t6 : ((x - (a - 1)) ≤ b) = True := eq_true (by omega)
  have t7 : ((((x + a) + b) % 2) = 0) = False := eq_false (by omega)
  have t8 : ((((b + (a - 1)) + x) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf6 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ¬((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a ≤ b) = True := eq_true (by omega)
  have t1 : (b ≤ x) = True := eq_true (by omega)
  have t2 : (d > 0) = True := eq_true (by omega)
  have t3 : (d ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t5 : (x = (d - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (d - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf7 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = d) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (a ≤ b) = True := eq_true (by omega)
  have t3 : (a ≤ d) = True := eq_true (by omega)
  have t4 : (b < d) = True := eq_true (by omega)
  have t5 : (b = d) = False := eq_false (by omega)
  have t6 : (b > 0) = True := eq_true (by omega)
  have t7 : (b ≤ d) = True := eq_true (by omega)
  have t8 : (d > 0) = True := eq_true (by omega)
  have t9 : (d ≤ x) = False := eq_false (by omega)
  have t10 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t11 : ((d - 1) < a) = False := eq_false (by omega)
  have t12 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t13 : (x = (d - 1)) = False := eq_false (by omega)
  have t14 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t15 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t16 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t17 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t18 : ((((x + a) + b) % 2) = 0) = True := eq_true (by omega)
  have t19 : (((x + (a - 1)) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : (((x + (b - 1)) + 2) ≤ a) = False := eq_false (by omega)
  have t21 : ((((a + x) + (b - 1)) % 2) = 0) = False := eq_false (by omega)
  have t22 : ((((b + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf8 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : (a = b)) (b2 : ¬(a = d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ¬((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((a + b) ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ d) = True := eq_true (by omega)
  have t6 : (((a - 1) - x) ≤ b) = True := eq_true (by omega)
  have t7 : ((((x + a) + b) % 2) = 0) = False := eq_false (by omega)
  have t8 : ((((b + x) + (a - 1)) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf9 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b = d) = False := eq_false (by omega)
  have t6 : (b > 0) = True := eq_true (by omega)
  have t7 : (b ≤ d) = True := eq_true (by omega)
  have t8 : (d > 0) = True := eq_true (by omega)
  have t9 : (d ≤ x) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - 1) = x) = False := eq_false (by omega)
  have t12 : ((d - 1) = x) = False := eq_false (by omega)
  have t13 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf10 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ((a + b) ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b < d) = True := eq_true (by omega)
  have t6 : (b = d) = False := eq_false (by omega)
  have t7 : (b > 0) = True := eq_true (by omega)
  have t8 : (b ≤ d) = True := eq_true (by omega)
  have t9 : (d > 0) = True := eq_true (by omega)
  have t10 : ((a + b) ≤ x) = True := eq_true (by omega)
  have t11 : ((a - 1) = x) = False := eq_false (by omega)
  have t12 : ((b - 1) = x) = False := eq_false (by omega)
  have t13 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t14 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t15 : (x = (d - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t19 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : ((x - (a - 1)) ≤ b) = False := eq_false (by omega)
  have t21 : ((x - (b - 1)) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf11 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ¬((a + b) ≤ x)) (b7 : ((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b < d) = True := eq_true (by omega)
  have t6 : (b = d) = False := eq_false (by omega)
  have t7 : (b > 0) = True := eq_true (by omega)
  have t8 : (b ≤ d) = True := eq_true (by omega)
  have t9 : (d > 0) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - 1) = x) = False := eq_false (by omega)
  have t12 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t13 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t14 : (x = (d - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t18 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t19 : ((((a - 1) + x) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : ((((b - 1) + x) + 2) ≤ a) = False := eq_false (by omega)
  have t21 : ((((x + a) + b) % 2) = 0) = True := eq_true (by omega)
  have t22 : ((((a + (b - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  have t23 : ((((b + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf12 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) (b6 : ¬((a + b) ≤ x)) (b7 : ¬((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((a + b) ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t5 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t6 : ((x - (a - 1)) ≤ b) = True := eq_true (by omega)
  have t7 : ((((x + a) + b) % 2) = 0) = False := eq_false (by omega)
  have t8 : ((((b + (a - 1)) + x) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf13 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ¬((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a ≤ b) = True := eq_true (by omega)
  have t1 : (b ≤ x) = True := eq_true (by omega)
  have t2 : (d > 0) = True := eq_true (by omega)
  have t3 : (d ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t5 : (x = (d - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (d - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf14 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ((b - a) ≤ x)) (b6 : (x ≤ (a - 1))) (b7 : ((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b < d) = True := eq_true (by omega)
  have t6 : (b = d) = False := eq_false (by omega)
  have t7 : (b > 0) = True := eq_true (by omega)
  have t8 : (b ≤ d) = True := eq_true (by omega)
  have t9 : (d > 0) = True := eq_true (by omega)
  have t10 : (d ≤ x) = False := eq_false (by omega)
  have t11 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t12 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t13 : (x = (b - 1)) = False := eq_false (by omega)
  have t14 : (x = (d - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t16 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t17 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t18 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t19 : ((((x + a) + b) % 2) = 0) = True := eq_true (by omega)
  have t20 : (((x + (a - 1)) + 2) ≤ b) = False := eq_false (by omega)
  have t21 : (((x + (b - 1)) + 2) ≤ a) = False := eq_false (by omega)
  have t22 : ((((a + x) + (b - 1)) % 2) = 0) = False := eq_false (by omega)
  have t23 : ((((b + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf15 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ((b - a) ≤ x)) (b6 : (x ≤ (a - 1))) (b7 : ¬((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((a + b) ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ d) = True := eq_true (by omega)
  have t6 : (((a - 1) - x) ≤ b) = True := eq_true (by omega)
  have t7 : ((((x + a) + b) % 2) = 0) = False := eq_false (by omega)
  have t8 : ((((b + x) + (a - 1)) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf16 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ((b - a) ≤ x)) (b6 : ¬(x ≤ (a - 1))) (b7 : ((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b < d) = True := eq_true (by omega)
  have t6 : (b = d) = False := eq_false (by omega)
  have t7 : (b > 0) = True := eq_true (by omega)
  have t8 : (b ≤ d) = True := eq_true (by omega)
  have t9 : (d > 0) = True := eq_true (by omega)
  have t10 : (d ≤ x) = False := eq_false (by omega)
  have t11 : ((a - 1) = x) = False := eq_false (by omega)
  have t12 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t13 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t14 : (x = (d - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t17 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t18 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t19 : ((((a - 1) + x) + 2) ≤ b) = False := eq_false (by omega)
  have t20 : ((((x + a) + b) % 2) = 0) = True := eq_true (by omega)
  have t21 : (((x + (b - 1)) + 2) ≤ a) = False := eq_false (by omega)
  have t22 : ((((a + x) + (b - 1)) % 2) = 0) = False := eq_false (by omega)
  have t23 : ((((b + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf17 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ((b - a) ≤ x)) (b6 : ¬(x ≤ (a - 1))) (b7 : ¬((((x + a) + b) % 2) = 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((a + b) ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t5 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t6 : ((x - (a - 1)) ≤ b) = True := eq_true (by omega)
  have t7 : ((((x + a) + b) % 2) = 0) = False := eq_false (by omega)
  have t8 : ((((b + (a - 1)) + x) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf18 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ¬((b - a) ≤ x)) (b6 : (x ≤ (a - 1))) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((b - a) ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ d) = True := eq_true (by omega)
  have t6 : (((a - 1) - x) ≤ b) = True := eq_true (by omega)
  have t7 : (((x + (a - 1)) + 2) ≤ b) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf19 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : (b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) (b5 : ¬((b - a) ≤ x)) (b6 : ¬(x ≤ (a - 1))) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b ≤ d) = True := eq_true (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : ((b - a) ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t5 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t6 : ((x - (a - 1)) ≤ b) = True := eq_true (by omega)
  have t7 : ((((a - 1) + x) + 2) ≤ b) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf20 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : ¬(b < d)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ d) = True := eq_true (by omega)
  have t7 : (d > 0) = True := eq_true (by omega)
  have t8 : (d ≤ x) = True := eq_true (by omega)
  have t9 : (x < b) = False := eq_false (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - 1) = x) = False := eq_false (by omega)
  have t12 : ((d - 1) = x) = False := eq_false (by omega)
  have t13 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t15 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf21 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : ¬(b < d)) (b3 : ¬(d ≤ x)) (b4 : (x ≤ (a - 1))) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b < d) = False := eq_false (by omega)
  have t2 : (b = d) = True := eq_true (by omega)
  have t3 : (b ≤ d) = True := eq_true (by omega)
  have t4 : (d ≤ x) = False := eq_false (by omega)
  have t5 : ((a - 1) < b) = True := eq_true (by omega)
  have t6 : (x ≤ (a - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf22 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : (a > 0)) (b1 : ¬(a = b)) (b2 : ¬(b < d)) (b3 : ¬(d ≤ x)) (b4 : ¬(x ≤ (a - 1))) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b < d) = False := eq_false (by omega)
  have t2 : (b = d) = True := eq_true (by omega)
  have t3 : (b ≤ d) = True := eq_true (by omega)
  have t4 : (d ≤ x) = False := eq_false (by omega)
  have t5 : (x < b) = True := eq_true (by omega)
  have t6 : (x ≤ (a - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf23 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : (a = b)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (a ≤ b) = True := eq_true (by omega)
  have t2 : (b > 0) = False := eq_false (by omega)
  have t3 : (d > 0) = True := eq_true (by omega)
  have t4 : (d ≤ x) = True := eq_true (by omega)
  have t5 : (x < a) = False := eq_false (by omega)
  have t6 : (x < b) = False := eq_false (by omega)
  have t7 : ((d - 1) = x) = False := eq_false (by omega)
  have t8 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t9 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf24 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : (a = b)) (b3 : ¬(d ≤ x)) (b4 : ((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (a ≤ b) = True := eq_true (by omega)
  have t2 : (b < d) = True := eq_true (by omega)
  have t3 : (b > 0) = False := eq_false (by omega)
  have t4 : (d > 0) = True := eq_true (by omega)
  have t5 : (x < a) = False := eq_false (by omega)
  have t6 : (x < b) = False := eq_false (by omega)
  have t7 : ((a + b) ≤ x) = True := eq_true (by omega)
  have t8 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t9 : ((d - 1) < a) = False := eq_false (by omega)
  have t10 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t11 : (x = (d - 1)) = False := eq_false (by omega)
  have t12 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t13 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf25 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : (a = b)) (b3 : ¬(d ≤ x)) (b4 : ¬((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a ≤ b) = True := eq_true (by omega)
  have t1 : (b ≤ x) = True := eq_true (by omega)
  have t2 : (d > 0) = True := eq_true (by omega)
  have t3 : (d ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t5 : (x = (d - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (d - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf26 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : ¬(a = b)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (d > 0) = True := eq_true (by omega)
  have t7 : (d ≤ x) = True := eq_true (by omega)
  have t8 : (x < b) = False := eq_false (by omega)
  have t9 : ((b - 1) = x) = False := eq_false (by omega)
  have t10 : ((d - 1) = x) = False := eq_false (by omega)
  have t11 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t12 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t13 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t14 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf27 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : ¬(a = b)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b < d) = True := eq_true (by omega)
  have t6 : (b > 0) = True := eq_true (by omega)
  have t7 : (d > 0) = True := eq_true (by omega)
  have t8 : (x < b) = False := eq_false (by omega)
  have t9 : ((a + b) ≤ x) = True := eq_true (by omega)
  have t10 : ((b - 1) = x) = False := eq_false (by omega)
  have t11 : ((b - a) ≤ x) = True := eq_true (by omega)
  have t12 : ((x + 2) ≤ d) = True := eq_true (by omega)
  have t13 : (x = (d - 1)) = False := eq_false (by omega)
  have t14 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (d - 1)) = True := eq_true (by omega)
  have t16 : (((d - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t17 : ((x - (b - 1)) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf28 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : ¬(a = b)) (b3 : ¬(d ≤ x)) (b4 : (b ≤ x)) (b5 : ¬((x + 2) ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a ≤ b) = True := eq_true (by omega)
  have t1 : (b ≤ x) = True := eq_true (by omega)
  have t2 : (d > 0) = True := eq_true (by omega)
  have t3 : (d ≤ x) = False := eq_false (by omega)
  have t4 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t5 : (x = (d - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (d - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf29 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : (b < d)) (b2 : ¬(a = b)) (b3 : ¬(d ≤ x)) (b4 : ¬(b ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (d ≤ x) = False := eq_false (by omega)
  have t2 : (x < b) = True := eq_true (by omega)
  have t3 : (x < d) = True := eq_true (by omega)
  have t4 : (x < k) = True := eq_true (by omega)
  have t5 : ((b - a) ≤ x) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf30 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : ¬(b < d)) (b2 : (b > 0)) (b3 : (d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a = d) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (a ≤ b) = True := eq_true (by omega)
  have t4 : (a ≤ d) = True := eq_true (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (d > 0) = True := eq_true (by omega)
  have t7 : (d ≤ x) = True := eq_true (by omega)
  have t8 : (x < b) = False := eq_false (by omega)
  have t9 : ((b - 1) = x) = False := eq_false (by omega)
  have t10 : ((d - 1) = x) = False := eq_false (by omega)
  have t11 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t12 : ((x + 2) ≤ d) = False := eq_false (by omega)
  have t13 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t14 : (x ≤ (d - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf31 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : ¬(b < d)) (b2 : (b > 0)) (b3 : ¬(d ≤ x)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b < d) = False := eq_false (by omega)
  have t2 : (d ≤ x) = False := eq_false (by omega)
  have t3 : (x < b) = True := eq_true (by omega)
  have t4 : (x < d) = True := eq_true (by omega)
  have t5 : (x < k) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Cleaf32 (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) (b0 : ¬(a > 0)) (b1 : ¬(b < d)) (b2 : ¬(b > 0)) : C x a b d ↔ ¬CW k x a b d := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b > 0) = False := eq_false (by omega)
  have t2 : (d > 0) = False := eq_false (by omega)
  have t3 : (d ≤ x) = True := eq_true (by omega)
  have t4 : (x < a) = False := eq_false (by omega)
  have t5 : (x < b) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
end ExactTwo

namespace ExactTwo
set_option maxHeartbeats 300000 in
theorem Sleaf0 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : (x ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = True := eq_true (by omega)
  have t3 : (x < y) = False := eq_false (by omega)
  have t4 : (x = y) = True := eq_true (by omega)
  have t5 : (x ≤ a) = True := eq_true (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y < x) = False := eq_false (by omega)
  have t8 : (y ≤ a) = True := eq_true (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((b - 1) = x) = False := eq_false (by omega)
  have t13 : ((b - 1) = y) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ a) = False := eq_false (by omega)
  have t15 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t16 : ((y + 2) ≤ a) = False := eq_false (by omega)
  have t17 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t18 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t19 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t20 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t22 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t23 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t24 : (((x - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t25 : (((y - 1) + 2) ≤ b) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf1 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : ¬(x ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (b = x) = False := eq_false (by omega)
  have t4 : (b = y) = False := eq_false (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ x) = True := eq_true (by omega)
  have t7 : (x = y) = True := eq_true (by omega)
  have t8 : (x ≤ a) = False := eq_false (by omega)
  have t9 : (x ≤ b) = False := eq_false (by omega)
  have t10 : (y ≤ a) = False := eq_false (by omega)
  have t11 : (y ≤ b) = False := eq_false (by omega)
  have t12 : ((a - 1) = x) = False := eq_false (by omega)
  have t13 : ((a - 1) = y) = False := eq_false (by omega)
  have t14 : ((b - 1) = x) = False := eq_false (by omega)
  have t15 : ((b - 1) = y) = False := eq_false (by omega)
  have t16 : ((x + 2) ≤ y) = False := eq_false (by omega)
  have t17 : ((y + 2) ≤ x) = False := eq_false (by omega)
  have t18 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t19 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t20 : (x ≤ (y - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t22 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t23 : (y ≤ (x - 1)) = False := eq_false (by omega)
  have t24 : (((x - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t25 : (((y - 1) + 2) ≤ x) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf2 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : ¬(x = y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (x = y) = False := eq_false (by omega)
  have t1 : (y < a) = False := eq_false (by omega)
  have t2 : (y > 0) = True := eq_true (by omega)
  have t3 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t4 : (b ≤ (y - 1)) = True := eq_true (by omega)
  have t5 : (x ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf3 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (y < a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = False := eq_false (by omega)
  have t1 : (a = b) = True := eq_true (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ x) = False := eq_false (by omega)
  have t4 : (a ≤ y) = False := eq_false (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ x) = False := eq_false (by omega)
  have t7 : (b ≤ y) = False := eq_false (by omega)
  have t8 : (x = a) = False := eq_false (by omega)
  have t9 : (x = b) = False := eq_false (by omega)
  have t10 : (x ≤ a) = True := eq_true (by omega)
  have t11 : (x ≤ b) = True := eq_true (by omega)
  have t12 : (y < a) = True := eq_true (by omega)
  have t13 : (y = a) = False := eq_false (by omega)
  have t14 : (y = b) = False := eq_false (by omega)
  have t15 : (y ≤ a) = True := eq_true (by omega)
  have t16 : (y ≤ b) = True := eq_true (by omega)
  have t17 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t18 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t19 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t20 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t22 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t23 : (((a - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t24 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf4 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(y < a)) (b5 : (y ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (y < a) = False := eq_false (by omega)
  have t3 : (y = b) = True := eq_true (by omega)
  have t4 : (y ≤ b) = True := eq_true (by omega)
  have t5 : ((a - 1) < y) = True := eq_true (by omega)
  have t6 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t7 : (x ≤ (a - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf5 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(y < a)) (b5 : ¬(y ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (x = y) = False := eq_false (by omega)
  have t1 : (x ≤ a) = True := eq_true (by omega)
  have t2 : (y < a) = False := eq_false (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf6 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y < a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = False := eq_false (by omega)
  have t1 : (a = b) = True := eq_true (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (a ≤ x) = False := eq_false (by omega)
  have t4 : (a ≤ y) = False := eq_false (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ x) = False := eq_false (by omega)
  have t7 : (b ≤ y) = False := eq_false (by omega)
  have t8 : (x = a) = False := eq_false (by omega)
  have t9 : (x = b) = False := eq_false (by omega)
  have t10 : (x > 0) = False := eq_false (by omega)
  have t11 : (x ≤ a) = True := eq_true (by omega)
  have t12 : (x ≤ b) = True := eq_true (by omega)
  have t13 : (y < a) = True := eq_true (by omega)
  have t14 : (y = a) = False := eq_false (by omega)
  have t15 : (y = b) = False := eq_false (by omega)
  have t16 : (y ≤ a) = True := eq_true (by omega)
  have t17 : (y ≤ b) = True := eq_true (by omega)
  have t18 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t19 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t20 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t22 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t23 : (((a - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t24 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf7 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : ¬(y < a)) (b5 : (y ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (y < a) = False := eq_false (by omega)
  have t3 : (y = b) = True := eq_true (by omega)
  have t4 : (y ≤ b) = True := eq_true (by omega)
  have t5 : ((a - 1) < y) = True := eq_true (by omega)
  have t6 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t7 : (x ≤ (a - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf8 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : ¬(y < a)) (b5 : ¬(y ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (x = y) = False := eq_false (by omega)
  have t1 : (x ≤ a) = True := eq_true (by omega)
  have t2 : (y < a) = False := eq_false (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf9 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : ¬(a > 0)) (b2 : (x = y)) (b3 : (x > 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b > 0) = False := eq_false (by omega)
  have t2 : (b ≤ x) = True := eq_true (by omega)
  have t3 : (x < y) = False := eq_false (by omega)
  have t4 : (x = y) = True := eq_true (by omega)
  have t5 : (x ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ b) = False := eq_false (by omega)
  have t7 : (y < x) = False := eq_false (by omega)
  have t8 : (y ≤ a) = False := eq_false (by omega)
  have t9 : (y ≤ b) = False := eq_false (by omega)
  have t10 : (x ≤ (y - 1)) = False := eq_false (by omega)
  have t11 : (y ≤ (x - 1)) = False := eq_false (by omega)
  have t12 : (((x - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t13 : (((y - 1) + 2) ≤ x) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf10 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : ¬(a > 0)) (b2 : (x = y)) (b3 : ¬(x > 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b > 0) = False := eq_false (by omega)
  have t2 : (b ≤ x) = True := eq_true (by omega)
  have t3 : (x < y) = False := eq_false (by omega)
  have t4 : (x = y) = True := eq_true (by omega)
  have t5 : (x > 0) = False := eq_false (by omega)
  have t6 : (y < x) = False := eq_false (by omega)
  have t7 : (y > 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf11 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : (a = b)) (b1 : ¬(a > 0)) (b2 : ¬(x = y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (x = y) = False := eq_false (by omega)
  have t1 : (y < a) = False := eq_false (by omega)
  have t2 : (y > 0) = True := eq_true (by omega)
  have t3 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t4 : (b ≤ (y - 1)) = True := eq_true (by omega)
  have t5 : (x ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf12 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : (x ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (b ≤ x) = True := eq_true (by omega)
  have t5 : (x < y) = False := eq_false (by omega)
  have t6 : (x = y) = True := eq_true (by omega)
  have t7 : (x ≤ a) = False := eq_false (by omega)
  have t8 : (x ≤ b) = True := eq_true (by omega)
  have t9 : (y < x) = False := eq_false (by omega)
  have t10 : (y ≤ a) = False := eq_false (by omega)
  have t11 : (y ≤ b) = True := eq_true (by omega)
  have t12 : ((a - 1) = x) = False := eq_false (by omega)
  have t13 : ((a - 1) = y) = False := eq_false (by omega)
  have t14 : ((b - 1) = x) = False := eq_false (by omega)
  have t15 : ((b - 1) = y) = False := eq_false (by omega)
  have t16 : ((x + 2) ≤ b) = False := eq_false (by omega)
  have t17 : ((x + 2) ≤ y) = False := eq_false (by omega)
  have t18 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t19 : ((y + 2) ≤ x) = False := eq_false (by omega)
  have t20 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t21 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t22 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t23 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t24 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t25 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t26 : (((x - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t27 : (((y - 1) + 2) ≤ b) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf13 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : ¬(x ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (b = x) = False := eq_false (by omega)
  have t4 : (b = y) = False := eq_false (by omega)
  have t5 : (b > 0) = True := eq_true (by omega)
  have t6 : (b ≤ x) = True := eq_true (by omega)
  have t7 : (x = y) = True := eq_true (by omega)
  have t8 : (x ≤ a) = False := eq_false (by omega)
  have t9 : (x ≤ b) = False := eq_false (by omega)
  have t10 : (y ≤ a) = False := eq_false (by omega)
  have t11 : (y ≤ b) = False := eq_false (by omega)
  have t12 : ((a - 1) = x) = False := eq_false (by omega)
  have t13 : ((a - 1) = y) = False := eq_false (by omega)
  have t14 : ((b - 1) = x) = False := eq_false (by omega)
  have t15 : ((b - 1) = y) = False := eq_false (by omega)
  have t16 : ((x + 2) ≤ y) = False := eq_false (by omega)
  have t17 : ((y + 2) ≤ x) = False := eq_false (by omega)
  have t18 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t19 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t20 : (x ≤ (y - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t22 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t23 : (y ≤ (x - 1)) = False := eq_false (by omega)
  have t24 : (((x - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t25 : (((y - 1) + 2) ≤ x) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf14 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : (b ≤ x)) (b3 : ¬(x = y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = False := eq_false (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf15 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : (y ≤ a)) (b8 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x = b) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (x ≤ b) = True := eq_true (by omega)
  have t5 : (y = b) = False := eq_false (by omega)
  have t6 : (y ≤ a) = True := eq_true (by omega)
  have t7 : (y ≤ b) = True := eq_true (by omega)
  have t8 : ((a - 1) = x) = False := eq_false (by omega)
  have t9 : ((a - 1) = y) = False := eq_false (by omega)
  have t10 : ((b - 1) < x) = False := eq_false (by omega)
  have t11 : ((b - 1) < y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t24 : ((y + a) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t26 : ((((a - 1) + x) + 2) ≤ y) = False := eq_false (by omega)
  have t27 : ((((a - 1) + y) + 2) ≤ x) = False := eq_false (by omega)
  have t28 : (((((x - 1) + y) + a) % 2) = 0) = False := eq_false (by omega)
  have t29 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((x + (a - 1)) + y) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((y + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf16 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : (y ≤ a)) (b8 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : (((((y - 1) + x) + a) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf17 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : ((y - x) ≤ a)) (b9 : ((y - (a - 1)) ≤ x)) (b10 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = y) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = b) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : (x ≤ b) = True := eq_true (by omega)
  have t6 : (y = b) = False := eq_false (by omega)
  have t7 : (y ≤ a) = False := eq_false (by omega)
  have t8 : (y ≤ b) = True := eq_true (by omega)
  have t9 : ((a - 1) = x) = False := eq_false (by omega)
  have t10 : ((a - 1) = y) = False := eq_false (by omega)
  have t11 : ((b - 1) < x) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((a + y) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t26 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t27 : ((((a - 1) + x) + 2) ≤ y) = False := eq_false (by omega)
  have t28 : ((((a - 1) + y) + 2) ≤ x) = False := eq_false (by omega)
  have t29 : (((((x - 1) + a) + y) % 2) = 0) = False := eq_false (by omega)
  have t30 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((x + (a - 1)) + y) % 2) = 0) = False := eq_false (by omega)
  have t32 : ((((y + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf18 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : ((y - x) ≤ a)) (b9 : ((y - (a - 1)) ≤ x)) (b10 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : (((((y - 1) + x) + a) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf19 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : ((y - x) ≤ a)) (b9 : ¬((y - (a - 1)) ≤ x)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = y) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = b) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : (x ≤ b) = True := eq_true (by omega)
  have t6 : (y = b) = False := eq_false (by omega)
  have t7 : (y ≤ a) = False := eq_false (by omega)
  have t8 : (y ≤ b) = True := eq_true (by omega)
  have t9 : ((a - 1) = x) = False := eq_false (by omega)
  have t10 : ((a - 1) = y) = False := eq_false (by omega)
  have t11 : ((b - 1) < x) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t25 : ((y - (a - 1)) ≤ x) = False := eq_false (by omega)
  have t26 : ((y - a) ≤ (x - 1)) = False := eq_false (by omega)
  have t27 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t28 : ((((a - 1) + x) + 2) ≤ y) = False := eq_false (by omega)
  have t29 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((y + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf20 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : ¬((y - x) ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : ((y - x) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((x + a) ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf21 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ¬((y + 2) ≤ b)) (b7 : (y ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (b ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf22 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ¬((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : (y ≤ b)) (b9 : (y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf23 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ¬((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : (y ≤ b)) (b9 : ¬(y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x < y) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (y = b) = True := eq_true (by omega)
  have t5 : (y ≤ b) = True := eq_true (by omega)
  have t6 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t7 : (x ≤ (a - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf24 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : (x = a)) (b6 : ¬((y + 2) ≤ b)) (b7 : ¬(y ≤ a)) (b8 : ¬(y ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = True := eq_true (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf25 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : (a ≤ y)) (b8 : ((y + 2) ≤ b)) (b9 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x = a) = False := eq_false (by omega)
  have t4 : (x = b) = False := eq_false (by omega)
  have t5 : (x ≤ a) = True := eq_true (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y = b) = False := eq_false (by omega)
  have t8 : (y ≤ a) = True := eq_true (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((a - 1) = y) = False := eq_false (by omega)
  have t11 : ((b - 1) < y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t24 : ((y + a) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t26 : ((((a - 1) + y) + 2) ≤ x) = False := eq_false (by omega)
  have t27 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t28 : (((((x - 1) + y) + a) % 2) = 0) = False := eq_false (by omega)
  have t29 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((x + (a - 1)) + y) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf26 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : (a ≤ y)) (b8 : ((y + 2) ≤ b)) (b9 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : (((((y - 1) + x) + a) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf27 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : (a ≤ y)) (b8 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf28 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : ¬(a ≤ y)) (b8 : (((a - 1) - x) ≤ y)) (b9 : ((a - x) ≤ (y - 1))) (b10 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (b ≤ y) = False := eq_false (by omega)
  have t4 : (x = a) = False := eq_false (by omega)
  have t5 : (x = b) = False := eq_false (by omega)
  have t6 : (x ≤ a) = True := eq_true (by omega)
  have t7 : (x ≤ b) = True := eq_true (by omega)
  have t8 : (y = a) = False := eq_false (by omega)
  have t9 : (y = b) = False := eq_false (by omega)
  have t10 : (y ≤ a) = True := eq_true (by omega)
  have t11 : (y ≤ b) = True := eq_true (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t24 : ((y + a) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t26 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t27 : (((y + (a - 1)) + 2) ≤ x) = False := eq_false (by omega)
  have t28 : (((((x - 1) + y) + a) % 2) = 0) = False := eq_false (by omega)
  have t29 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((x + y) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf29 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : ¬(a ≤ y)) (b8 : (((a - 1) - x) ≤ y)) (b9 : ((a - x) ≤ (y - 1))) (b10 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : (((((y - 1) + x) + a) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf30 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : ¬(a ≤ y)) (b8 : (((a - 1) - x) ≤ y)) (b9 : ¬((a - x) ≤ (y - 1))) (b10 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (b ≤ y) = False := eq_false (by omega)
  have t4 : (x = a) = False := eq_false (by omega)
  have t5 : (x = b) = False := eq_false (by omega)
  have t6 : (x ≤ a) = True := eq_true (by omega)
  have t7 : (x ≤ b) = True := eq_true (by omega)
  have t8 : (y = a) = False := eq_false (by omega)
  have t9 : (y = b) = False := eq_false (by omega)
  have t10 : (y ≤ a) = True := eq_true (by omega)
  have t11 : (y ≤ b) = True := eq_true (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : ((a - x) ≤ (y - 1)) = False := eq_false (by omega)
  have t24 : ((a - y) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t26 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t27 : (((y + (a - 1)) + 2) ≤ x) = False := eq_false (by omega)
  have t28 : ((((x + y) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  have t29 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf31 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : ¬(a ≤ y)) (b8 : (((a - 1) - x) ≤ y)) (b9 : ¬((a - x) ≤ (y - 1))) (b10 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ b) = True := eq_true (by omega)
  have t4 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t6 : (((a - 1) - y) ≤ x) = True := eq_true (by omega)
  have t7 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : ((((x + y) + (a - 1)) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf32 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : (y ≤ a)) (b7 : ¬(a ≤ y)) (b8 : ¬(((a - 1) - x) ≤ y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x = a) = False := eq_false (by omega)
  have t3 : (x = b) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : (x ≤ b) = True := eq_true (by omega)
  have t6 : (y = a) = False := eq_false (by omega)
  have t7 : (y = b) = False := eq_false (by omega)
  have t8 : (y ≤ a) = True := eq_true (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t11 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t12 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t13 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t14 : (x = (a - 1)) = False := eq_false (by omega)
  have t15 : (x = (b - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t17 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t18 : (y = (a - 1)) = False := eq_false (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((a - 1) - x) ≤ y) = False := eq_false (by omega)
  have t23 : (((a - 1) - y) ≤ x) = False := eq_false (by omega)
  have t24 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t25 : (((x + y) + 2) ≤ a) = True := eq_true (by omega)
  have t26 : ((a - x) ≤ (y - 1)) = False := eq_false (by omega)
  have t27 : ((a - y) ≤ (x - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf33 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ((y + 2) ≤ b)) (b8 : ((y - x) ≤ a)) (b9 : ((y - (a - 1)) ≤ x)) (b10 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = y) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (b ≤ x) = False := eq_false (by omega)
  have t4 : (x = a) = False := eq_false (by omega)
  have t5 : (x = b) = False := eq_false (by omega)
  have t6 : (x ≤ a) = True := eq_true (by omega)
  have t7 : (x ≤ b) = True := eq_true (by omega)
  have t8 : (y = b) = False := eq_false (by omega)
  have t9 : (y ≤ a) = False := eq_false (by omega)
  have t10 : (y ≤ b) = True := eq_true (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((a + y) ≤ (x - 1)) = False := eq_false (by omega)
  have t25 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t26 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t27 : ((((a - 1) + y) + 2) ≤ x) = False := eq_false (by omega)
  have t28 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t29 : (((((x - 1) + a) + y) % 2) = 0) = False := eq_false (by omega)
  have t30 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((x + (a - 1)) + y) % 2) = 0) = False := eq_false (by omega)
  have t32 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf34 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ((y + 2) ≤ b)) (b8 : ((y - x) ≤ a)) (b9 : ((y - (a - 1)) ≤ x)) (b10 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : (((((y - 1) + x) + a) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf35 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ((y + 2) ≤ b)) (b8 : ((y - x) ≤ a)) (b9 : ¬((y - (a - 1)) ≤ x)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = y) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (b ≤ x) = False := eq_false (by omega)
  have t4 : (x = a) = False := eq_false (by omega)
  have t5 : (x = b) = False := eq_false (by omega)
  have t6 : (x ≤ a) = True := eq_true (by omega)
  have t7 : (x ≤ b) = True := eq_true (by omega)
  have t8 : (y = b) = False := eq_false (by omega)
  have t9 : (y ≤ a) = False := eq_false (by omega)
  have t10 : (y ≤ b) = True := eq_true (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((x + a) ≤ (y - 1)) = False := eq_false (by omega)
  have t25 : ((y - (a - 1)) ≤ x) = False := eq_false (by omega)
  have t26 : ((y - a) ≤ (x - 1)) = False := eq_false (by omega)
  have t27 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t28 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t29 : (((((y - 1) + x) + a) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf36 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ((y + 2) ≤ b)) (b8 : ¬((y - x) ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a < b) = True := eq_true (by omega)
  have t1 : (a = b) = False := eq_false (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : ((y - x) ≤ a) = False := eq_false (by omega)
  have t6 : (((y - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : ((a - x) ≤ (y - 1)) = True := eq_true (by omega)
  have t8 : ((x + a) ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf37 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ¬((y + 2) ≤ b)) (b8 : (y ≤ b)) (b9 : (y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf38 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ¬((y + 2) ≤ b)) (b8 : (y ≤ b)) (b9 : ¬(y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (y = b) = True := eq_true (by omega)
  have t4 : (y ≤ b) = True := eq_true (by omega)
  have t5 : ((a - 1) < y) = True := eq_true (by omega)
  have t6 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t7 : (x ≤ (a - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf39 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : (x ≤ a)) (b5 : ¬(x = a)) (b6 : ¬(y ≤ a)) (b7 : ¬((y + 2) ≤ b)) (b8 : ¬(y ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = True := eq_true (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf40 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) (b6 : ((y - x) ≤ a)) (b7 : ((y - (a - 1)) ≤ x)) (b8 : ((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (x = b) = False := eq_false (by omega)
  have t5 : (x ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y = b) = False := eq_false (by omega)
  have t8 : (y ≤ a) = False := eq_false (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ x) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((a + x) ≤ (y - 1)) = False := eq_false (by omega)
  have t25 : ((a + y) ≤ (x - 1)) = False := eq_false (by omega)
  have t26 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t27 : ((((a - 1) + x) + 2) ≤ y) = False := eq_false (by omega)
  have t28 : ((((a - 1) + y) + 2) ≤ x) = False := eq_false (by omega)
  have t29 : (((((x - 1) + a) + y) % 2) = 0) = False := eq_false (by omega)
  have t30 : (((((y - 1) + a) + x) % 2) = 0) = False := eq_false (by omega)
  have t31 : ((((x + (a - 1)) + y) % 2) = 0) = False := eq_false (by omega)
  have t32 : ((((y + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf41 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) (b6 : ((y - x) ≤ a)) (b7 : ((y - (a - 1)) ≤ x)) (b8 : ¬((((a + x) + y) % 2) = 0)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ b) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t5 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t6 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t7 : ((y - (a - 1)) ≤ x) = True := eq_true (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : ((((x + (a - 1)) + y) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf42 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) (b6 : ((y - x) ≤ a)) (b7 : ¬((y - (a - 1)) ≤ x)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = True := eq_true (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (x = b) = False := eq_false (by omega)
  have t5 : (x ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y = b) = False := eq_false (by omega)
  have t8 : (y ≤ a) = False := eq_false (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((a - 1) = x) = False := eq_false (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ x) = False := eq_false (by omega)
  have t23 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t24 : ((a + x) ≤ (y - 1)) = False := eq_false (by omega)
  have t25 : ((y - (a - 1)) ≤ x) = False := eq_false (by omega)
  have t26 : ((y - a) ≤ (x - 1)) = False := eq_false (by omega)
  have t27 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t28 : ((((a - 1) + x) + 2) ≤ y) = False := eq_false (by omega)
  have t29 : (((((y - 1) + a) + x) % 2) = 0) = False := eq_false (by omega)
  have t30 : ((((y + (a - 1)) + x) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf43 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) (b6 : ¬((y - x) ≤ a)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (y ≤ b) = True := eq_true (by omega)
  have t4 : ((x + 2) ≤ b) = True := eq_true (by omega)
  have t5 : ((y - x) ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ (a - 1)) = False := eq_false (by omega)
  have t7 : ((x - (a - 1)) ≤ y) = True := eq_true (by omega)
  have t8 : ((((a - 1) + x) + 2) ≤ y) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf44 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) (b6 : (y ≤ b)) (b7 : (x < y)) (b8 : (y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ a) = False := eq_false (by omega)
  have t4 : (x ≤ y) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf45 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) (b6 : (y ≤ b)) (b7 : (x < y)) (b8 : ¬(y < b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x < y) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (y = b) = True := eq_true (by omega)
  have t5 : (y ≤ b) = True := eq_true (by omega)
  have t6 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t7 : (x ≤ (a - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf46 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) (b6 : (y ≤ b)) (b7 : ¬(x < y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ a) = False := eq_false (by omega)
  have t4 : (x ≤ y) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf47 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x > 0)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) (b6 : ¬(y ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = False := eq_false (by omega)
  have t3 : (x ≤ b) = True := eq_true (by omega)
  have t4 : (y > 0) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf48 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : (y ≤ a)) (b6 : (a ≤ y)) (b7 : ((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x = a) = False := eq_false (by omega)
  have t4 : (x = b) = False := eq_false (by omega)
  have t5 : (x > 0) = False := eq_false (by omega)
  have t6 : (x ≤ a) = True := eq_true (by omega)
  have t7 : (x ≤ b) = True := eq_true (by omega)
  have t8 : (y = b) = False := eq_false (by omega)
  have t9 : (y ≤ a) = True := eq_true (by omega)
  have t10 : (y ≤ b) = True := eq_true (by omega)
  have t11 : ((a - 1) = y) = False := eq_false (by omega)
  have t12 : ((b - 1) < y) = False := eq_false (by omega)
  have t13 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t14 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t15 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t16 : (x = (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t18 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = False := eq_false (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t23 : ((a - x) ≤ (y - 1)) = False := eq_false (by omega)
  have t24 : ((y - (a - 1)) ≤ x) = False := eq_false (by omega)
  have t25 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  have t26 : (((x + (a - 1)) + 2) ≤ y) = False := eq_false (by omega)
  have t27 : ((((y + x) + (a - 1)) % 2) = 0) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf49 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : (y ≤ a)) (b6 : (a ≤ y)) (b7 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (x = y) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf50 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : (y ≤ a)) (b6 : ¬(a ≤ y)) (b7 : (((a - 1) - x) ≤ y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (x ≤ b) = True := eq_true (by omega)
  have t4 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t6 : (((a - 1) - y) ≤ x) = True := eq_true (by omega)
  have t7 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : ((((x + y) + (a - 1)) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf51 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : (y ≤ a)) (b6 : ¬(a ≤ y)) (b7 : ¬(((a - 1) - x) ≤ y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x = a) = False := eq_false (by omega)
  have t3 : (x = b) = False := eq_false (by omega)
  have t4 : (x > 0) = False := eq_false (by omega)
  have t5 : (x ≤ a) = True := eq_true (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y = a) = False := eq_false (by omega)
  have t8 : (y = b) = False := eq_false (by omega)
  have t9 : (y ≤ a) = True := eq_true (by omega)
  have t10 : (y ≤ b) = True := eq_true (by omega)
  have t11 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t12 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t13 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t14 : (x = (a - 1)) = False := eq_false (by omega)
  have t15 : (x = (b - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t17 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t18 : (y = (a - 1)) = False := eq_false (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((a - 1) - x) ≤ y) = False := eq_false (by omega)
  have t23 : (((a - 1) - y) ≤ x) = False := eq_false (by omega)
  have t24 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t25 : (((x + y) + 2) ≤ a) = True := eq_true (by omega)
  have t26 : ((a - x) ≤ (y - 1)) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf52 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : ¬(y ≤ a)) (b6 : (y ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (x = y) = False := eq_false (by omega)
  have t3 : (y ≤ b) = True := eq_true (by omega)
  have t4 : ((y - x) ≤ a) = False := eq_false (by omega)
  have t5 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t6 : (((a - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t7 : (((a - 1) - x) ≤ y) = True := eq_true (by omega)
  have t8 : (((x + (a - 1)) + 2) ≤ y) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf53 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : (y > 0)) (b5 : ¬(y ≤ a)) (b6 : ¬(y ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = True := eq_true (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf54 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : ¬(y > 0)) (b5 : (((a - 1) - x) ≤ y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ b) = True := eq_true (by omega)
  have t4 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t5 : (((a - 1) + 2) ≤ b) = True := eq_true (by omega)
  have t6 : (((a - 1) - y) ≤ x) = True := eq_true (by omega)
  have t7 : (((x + y) + 2) ≤ a) = False := eq_false (by omega)
  have t8 : ((((a + x) + y) % 2) = 0) = False := eq_false (by omega)
  have t9 : ((((x + y) + (a - 1)) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf55 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : (a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x > 0)) (b4 : ¬(y > 0)) (b5 : ¬(((a - 1) - x) ≤ y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = True := eq_true (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x = a) = False := eq_false (by omega)
  have t3 : (x = b) = False := eq_false (by omega)
  have t4 : (x > 0) = False := eq_false (by omega)
  have t5 : (x ≤ a) = True := eq_true (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y = a) = False := eq_false (by omega)
  have t8 : (y = b) = False := eq_false (by omega)
  have t9 : (y > 0) = False := eq_false (by omega)
  have t10 : (y ≤ a) = True := eq_true (by omega)
  have t11 : (y ≤ b) = True := eq_true (by omega)
  have t12 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t13 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t14 : (x = (a - 1)) = False := eq_false (by omega)
  have t15 : (x = (b - 1)) = False := eq_false (by omega)
  have t16 : (x ≤ (a - 1)) = True := eq_true (by omega)
  have t17 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t18 : (y = (a - 1)) = False := eq_false (by omega)
  have t19 : (y = (b - 1)) = False := eq_false (by omega)
  have t20 : (y ≤ (a - 1)) = True := eq_true (by omega)
  have t21 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t22 : (((a - 1) - x) ≤ y) = False := eq_false (by omega)
  have t23 : (((a - 1) - y) ≤ x) = False := eq_false (by omega)
  have t24 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t25 : (((x + y) + 2) ≤ a) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf56 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : (x ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (b ≤ x) = True := eq_true (by omega)
  have t5 : (x < y) = False := eq_false (by omega)
  have t6 : (x = y) = True := eq_true (by omega)
  have t7 : (x ≤ a) = False := eq_false (by omega)
  have t8 : (x ≤ b) = True := eq_true (by omega)
  have t9 : (y < x) = False := eq_false (by omega)
  have t10 : (y ≤ a) = False := eq_false (by omega)
  have t11 : (y ≤ b) = True := eq_true (by omega)
  have t12 : ((b - 1) = x) = False := eq_false (by omega)
  have t13 : ((b - 1) = y) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ y) = False := eq_false (by omega)
  have t15 : ((y + 2) ≤ x) = False := eq_false (by omega)
  have t16 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t17 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t18 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t19 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t20 : (((x - 1) + 2) ≤ b) = False := eq_false (by omega)
  have t21 : (((y - 1) + 2) ≤ b) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf57 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : (b ≤ x)) (b3 : (x = y)) (b4 : ¬(x ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (b ≤ x) = True := eq_true (by omega)
  have t5 : (x < y) = False := eq_false (by omega)
  have t6 : (x = y) = True := eq_true (by omega)
  have t7 : (x ≤ a) = False := eq_false (by omega)
  have t8 : (x ≤ b) = False := eq_false (by omega)
  have t9 : (y < x) = False := eq_false (by omega)
  have t10 : (y ≤ a) = False := eq_false (by omega)
  have t11 : (y ≤ b) = False := eq_false (by omega)
  have t12 : ((b - 1) = x) = False := eq_false (by omega)
  have t13 : ((b - 1) = y) = False := eq_false (by omega)
  have t14 : ((x + 2) ≤ y) = False := eq_false (by omega)
  have t15 : ((y + 2) ≤ x) = False := eq_false (by omega)
  have t16 : (x ≤ (b - 1)) = False := eq_false (by omega)
  have t17 : (x ≤ (y - 1)) = False := eq_false (by omega)
  have t18 : (y ≤ (b - 1)) = False := eq_false (by omega)
  have t19 : (y ≤ (x - 1)) = False := eq_false (by omega)
  have t20 : (((x - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t21 : (((y - 1) + 2) ≤ x) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf58 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : (b ≤ x)) (b3 : ¬(x = y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (x = y) = False := eq_false (by omega)
  have t2 : (x ≤ a) = False := eq_false (by omega)
  have t3 : (y > 0) = True := eq_true (by omega)
  have t4 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t5 : (b ≤ (y - 1)) = True := eq_true (by omega)
  have t6 : (x ≤ (y - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf59 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : (x < y)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a > 0) = False := eq_false (by omega)
  have t2 : (x < b) = True := eq_true (by omega)
  have t3 : (x < k) = True := eq_true (by omega)
  have t4 : (x < y) = True := eq_true (by omega)
  have t5 : (x = y) = False := eq_false (by omega)
  have t6 : ((y - x) ≤ a) = False := eq_false (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
end ExactTwo

namespace ExactTwo
set_option maxHeartbeats 300000 in
theorem Sleaf60 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : (x ≤ a)) (b5 : ((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x < y) = False := eq_false (by omega)
  have t3 : (x > 0) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : (y < x) = False := eq_false (by omega)
  have t6 : (y > 0) = False := eq_false (by omega)
  have t7 : (y ≤ a) = True := eq_true (by omega)
  have t8 : ((b - 1) < x) = False := eq_false (by omega)
  have t9 : ((b - 1) < y) = False := eq_false (by omega)
  have t10 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t11 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t12 : (x = (b - 1)) = False := eq_false (by omega)
  have t13 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t14 : (y = (b - 1)) = False := eq_false (by omega)
  have t15 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t16 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t17 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf61 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : (x ≤ a)) (b5 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (b ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf62 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (x < y) = False := eq_false (by omega)
  have t5 : (x ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y < x) = False := eq_false (by omega)
  have t8 : (y ≤ a) = False := eq_false (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t11 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t12 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t13 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t14 : (x = (b - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t16 : (y = (b - 1)) = False := eq_false (by omega)
  have t17 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t18 : (((b - 1) + 2) ≤ x) = False := eq_false (by omega)
  have t19 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t20 : ((x - a) ≤ (y - 1)) = False := eq_false (by omega)
  have t21 : ((y - a) ≤ (x - 1)) = False := eq_false (by omega)
  have t22 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf63 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ a) = False := eq_false (by omega)
  have t4 : (x ≤ y) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
end ExactTwo

namespace ExactTwo
theorem correctC (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  by_cases b0 : (a > 0)
  · by_cases b1 : (a = b)
    · by_cases b2 : (a = d)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf0 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Cleaf1 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (d ≤ x)
        · exact Cleaf2 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · by_cases b6 : ((a + b) ≤ x)
              · exact Cleaf3 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf4 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf5 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · exact Cleaf6 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((((x + a) + b) % 2) = 0)
            · exact Cleaf7 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Cleaf8 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (b < d)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf9 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · by_cases b6 : ((a + b) ≤ x)
              · exact Cleaf10 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf11 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf12 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · exact Cleaf13 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((b - a) ≤ x)
            · by_cases b6 : (x ≤ (a - 1))
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf14 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf15 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf16 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf17 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · by_cases b6 : (x ≤ (a - 1))
              · exact Cleaf18 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · exact Cleaf19 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
      · by_cases b3 : (d ≤ x)
        · exact Cleaf20 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (x ≤ (a - 1))
          · exact Cleaf21 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Cleaf22 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
  · by_cases b1 : (b < d)
    · by_cases b2 : (a = b)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf23 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : ((x + 2) ≤ d)
          · exact Cleaf24 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Cleaf25 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
      · by_cases b3 : (d ≤ x)
        · exact Cleaf26 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · exact Cleaf27 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Cleaf28 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · exact Cleaf29 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
    · by_cases b2 : (b > 0)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf30 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Cleaf31 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · exact Cleaf32 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2
end ExactTwo

namespace ExactTwo
theorem correctS (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  by_cases b0 : (a = b)
  · by_cases b1 : (a > 0)
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ a)
          · exact Sleaf0 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf1 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf2 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x > 0)
        · by_cases b4 : (y < a)
          · exact Sleaf3 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · by_cases b5 : (y ≤ a)
            · exact Sleaf4 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf5 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
        · by_cases b4 : (y < a)
          · exact Sleaf6 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · by_cases b5 : (y ≤ a)
            · exact Sleaf7 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf8 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (x = y)
      · by_cases b3 : (x > 0)
        · exact Sleaf9 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Sleaf10 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · exact Sleaf11 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2
  · by_cases b1 : (a > 0)
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ b)
          · exact Sleaf12 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf13 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf14 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x > 0)
        · by_cases b4 : (x ≤ a)
          · by_cases b5 : (x = a)
            · by_cases b6 : ((y + 2) ≤ b)
              · by_cases b7 : (y ≤ a)
                · by_cases b8 : ((((a + x) + y) % 2) = 0)
                  · exact Sleaf15 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf16 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : ((y - x) ≤ a)
                  · by_cases b9 : ((y - (a - 1)) ≤ x)
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf17 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf18 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · exact Sleaf19 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf20 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
              · by_cases b7 : (y ≤ a)
                · exact Sleaf21 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · by_cases b8 : (y ≤ b)
                  · by_cases b9 : (y < b)
                    · exact Sleaf22 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf23 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf24 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
            · by_cases b6 : (y ≤ a)
              · by_cases b7 : (a ≤ y)
                · by_cases b8 : ((y + 2) ≤ b)
                  · by_cases b9 : ((((a + x) + y) % 2) = 0)
                    · exact Sleaf25 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf26 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf27 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : (((a - 1) - x) ≤ y)
                  · by_cases b9 : ((a - x) ≤ (y - 1))
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf28 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf29 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf30 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf31 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                  · exact Sleaf32 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
              · by_cases b7 : ((y + 2) ≤ b)
                · by_cases b8 : ((y - x) ≤ a)
                  · by_cases b9 : ((y - (a - 1)) ≤ x)
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf33 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf34 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · exact Sleaf35 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf36 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : (y ≤ b)
                  · by_cases b9 : (y < b)
                    · exact Sleaf37 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf38 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf39 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
          · by_cases b5 : ((y + 2) ≤ b)
            · by_cases b6 : ((y - x) ≤ a)
              · by_cases b7 : ((y - (a - 1)) ≤ x)
                · by_cases b8 : ((((a + x) + y) % 2) = 0)
                  · exact Sleaf40 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf41 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · exact Sleaf42 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · exact Sleaf43 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
            · by_cases b6 : (y ≤ b)
              · by_cases b7 : (x < y)
                · by_cases b8 : (y < b)
                  · exact Sleaf44 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf45 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · exact Sleaf46 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · exact Sleaf47 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
        · by_cases b4 : (y > 0)
          · by_cases b5 : (y ≤ a)
            · by_cases b6 : (a ≤ y)
              · by_cases b7 : ((y + 2) ≤ b)
                · exact Sleaf48 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Sleaf49 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · by_cases b7 : (((a - 1) - x) ≤ y)
                · exact Sleaf50 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Sleaf51 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · by_cases b6 : (y ≤ b)
              · exact Sleaf52 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · exact Sleaf53 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
          · by_cases b5 : (((a - 1) - x) ≤ y)
            · exact Sleaf54 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf55 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ b)
          · exact Sleaf56 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf57 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf58 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x < y)
        · exact Sleaf59 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (x ≤ a)
          · by_cases b5 : ((y + 2) ≤ b)
            · exact Sleaf60 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf61 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((y + 2) ≤ b)
            · exact Sleaf62 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf63 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
end ExactTwo

namespace ExactTwo
open OMA.S_oeis_a347637
open PebblingLift PebbleDP

def CB (k x a b d : ℕ) : Position := ![2*(k+1)+x,a,b,d]
def SB (k x y a b : ℕ) : Position := ![k+1+x,k+1+y,a,b]
def PB (k u t p q : ℕ) : Position := ![k+1+u,k+t,p,q]
def AB (k u v a b : ℕ) : Position := ![2*k+1+v,u,a,b]

def total (c : Position) : ℕ := c 0+c 1+c 2+c 3

theorem Cchildren (k x a b d : ℕ) (ha : a≤k) (hb : b≤k) (hd : d≤k) :
    nextWins k (CB k x a b d)=true ↔ nextWins k (PB k x a b d)=false ∨ nextWins k (PB k x b a d)=false ∨ nextWins k (PB k x d a b)=false := by
  have e0 : nextWins k (move k (CB k x a b d) 0 1) = nextWins k (PB k x a b d) := by
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 1 = (PB k x a b d) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e1 : nextWins k (move k (CB k x a b d) 0 2) = nextWins k (PB k x b a d) := by
    let f : Fin 4 → Fin 4 := ![0,2,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 2 = (PB k x b a d) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e2 : nextWins k (move k (CB k x a b d) 0 3) = nextWins k (PB k x d a b) := by
    let f : Fin 4 → Fin 4 := ![0,2,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 3 = (PB k x d a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  rw [winning_move]
  constructor
  · rintro ⟨i,j,ij,legal,lose⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | skip
    all_goals first | (simp [CB] at legal; omega) | skip
    · change nextWins k (move k (CB k x a b d) 0 1) = false at lose
      rw [e0] at lose
      exact Or.inl lose
    · change nextWins k (move k (CB k x a b d) 0 2) = false at lose
      rw [e1] at lose
      exact Or.inr (Or.inl lose)
    · change nextWins k (move k (CB k x a b d) 0 3) = false at lose
      rw [e2] at lose
      exact Or.inr (Or.inr (lose))
  · intro h
    rcases h with h|h|h
    · exact ⟨0,1,by decide,by simp [CB] <;> omega,e0.trans h⟩
    · exact ⟨0,2,by decide,by simp [CB] <;> omega,e1.trans h⟩
    · exact ⟨0,3,by decide,by simp [CB] <;> omega,e2.trans h⟩
theorem Schildren (k x y a b : ℕ) (ha : a≤k) (hb : b≤k) :
    nextWins k (SB k x y a b)=true ↔ nextWins k (AB k x y a b)=false ∨ nextWins k (PB k y a x b)=false ∨ nextWins k (PB k y b x a)=false ∨ nextWins k (AB k y x a b)=false ∨ nextWins k (PB k x a y b)=false ∨ nextWins k (PB k x b y a)=false := by
  have e0 : nextWins k (move k (SB k x y a b) 0 1) = nextWins k (AB k x y a b) := by
    let f : Fin 4 → Fin 4 := ![1,0,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 1 = (AB k x y a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e1 : nextWins k (move k (SB k x y a b) 0 2) = nextWins k (PB k y a x b) := by
    let f : Fin 4 → Fin 4 := ![2,0,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 2 = (PB k y a x b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e2 : nextWins k (move k (SB k x y a b) 0 3) = nextWins k (PB k y b x a) := by
    let f : Fin 4 → Fin 4 := ![2,0,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 3 = (PB k y b x a) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e3 : nextWins k (move k (SB k x y a b) 1 0) = nextWins k (AB k y x a b) := by
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 0 = (AB k y x a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e4 : nextWins k (move k (SB k x y a b) 1 2) = nextWins k (PB k x a y b) := by
    let f : Fin 4 → Fin 4 := ![0,2,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 2 = (PB k x a y b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e5 : nextWins k (move k (SB k x y a b) 1 3) = nextWins k (PB k x b y a) := by
    let f : Fin 4 → Fin 4 := ![0,2,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 3 = (PB k x b y a) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  rw [winning_move]
  constructor
  · rintro ⟨i,j,ij,legal,lose⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | skip
    all_goals first | (simp [SB] at legal; omega) | skip
    · change nextWins k (move k (SB k x y a b) 0 1) = false at lose
      rw [e0] at lose
      exact Or.inl lose
    · change nextWins k (move k (SB k x y a b) 0 2) = false at lose
      rw [e1] at lose
      exact Or.inr (Or.inl lose)
    · change nextWins k (move k (SB k x y a b) 0 3) = false at lose
      rw [e2] at lose
      exact Or.inr (Or.inr (Or.inl lose))
    · change nextWins k (move k (SB k x y a b) 1 0) = false at lose
      rw [e3] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inl lose)))
    · change nextWins k (move k (SB k x y a b) 1 2) = false at lose
      rw [e4] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl lose))))
    · change nextWins k (move k (SB k x y a b) 1 3) = false at lose
      rw [e5] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lose)))))
  · intro h
    rcases h with h|h|h|h|h|h
    · exact ⟨0,1,by decide,by simp [SB] <;> omega,e0.trans h⟩
    · exact ⟨0,2,by decide,by simp [SB] <;> omega,e1.trans h⟩
    · exact ⟨0,3,by decide,by simp [SB] <;> omega,e2.trans h⟩
    · exact ⟨1,0,by decide,by simp [SB] <;> omega,e3.trans h⟩
    · exact ⟨1,2,by decide,by simp [SB] <;> omega,e4.trans h⟩
    · exact ⟨1,3,by decide,by simp [SB] <;> omega,e5.trans h⟩
end ExactTwo

namespace ExactTwo
open OMA.S_oeis_a347637
open PebblingLift PebbleDP

def ColClass (k N : ℕ) : Prop :=
  ∀ x a b d : ℕ, x≤k → a≤k → b≤k → d≤k → a≤b → b≤d → total (CB k x a b d)=N →
    (nextWins k (CB k x a b d)=false ↔ C x a b d)
def SplitClass (k N : ℕ) : Prop :=
  ∀ x y a b : ℕ, x≤k → y≤k → a≤k → b≤k → x≤y → a≤b → total (SB k x y a b)=N →
    (nextWins k (SB k x y a b)=false ↔ S x y a b)

def Before (k N : ℕ) : Prop := ∀ M<N, ColClass k M ∧ SplitClass k M

theorem looseC {k N : ℕ} (prev : Before k N) (x p a b : ℕ) (hx : x≤k) (hp : p≤k) (ha : a≤k) (hb : b≤k) (hab : a≤b) (lower : total (CB k x p a b)<N) :
    nextWins k (CB k x p a b)=false ↔ CI x p a b := by
  by_cases h0 : p≤a
  · have low : total (CB k x p a b) < N := by simp [total,CB] at lower ⊢; omega
    have h := (prev _ low).1 x p a b hx hp ha hb (by omega) (by omega) rfl
    simpa (disch := omega) only [CI,if_pos,if_neg] using h
  · by_cases h1 : p≤b
    · let f : Fin 4 → Fin 4 := ![0,2,1,3]
      let e := Equiv.ofBijective f (by decide)
      have q : CB k x p a b = (CB k x a p b) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [q,nextWins_perm]
      have low : total (CB k x a p b) < N := by simp [total,CB] at lower ⊢; omega
      have h := (prev _ low).1 x a p b hx ha hp hb (by omega) (by omega) rfl
      simpa (disch := omega) only [CI,if_pos,if_neg] using h
    · let f : Fin 4 → Fin 4 := ![0,3,1,2]
      let e := Equiv.ofBijective f (by decide)
      have q : CB k x p a b = (CB k x a b p) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [q,nextWins_perm]
      have low : total (CB k x a b p) < N := by simp [total,CB] at lower ⊢; omega
      have h := (prev _ low).1 x a b p hx ha hb hp (by omega) (by omega) rfl
      simpa (disch := omega) only [CI,if_pos,if_neg] using h
theorem looseS {k N : ℕ} (prev : Before k N) (x y a b : ℕ) (hx : x≤k) (hy : y≤k) (ha : a≤k) (hb : b≤k) (lower : total (SB k x y a b)<N) :
    nextWins k (SB k x y a b)=false ↔ SI x y a b := by
  by_cases h0 : x≤y
  · by_cases h1 : a≤b
    · have low : total (SB k x y a b) < N := by simp [total,SB] at lower ⊢; omega
      have h := (prev _ low).2 x y a b hx hy ha hb (by omega) (by omega) rfl
      simpa (disch := omega) only [SI,min_def,max_def,if_pos,if_neg] using h
    · let f : Fin 4 → Fin 4 := ![0,1,3,2]
      let e := Equiv.ofBijective f (by decide)
      have q : SB k x y a b = (SB k x y b a) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [q,nextWins_perm]
      have low : total (SB k x y b a) < N := by simp [total,SB] at lower ⊢; omega
      have h := (prev _ low).2 x y b a hx hy hb ha (by omega) (by omega) rfl
      simpa (disch := omega) only [SI,min_def,max_def,if_pos,if_neg] using h
  · by_cases h1 : a≤b
    · let f : Fin 4 → Fin 4 := ![1,0,2,3]
      let e := Equiv.ofBijective f (by decide)
      have q : SB k x y a b = (SB k y x a b) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [q,nextWins_perm]
      have low : total (SB k y x a b) < N := by simp [total,SB] at lower ⊢; omega
      have h := (prev _ low).2 y x a b hy hx ha hb (by omega) (by omega) rfl
      simpa (disch := omega) only [SI,min_def,max_def,if_pos,if_neg] using h
    · let f : Fin 4 → Fin 4 := ![1,0,3,2]
      let e := Equiv.ofBijective f (by decide)
      have q : SB k x y a b = (SB k y x b a) ∘ e := by
        funext i; fin_cases i <;> rfl
      rw [q,nextWins_perm]
      have low : total (SB k y x b a) < N := by simp [total,SB] at lower ⊢; omega
      have h := (prev _ low).2 y x b a hy hx hb ha (by omega) (by omega) rfl
      simpa (disch := omega) only [SI,min_def,max_def,if_pos,if_neg] using h

lemma single_original (k x a b d : ℕ) (hx : x≤k) (ha : a≤k) (hb : b≤k) (hd : d≤k) :
    nextWins k ![k+1+x,a,b,d]=false ↔ Solo x a b d := by
  let c : Position := ![k+1+x,a,b,d]
  have hh := one_token_iff k c 0 (by simp [c]) (by simp [c]; omega) (by
    intro i hi; fin_cases i <;> simp_all [c])
  change nextWins k c=false ↔ _
  rw [hh]
  constructor
  · intro h
    have h1:=h 1 (by decide); have h2:=h 2 (by decide); have h3:=h 3 (by decide)
    simp [c] at h1 h2 h3
    unfold Solo
    exact_mod_cast (And.intro h1 (And.intro h2 h3))
  · rintro ⟨h1,h2,h3⟩ i hi
    fin_cases i <;> simp_all [c] <;> omega

lemma passive_loss {k N : ℕ} (prev : Before k N) (u t p q : ℕ) (hu:u≤k) (ht:t≤k) (hp:p≤k) (hq:q≤k)
    (low : total (PB k u t p q)<N) : nextWins k (PB k u t p q)=false ↔ toPassive k u t p q := by
  by_cases pos : 0<t
  · have eq : PB k u t p q = SB k u (t-1) p q := by funext i; fin_cases i <;> simp [PB,SB] <;> omega
    rw [eq] at low ⊢
    have h := looseS prev u (t-1) p q hu (by omega) hp hq low
    have ht' : 0 < (t:ℤ) := by omega
    simpa only [toPassive,if_pos ht',Nat.cast_sub (show 1≤t by omega),Nat.cast_one] using h
  · have : t=0 := by omega
    subst t
    simpa [PB,toPassive] using single_original k u k p q hu (le_refl _) hp hq

lemma active_loss {k N : ℕ} (prev : Before k N) (u v a b : ℕ) (hu:u≤k) (hv:v≤k) (ha:a≤k) (hb:b≤k)
    (hab : a≤b) (low : total (AB k u v a b)<N) : nextWins k (AB k u v a b)=false ↔ toActive u v a b := by
  by_cases pos : 0<v
  · have eq : AB k u v a b = CB k (v-1) u a b := by funext i; fin_cases i <;> simp [AB,CB] <;> omega
    rw [eq] at low ⊢
    have h := looseC prev (v-1) u a b (by omega) hu ha hb hab low
    have hv' : 0 < (v:ℤ) := by omega
    simpa only [toActive,hv',true_and,Nat.cast_sub (show 1≤v by omega),Nat.cast_one] using h
  · have : v=0 := by omega
    subst v
    have eq : AB k u 0 a b = ![k+1+k,u,a,b] := by funext i; fin_cases i <;> simp [AB] <;> omega
    rw [eq,single_original k k u a b (le_refl _) hu ha hb]
    simp [toActive,Solo]; omega

theorem both (k : ℕ) : ∀ N : ℕ, ColClass k N ∧ SplitClass k N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N prev =>
    constructor
    · intro x a b d hx ha hb hd h1 h2 totalEq
      have rule := Cchildren k x a b d ha hb hd
      have q0 := passive_loss prev x a b d hx ha hb hd (by simp [total,CB,PB,AB] at totalEq ⊢; omega)
      have q1 := passive_loss prev x b a d hx hb ha hd (by simp [total,CB,PB,AB] at totalEq ⊢; omega)
      have q2 := passive_loss prev x d a b hx hd ha hb (by simp [total,CB,PB,AB] at totalEq ⊢; omega)
      rw [q0,q1,q2] at rule
      have ar := correctC k x a b d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [ar]
      exact (show _ ↔ ¬(nextWins k (CB k x a b d))=true from by simp).trans (not_congr rule)
    · intro x y a b hx hy ha hb h1 h2 totalEq
      have rule := Schildren k x y a b ha hb
      have q0 := active_loss prev x y a b hx hy ha hb h2 (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      have q1 := passive_loss prev y a x b hy ha hx hb (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      have q2 := passive_loss prev y b x a hy hb hx ha (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      have q3 := active_loss prev y x a b hy hx ha hb h2 (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      have q4 := passive_loss prev x a y b hx ha hy hb (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      have q5 := passive_loss prev x b y a hx hb hy ha (by simp [total,SB,PB,AB] at totalEq ⊢; omega)
      rw [q0,q1,q2,q3,q4,q5] at rule
      have ar := correctS k x y a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [ar]
      exact (show _ ↔ ¬(nextWins k (SB k x y a b))=true from by simp).trans (not_congr rule)

theorem col_loses_iff (k x a b d : ℕ) (_hk : 0<k) (hx : x≤k) (ha : a≤k) (hb : b≤k) (hd : d≤k) (ord1 : a≤b) (ord2 : b≤d) :
    nextWins k ![2*(k+1)+x,a,b,d]=false ↔ C x a b d := (both k _).1 _ _ _ _ hx ha hb hd ord1 ord2 rfl

theorem split_loses_iff (k x y a b : ℕ) (_hk : 0<k) (hx:x≤k) (hy:y≤k) (ha:a≤k) (hb:b≤k) (active:x≤y) (passive:a≤b) :
    nextWins k ![k+1+x,k+1+y,a,b]=false ↔ S x y a b := (both k _).2 _ _ _ _ hx hy ha hb active passive rfl

end ExactTwo
