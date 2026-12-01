import ArithC
import ArithS
import TwoMoves
import OneToken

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
