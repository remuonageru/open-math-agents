import Mathlib

/-! Six symbolic coordinates are the four source remainders, k and zero.
Every subsequent remainder is a source coordinate plus an integer offset. -/
namespace Q4Certificate

abbrev Vars := Fin 6 → ℤ
structure Guard where
  left : Fin 6
  right : Fin 6
  ceiling : ℤ
  deriving DecidableEq, Repr

def Guard.holds (g : Guard) (v : Vars) : Prop := v g.left - v g.right ≤ g.ceiling
instance (g : Guard) (v : Vars) : Decidable (g.holds v) := Int.decLe ..

def Guard.neg (g : Guard) : Guard := ⟨g.right, g.left, -g.ceiling-1⟩
@[simp] theorem Guard.holds_neg (g : Guard) (v : Vars) : g.neg.holds v ↔ ¬g.holds v := by
  simp only [Guard.holds,Guard.neg];omega

/-- A cell is a conjunction of difference bounds. `none` imposes no bound. -/
abbrev Matrix := Fin 6 → Fin 6 → Option ℤ

def Holds (M : Matrix) (v : Vars) := ∀ i j b, M i j=some b → v i-v j≤b

def tight : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def add : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (a+b)
  | _, _ => none

private theorem tight_valid (a b : Option ℤ) (x t : ℤ)
    (h : ∀ c,a=some c → x≤c) (h' : ∀ c,b=some c → x≤c) (ht : tight a b=some t) : x≤t := by
  cases a with
  | none => exact h' _ ht
  | some a => cases b with
    | none => exact h _ ht
    | some b =>
      simp only [tight,Option.some.injEq] at ht
      subst t;exact le_min (h a rfl) (h' b rfl)

def through (M : Matrix) (p : Fin 6) : Matrix := fun i j =>
  tight (M i j) (add (M i p) (M p j))

theorem through_valid {M : Matrix} {v : Vars} (h : Holds M v) (p : Fin 6) : Holds (through M p) v := by
  intro i j t ht
  exact tight_valid _ _ _ _ (h i j) (by
    intro c hc
    cases h1 : M i p with
    | none => simp [add,h1] at hc
    | some a => cases h2 : M p j with
      | none => simp [add,h1,h2] at hc
      | some b =>
        simp only [h1,h2,add,Option.some.injEq] at hc
        have := h i p _ h1;have := h p j _ h2;omega) ht

/-- Floyd–Warshall relaxation over all coordinates. -/
def close (M : Matrix) : Matrix := (List.finRange 6).foldl through M

theorem close_valid {M : Matrix} {v : Vars} (h : Holds M v) : Holds (close M) v := by
  have loop (xs : List (Fin 6)) : ∀ A, Holds A v → Holds (xs.foldl through A) v := by
    induction xs with
    | nil => exact fun _ ha => ha
    | cons p ps ih => exact fun A ha => ih _ (through_valid ha p)
  exact loop _ _ h

def assume (M : Matrix) (g : Guard) : Matrix := fun i j =>
  if i=g.left ∧ j=g.right then tight (M i j) (some g.ceiling) else M i j

theorem assume_valid {M : Matrix} {v : Vars} (h : Holds M v) (g : Guard) (hg : g.holds v) :
    Holds (assume M g) v := by
  intro i j b hb
  unfold assume at hb
  split at hb
  · rename_i a;obtain ⟨rfl,rfl⟩ := a
    apply tight_valid _ _ _ _ (h _ _) _ hb
    intro c hc; cases hc; exact hg
  · exact h i j b hb

def forced (M : Matrix) (g : Guard) : Bool :=
  match M g.left g.right with
  | none => false
  | some b => decide (b≤g.ceiling)

theorem forced_sound {M : Matrix} {v : Vars} (h : Holds M v) {g : Guard} (hf : forced M g=true) : g.holds v := by
  unfold forced at hf
  cases hb : M g.left g.right with
  | none => simp [hb] at hf
  | some b =>
    simp [hb] at hf
    exact (h _ _ _ hb).trans hf

inductive Tree (α : Type) where
  | leaf (a : α)
  | branch (g : Guard) (yes no : Tree α)

def Tree.eval {α : Type} (t : Tree α) (v : Vars) : α := match t with
  | .leaf x => x
  | .branch g y n => if g.holds v then y.eval v else n.eval v

/-- Remove impossible sort and borrowing alternatives, preserving their original value. -/
def Tree.trim {α : Type} (t : Tree α) (M : Matrix) : Tree α := match t with
  | .leaf x => .leaf x
  | .branch g y n =>
    if forced M g then y.trim M else if forced M g.neg then n.trim M else
      .branch g (y.trim (close (assume M g))) (n.trim (close (assume M g.neg)))

theorem Tree.eval_trim {α : Type} (t : Tree α) (v : Vars) {M : Matrix} (h : Holds M v) :
    (t.trim M).eval v=t.eval v := by
  induction t generalizing M with
  | leaf x => rfl
  | branch g y n iy ineg =>
    unfold Tree.trim
    by_cases hp : forced M g=true
    · simp only [hp,if_true,Tree.eval,if_pos (forced_sound h hp)]
      exact iy h
    · by_cases hn : forced M g.neg=true
      · have hz := (Guard.holds_neg g v).mp (forced_sound h hn)
        simp only [hp,if_false,hn,if_true,Tree.eval,if_neg hz]
        exact ineg h
      · simp only [hp,hn,Bool.false_eq_true,if_false,Tree.eval]
        by_cases hg : g.holds v
        · simp only [if_pos hg];exact iy (close_valid (assume_valid h g hg))
        · simp only [if_neg hg];exact ineg (close_valid (assume_valid h g.neg ((Guard.holds_neg g v).mpr hg)))

end Q4Certificate
#print axioms Q4Certificate.Tree.eval_trim
