import H4Sort

namespace PebbleH4

/-- The value is `constant + first*x + second*y` for nonnegative `x,y`. -/
abbrev Aff := ℤ × ℤ × ℤ
def one : Aff := (1,0,0)
def kval : Aff := (9,2,0)
def tval : Aff := (0,0,1)

def ev (x y : ℕ) : Aff →+ ℤ where
  toFun f := f.1+f.2.1*x+f.2.2*y
  map_zero' := by simp
  map_add' f g := by simp; ring

@[simp] lemma ev_one (x y : ℕ) : ev x y one = 1 := by simp [ev,one]
@[simp] lemma ev_kval (x y : ℕ) : ev x y kval = 9+2*x := by simp [ev,kval]
@[simp] lemma ev_tval (x y : ℕ) : ev x y tval = y := by simp [ev,tval]

def alwaysGE (f : Aff) : Bool := decide (0≤f.1) && decide (0≤f.2.1) && decide (0≤f.2.2)
def alwaysGT (f : Aff) : Bool := decide (0<f.1) && decide (0≤f.2.1) && decide (0≤f.2.2)

lemma alwaysGE_sound {f : Aff} (h : alwaysGE f = true) (x y : ℕ) : 0 ≤ ev x y f := by
  simp [alwaysGE] at h
  rcases h with ⟨⟨ha,hb⟩,hc⟩
  simp only [ev,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  positivity
lemma alwaysGT_sound {f : Aff} (h : alwaysGT f = true) (x y : ℕ) : 0 < ev x y f := by
  simp [alwaysGT] at h
  rcases h with ⟨⟨ha,hb⟩,hc⟩
  simp only [ev,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  positivity

def cmpAff (z : Board Aff) (i j : Fin 4) : Option (Board Aff) :=
  if alwaysGE (z i-z j) then some (z ∘ Equiv.swap i j)
  else if alwaysGE (z j-z i) then some z
  else none

lemma cmpAff_sound (z z' : Board Aff) (i j : Fin 4) (h : cmpAff z i j = some z') (x y : ℕ) :
    ev x y ∘ z' = step (ev x y ∘ z) i j := by
  unfold cmpAff at h
  split at h
  · rename_i hi
    obtain rfl := Option.some.inj h
    have order := alwaysGE_sound hi x y
    rw [map_sub] at order
    by_cases eq : ev x y (z i) = ev x y (z j)
    · unfold step; rw [if_pos (by simpa [eq])]
      funext w
      by_cases wi : w=i
      · subst w; simp [eq]
      · by_cases wj : w=j
        · subst w; simp [eq]
        · simp [Equiv.swap_apply_of_ne_of_ne wi wj]
    · unfold step; rw [if_neg (by simp [Function.comp_def]; omega)]; rfl
  · split at h
    · rename_i hj
      obtain rfl := Option.some.inj h
      have order := alwaysGE_sound hj x y
      rw [map_sub] at order
      unfold step; rw [if_pos (by simp [Function.comp_def]; omega)]
    · contradiction

def sortAff (z : Board Aff) : Option (Board Aff) := do
  let z ← cmpAff z 0 1
  let z ← cmpAff z 2 3
  let z ← cmpAff z 0 2
  let z ← cmpAff z 1 3
  cmpAff z 1 2

lemma sortAff_sound (z t : Board Aff) (h : sortAff z = some t) (x y : ℕ) :
    ev x y ∘ t = zsort (ev x y ∘ z) := by
  unfold sortAff at h
  obtain ⟨z1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z3,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z4,h4,h⟩ := Option.bind_eq_some_iff.mp h
  rw [cmpAff_sound _ _ _ _ h,cmpAff_sound _ _ _ _ h4,cmpAff_sound _ _ _ _ h3,cmpAff_sound _ _ _ _ h2,cmpAff_sound _ _ _ _ h1]
  rfl

inductive Atom (R : Type*) where
  | eq (x y : R)
  | le (x y : R)

def Atom.Mean : Atom ℤ → Prop
  | .eq x y => x=y
  | .le x y => x≤y

def Atom.map {R S : Type*} (f : R→S) : Atom R → Atom S
  | .eq x y => .eq (f x) (f y)
  | .le x y => .le (f x) (f y)

def Atom.yes : Atom Aff → Bool
  | .eq a b => decide (a=b)
  | .le a b => alwaysGE (b-a)

def Atom.no : Atom Aff → Bool
  | .eq a b => alwaysGT (a-b) || alwaysGT (b-a)
  | .le a b => alwaysGT (a-b)

lemma atom_yes {at' : Atom Aff} (h : at'.yes = true) (x y : ℕ) : (at'.map (ev x y)).Mean := by
  cases at' with
  | eq f g => change ev x y f = ev x y g; exact congrArg (ev x y) (of_decide_eq_true h)
  | le f g => have a := alwaysGE_sound h x y; rw [map_sub] at a; change ev x y f ≤ ev x y g; omega

lemma atom_no {at' : Atom Aff} (h : at'.no = true) (x y : ℕ) : ¬(at'.map (ev x y)).Mean := by
  cases at' with
  | eq f g =>
    simp only [Atom.no,Bool.or_eq_true] at h
    rcases h with h|h <;> have a := alwaysGT_sound h x y <;> rw [map_sub] at a <;>
      change ev x y f ≠ ev x y g <;> omega
  | le f g => have a := alwaysGT_sound h x y; rw [map_sub] at a; change ¬ev x y f ≤ ev x y g; omega

open Atom in
def clauses {R : Type*} [AddCommGroup R] (k s : R) (z : Board R) : List (List (Atom R)) :=
  let a:=z 0; let b:=z 1; let c:=z 2; let d:=z 3; let tot:=a+b+c+d
  let l1 := eq tot (7 • k+s); let l3 := eq tot (7 • k+3 • s); let l5 := eq tot (7 • k+5 • s)
  [[eq a b,eq c d],
   [eq a b,eq a c,eq d (a+4 • k+2 • s),le a k],
   [l1,eq a 0,eq b 0,eq c (k-2 • s),eq d (6 • k+3 • s)],
   [l1,eq a 0,eq b 0,eq c k,eq d (6 • k+s)],
   [l1,eq a s,eq b k,eq c (3 • k),eq d (3 • k)],
   [l1,eq (a+b) (k-s),eq c (3 • k+s),eq d (3 • k+s)],
   [l1,eq a (k-s),eq b k,le k c,le c (k+2 • s)],
   [l1,eq a k,eq b k,le k c,le (2 • c) (3 • k-s)],
   [l3,eq a 0,eq b 0,eq c (k-s),eq d (6 • k+4 • s)],
   [l3,eq a k,eq b k,le k c,le c (k+2 • s)],
   [l5,eq a 0,eq b 0,eq c k,eq d (6 • k+5 • s)],
   [eq a 0,eq b (2 • k+s),eq c (2 • k+s),eq d (4 • k+2 • s)]]

lemma clauses_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (k s : R) (z : Board R) :
    (clauses k s z).map (List.map (Atom.map f)) = clauses (f k) (f s) (f ∘ z) := by
  simp [clauses,Atom.map]

def Means (cs : List (List (Atom ℤ))) : Prop := ∃ c∈cs, ∀ a∈c, a.Mean

set_option maxHeartbeats 2000000 in
lemma clauses_mean (k : ℤ) (z : Board ℤ) :
    Means (clauses k 1 z) ↔ sortedCases k (z 0) (z 1) (z 2) (z 3) := by
  simp only [Means,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    forall_eq_or_imp,forall_eq,clauses,Atom.Mean,nsmul_eq_mul,Int.cast_ofNat_Int,mul_one,sortedCases,
    and_or_left,or_assoc,and_assoc]

def yesAllowed (k : Aff) (z : Board Aff) : Bool :=
  match sortAff z with
  | none => false
  | some s => (clauses k one s).any (fun c => c.all Atom.yes)

def noAllowed (k : Aff) (z : Board Aff) : Bool :=
  match sortAff z with
  | none => false
  | some s => (clauses k one s).all (fun c => c.any Atom.no)

lemma yesAllowed_sound (k : Aff) (z : Board Aff) (h : yesAllowed k z = true) (x y : ℕ) :
    Allowed (ev x y k) (ev x y ∘ z) := by
  unfold yesAllowed at h
  split at h
  · contradiction
  · rename_i s hs
    rw [allowed_iff_sorted,←sortAff_sound _ _ hs,←clauses_mean,←ev_one x y,←clauses_map]
    obtain ⟨c,bel,hc⟩ := List.any_eq_true.mp h
    refine ⟨c.map (Atom.map (ev x y)),List.mem_map_of_mem bel,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact atom_yes (List.all_eq_true.mp hc _ hb) _ _

lemma noAllowed_sound (k : Aff) (z : Board Aff) (h : noAllowed k z = true) (x y : ℕ) :
    ¬ Allowed (ev x y k) (ev x y ∘ z) := by
  unfold noAllowed at h
  split at h
  · contradiction
  · rename_i s hs
    rw [allowed_iff_sorted,←sortAff_sound _ _ hs,←clauses_mean,←ev_one x y,←clauses_map]
    intro ⟨cl,mem,yes⟩
    obtain ⟨c,bel,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,ha,hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ bel)
    exact atom_no hn x y (yes _ (List.mem_map_of_mem ha))

end PebbleH4
