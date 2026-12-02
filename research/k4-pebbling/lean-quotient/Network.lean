import FourSorted
import UpperSorted

namespace QRTrees
open PebbleQuotient PebbleEndpoint PebbleH4

/-- Sort a four-element label permutation by a fixed five-comparison network.
Each comparison is the linear arithmetic lexicographic residual/quotient test. -/
def comparator (s : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :=
  if skey s (e i) ≤ skey s (e j) then e else (Equiv.swap i j).trans e

def network (s : State) : Equiv.Perm (Fin 4) :=
  let e := comparator s (.refl _) 0 1
  let e := comparator s e 2 3
  let e := comparator s e 0 2
  let e := comparator s e 1 3
  comparator s e 1 2

theorem cmp_left (s : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    skey s (comparator s e i j i) = min (skey s (e i)) (skey s (e j)) := by
  unfold comparator
  split
  · rename_i h; simp [min_eq_left h]
  · rename_i h; simp [min_eq_right (le_of_not_ge h)]

theorem cmp_right (s : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    skey s (comparator s e i j j) = max (skey s (e i)) (skey s (e j)) := by
  unfold comparator
  split
  · rename_i h; simp [max_eq_right h]
  · rename_i h; simp [max_eq_left (le_of_not_ge h)]

theorem cmp_unchanged (s : State) (e : Equiv.Perm (Fin 4)) (i j a : Fin 4)
    (h : a≠i) (h' : a≠j) : skey s (comparator s e i j a)=skey s (e a) := by
  unfold comparator
  split <;> simp [Equiv.swap_apply_of_ne_of_ne h h']

private theorem lattice_left {A : Type*} [LinearOrder A] (a b c d : A) :
    min (min a b) (min c d) ≤ min (min (max a b) (max c d)) (max (min a b) (min c d)) := by
  refine le_min (le_min ?_ ?_) ((min_le_left _ _).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (le_max_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (le_max_left _ _))

private theorem lattice_right {A : Type*} [LinearOrder A] (a b c d : A) :
    max (min (max a b) (max c d)) (max (min a b) (min c d)) ≤ max (max a b) (max c d) := by
  refine max_le ((min_le_left _ _).trans (le_max_left _ _)) (max_le ?_ ?_)
  · exact (min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem network_canonical (s : State) : canonical s (network s) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · change skey s (network s 0) ≤ skey s (network s 1)
    simp (disch := decide) only [network,cmp_left,cmp_right,cmp_unchanged,Equiv.refl_apply]
    exact lattice_left .. 
  · change skey s (network s 1) ≤ skey s (network s 2)
    simp (disch := decide) only [network,cmp_left,cmp_right,cmp_unchanged,Equiv.refl_apply]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · change skey s (network s 2) ≤ skey s (network s 3)
    simp (disch := decide) only [network,cmp_left,cmp_right,cmp_unchanged,Equiv.refl_apply]
    exact lattice_right ..

/-- A directly expandable comparison used by the sorting network. -/
theorem compare_formula (s : State) (i j : Fin 4) :
   skey s i ≤ skey s j ↔ s.r i < s.r j ∨ s.r i=s.r j ∧ s.q i ≤ s.q j :=
  Prod.Lex.toLex_le_toLex

theorem network_three (s : State) (k : ℕ) :
    three k s ↔ rawAt 4 threeRaw k s (network s) :=
  liftRaw_sorted_iff _ _ _ _ _ (network_canonical s)

theorem network_four (s : State) (k : ℕ) (row : Fin 35) (q : s.q ∘ network s=layout row) :
    Four k s.q s.r ↔ prediction row k (orderedValues s (network s)) :=
  four_sorted_iff _ _ _ _ (network_canonical s) q

end QRTrees
#print axioms QRTrees.network_four
