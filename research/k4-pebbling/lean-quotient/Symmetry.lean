import OMAStatements.S_oeis_a347637
import Mathlib.Tactic

namespace PebbleDP

open OMA.S_oeis_a347637

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ


def asPos (s : Four) : Position := ![s.a, s.b, s.c, s.d]

def ofPos (p : Position) : Four := ⟨p 0,p 1,p 2,p 3⟩

theorem asPos_ofPos (p : Position) : asPos (ofPos p) = p := by
  funext x
  fin_cases x <;> rfl

def sorted (s : Four) : Prop := s.a ≤ s.b ∧ s.b ≤ s.c ∧ s.c ≤ s.d

def paired (s : Four) : Prop :=
  (s.a = s.b ∧ s.c = s.d) ∨ (s.a = s.c ∧ s.b = s.d) ∨ (s.a = s.d ∧ s.b = s.c)

def qmove (k : ℕ) (s : Four) (i j : Fin 4) : Four := ofPos (move k (asPos s) i j)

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

def cmp (s : Four) (i j : Fin 4) : Four :=
  if asPos s i ≤ asPos s j then s else ofPos (asPos s ∘ Equiv.swap i j)

def sort4 (s : Four) : Four :=
  cmp (cmp (cmp (cmp (cmp s 0 1) 2 3) 0 2) 1 3) 1 2

theorem cmp_preserves (P : Position → Prop) (symm : ∀ p (e : Equiv.Perm (Fin 4)), P p → P (p ∘ e))
    (s : Four) (i j : Fin 4) (h : P (asPos s)) : P (asPos (cmp s i j)) := by
  unfold cmp
  split
  · exact h
  · rw [asPos_ofPos]
    apply symm _ _ h

theorem sort4_preserves (P : Position → Prop) (symm : ∀ p (e : Equiv.Perm (Fin 4)), P p → P (p ∘ e))
    (s : Four) (h : P (asPos s)) : P (asPos (sort4 s)) := by
  unfold sort4
  repeat apply cmp_preserves P symm
  exact h

theorem sort4_nextWins (k : ℕ) (s : Four) :
    nextWins k (asPos (sort4 s)) = nextWins k (asPos s) := by
  apply sort4_preserves (fun p => nextWins k p = nextWins k (asPos s))
  · intro p e h
    exact (nextWins_perm k p e).trans h
  · rfl

theorem sort4_total (s : Four) :
    (∑ i, asPos (sort4 s) i) = ∑ i, asPos s i := by
  apply sort4_preserves (fun p => (∑ i,p i) = ∑ i,asPos s i)
  · intro p e h
    exact (total_perm p e).trans h
  · rfl

theorem sort4_qmove_nextWins (k : ℕ) (s : Four) (i j : Fin 4) :
    nextWins k (asPos (sort4 (qmove k s i j))) = nextWins k (move k (asPos s) i j) := by
  rw [sort4_nextWins,qmove,asPos_ofPos]


theorem asPos_qmove (k : ℕ) (s : Four) (i j : Fin 4) :
    asPos (qmove k s i j) = move k (asPos s) i j := asPos_ofPos _

theorem cmp01 (a b c d : ℕ) : cmp ⟨a,b,c,d⟩ 0 1 = ⟨min a b,max a b,c,d⟩ := by
  simp [cmp,asPos,ofPos,Equiv.swap_apply_def,min_def,max_def]
  split_ifs <;> simp_all

theorem cmp23 (a b c d : ℕ) : cmp ⟨a,b,c,d⟩ 2 3 = ⟨a,b,min c d,max c d⟩ := by
  simp [cmp,asPos,ofPos,Equiv.swap_apply_def,min_def,max_def]
  split_ifs <;> simp_all

theorem cmp02 (a b c d : ℕ) : cmp ⟨a,b,c,d⟩ 0 2 = ⟨min a c,b,max a c,d⟩ := by
  simp [cmp,asPos,ofPos,Equiv.swap_apply_def,min_def,max_def]
  split_ifs <;> simp_all

theorem cmp13 (a b c d : ℕ) : cmp ⟨a,b,c,d⟩ 1 3 = ⟨a,min b d,c,max b d⟩ := by
  simp [cmp,asPos,ofPos,Equiv.swap_apply_def,min_def,max_def]
  split_ifs <;> simp_all

theorem cmp12 (a b c d : ℕ) : cmp ⟨a,b,c,d⟩ 1 2 = ⟨a,min b c,max b c,d⟩ := by
  simp [cmp,asPos,ofPos,Equiv.swap_apply_def,min_def,max_def]
  split_ifs <;> simp_all

theorem sort4_sorted (s : Four) : sorted (sort4 s) := by
  cases s with
  | mk a b c d =>
    simp only [sort4,cmp01,cmp23,cmp02,cmp13,cmp12,sorted]
    omega

theorem cmp_paired (s : Four) (i j : Fin 4) : paired (cmp s i j) ↔ paired s := by
  unfold cmp
  split
  · rfl
  · fin_cases i <;> fin_cases j <;> simp [paired,ofPos,asPos,Equiv.swap_apply_def,eq_comm] <;> tauto

theorem sort4_paired (s : Four) : paired (sort4 s) ↔ paired s := by
  simp only [sort4,cmp_paired]

end PebbleDP
