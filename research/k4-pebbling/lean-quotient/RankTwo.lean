import Induction
import TwoGame

namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637 Finset ExactTwo

def two (s : State) : Prop := ∃ e : Equiv.Perm (Fin 4),
  (s.q (e 0)=2 ∧ s.q (e 1)=0 ∧ s.q (e 2)=0 ∧ s.q (e 3)=0 ∧
   s.r (e 1) ≤ s.r (e 2) ∧ s.r (e 2) ≤ s.r (e 3) ∧
   C (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3))) ∨
  (s.q (e 0)=1 ∧ s.q (e 1)=1 ∧ s.q (e 2)=0 ∧ s.q (e 3)=0 ∧
   s.r (e 0) ≤ s.r (e 1) ∧ s.r (e 2) ≤ s.r (e 3) ∧
   S (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)))

lemma col_iff {s : State} {k : ℕ} (hk : 0<k) (hb : s.bounded k) (e : Equiv.Perm (Fin 4))
   (a : s.q (e 0)=2) (b : s.q (e 1)=0) (c : s.q (e 2)=0) (d : s.q (e 3)=0)
   (bc : s.r (e 1) ≤ s.r (e 2)) (cd : s.r (e 2) ≤ s.r (e 3)) :
   Loses k s ↔ C (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)) := by
  have board : (s.board k) ∘ e = ![2*(k+1)+s.r (e 0),s.r (e 1),s.r (e 2),s.r (e 3)] := by
    funext i; fin_cases i <;> simp [State.board,Function.comp,a,b,c,d]
  rw [Loses,←PebbleDP.nextWins_perm k _ e, board]
  exact col_loses_iff _ _ _ _ _ hk (hb _) (hb _) (hb _) (hb _) bc cd

lemma split_iff {s : State} {k : ℕ} (hk : 0<k) (hb : s.bounded k) (e : Equiv.Perm (Fin 4))
   (a : s.q (e 0)=1) (b : s.q (e 1)=1) (c : s.q (e 2)=0) (d : s.q (e 3)=0)
   (ab : s.r (e 0) ≤ s.r (e 1)) (cd : s.r (e 2) ≤ s.r (e 3)) :
   Loses k s ↔ S (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)) := by
  have board : (s.board k) ∘ e = ![k+1+s.r (e 0),k+1+s.r (e 1),s.r (e 2),s.r (e 3)] := by
    funext i; fin_cases i <;> simp [State.board,Function.comp,a,b,c,d]
  rw [Loses,←PebbleDP.nextWins_perm k _ e, board]
  exact split_loses_iff _ _ _ _ _ hk (hb _) (hb _) (hb _) (hb _) ab cd

theorem two_iff {s : State} {k : ℕ} (hk : 0<k) (hb : s.bounded k) (hr : s.rank=2) :
    two s ↔ Loses k s := by
  constructor
  · rintro ⟨e,h|h⟩
    · obtain ⟨a,b,c,d,bc,cd,r⟩ := h
      exact (col_iff hk hb e a b c d bc cd).mpr r
    · obtain ⟨a,b,c,d,ab,cd,r⟩ := h
      exact (split_iff hk hb e a b c d ab cd).mpr r
  · intro loss
    let key (i : Fin 4) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual (s.q i),s.r i)
    let e := Tuple.sort key
    have pair (i j : Fin 4) (hij : i ≤ j) :
        s.q (e j) < s.q (e i) ∨ s.q (e i)=s.q (e j) ∧ s.r (e i) ≤ s.r (e j) :=
      Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort key hij)
    have a := pair 0 1 (by decide)
    have b := pair 1 2 (by decide)
    have c := pair 2 3 (by decide)
    have z := Equiv.sum_comp e s.q
    change (∑ i, s.q (e i))=s.rank at z
    rw [Fin.sum_univ_four,hr] at z
    refine ⟨e,?_⟩
    by_cases big : s.q (e 0)=2
    · left
      have h1 : s.q (e 1)=0 := by omega
      have h2 : s.q (e 2)=0 := by omega
      have h3 : s.q (e 3)=0 := by omega
      refine ⟨big,h1,h2,h3,by omega,by omega,?_⟩
      exact (col_iff hk hb e big h1 h2 h3 (by omega) (by omega)).mp loss
    · right
      have h0 : s.q (e 0)=1 := by omega
      have h1 : s.q (e 1)=1 := by omega
      have h2 : s.q (e 2)=0 := by omega
      have h3 : s.q (e 3)=0 := by omega
      refine ⟨h0,h1,h2,h3,by omega,by omega,?_⟩
      exact (split_iff hk hb e h0 h1 h2 h3 (by omega) (by omega)).mp loss

theorem two_at_col {s : State} {k : ℕ} (hk : 0<k) (hb : s.bounded k) (hr : s.rank=2) (e : Equiv.Perm (Fin 4))
   (a : s.q (e 0)=2) (b : s.q (e 1)=0) (c : s.q (e 2)=0) (d : s.q (e 3)=0)
   (bc : s.r (e 1) ≤ s.r (e 2)) (cd : s.r (e 2) ≤ s.r (e 3)) :
   two s ↔ C (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)) :=
  (two_iff hk hb hr).trans (col_iff hk hb e a b c d bc cd)

theorem two_at_split {s : State} {k : ℕ} (hk : 0<k) (hb : s.bounded k) (hr : s.rank=2) (e : Equiv.Perm (Fin 4))
   (a : s.q (e 0)=1) (b : s.q (e 1)=1) (c : s.q (e 2)=0) (d : s.q (e 3)=0)
   (ab : s.r (e 0) ≤ s.r (e 1)) (cd : s.r (e 2) ≤ s.r (e 3)) :
   two s ↔ S (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)) :=
  (two_iff hk hb hr).trans (split_iff hk hb e a b c d ab cd)

end QRTrees
#print axioms QRTrees.two_iff
