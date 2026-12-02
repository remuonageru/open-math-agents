import PeerReduction

/-! Each pile is represented by its quotient and remainder on division by k+1. -/
namespace PebbleQuotient
open OMA.S_oeis_a347637
open OMA.R_oeis_a347637_R1.PebblingLift
open Finset

structure State where
  q : Position
  r : Position

def State.board (s : State) (k : ℕ) : Position := fun i => s.q i * (k+1) + s.r i
def State.rank (s : State) := ∑ i, s.q i
def State.total (s : State) (k : ℕ) := ∑ i, s.board k i
def State.bounded (s : State) (k : ℕ) := ∀ i,s.r i ≤ k
def State.legal (s : State) (i j : Fin 4) := i ≠ j ∧ 0 < s.q i

def decode (k : ℕ) (p : Position) : State := ⟨fun i => p i / (k+1), fun i => p i % (k+1)⟩

theorem decode_board (k : ℕ) (p : Position) : (decode k p).board k=p := by
  funext i
  exact Nat.div_add_mod' _ _

theorem decode_bounded (k : ℕ) (p : Position) : (decode k p).bounded k :=
  fun i => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

theorem total_eq (s : State) (k : ℕ) :
    s.total k = s.rank*(k+1)+(∑ i,s.r i) := by
  simp [State.total,State.rank,State.board,Finset.sum_add_distrib,Finset.sum_mul]

/-- Sending a token always consumes one source quotient. A recipient with a
positive remainder gains a quotient and loses one remainder unit. At remainder
zero, its quotient stays fixed and the new remainder is k. -/
def State.step (s : State) (k : ℕ) (i j : Fin 4) : State :=
  ⟨fun a => if a=i then s.q a-1 else if a=j ∧ s.r j ≠ 0 then s.q a+1 else s.q a,
   fun a => if a=j then (if s.r j=0 then k else s.r j-1) else s.r a⟩

theorem step_bounded {s : State} {k : ℕ} (h : s.bounded k) (i j : Fin 4) :
    (s.step k i j).bounded k := by
  intro a
  dsimp [State.step]
  split <;> [split;skip] <;> first | omega | exact h _ | exact (Nat.sub_le ..).trans (h _)

theorem legal_iff {s : State} {k : ℕ} (h : s.bounded k) (i j : Fin 4) :
    s.legal i j ↔ i≠j ∧ k+1 ≤ s.board k i := by
  apply and_congr_right
  intro _
  by_cases hz : s.q i=0
  · simpa [State.board,hz] using h i
  · have qt : 1 ≤ s.q i := by omega
    have b := Nat.mul_le_mul_right (k+1) qt
    dsimp [State.board];simp only [one_mul] at b; omega

theorem board_step {s : State} {k : ℕ} {i j : Fin 4} (L : s.legal i j) :
    (s.step k i j).board k = move k (s.board k) i j := by
  obtain ⟨ne,pos⟩ := L
  funext a
  by_cases A : a=i
  · subst a
    have eq := Nat.sub_add_cancel (show 1≤ s.q i by omega)
    have eq' := congrArg (fun n => n * (k+1)) eq
    simp only [Nat.add_mul,one_mul] at eq'
    simp [State.board,State.step,move,ne];omega
  · by_cases B : a=j
    · subst a
      by_cases z : s.r j=0 <;> simp [State.board,State.step,move,A,z,Nat.add_mul] <;> omega
    · simp [State.board,State.step,move,A,B]

theorem total_step {s : State} {k : ℕ} (h : s.bounded k) {i j : Fin 4} (L : s.legal i j) :
    (s.step k i j).total k + 1 = s.total k := by
  rw [State.total,board_step L]
  exact move_total _ _ i j L.1 ((legal_iff h i j).mp L).2

theorem rank_step {s : State} {k : ℕ} {i j : Fin 4} (L : s.legal i j) :
    (s.step k i j).rank + (if s.r j=0 then 1 else 0) = s.rank := by
  obtain ⟨ne,pos⟩ := L
  by_cases h : s.r j=0 <;> fin_cases i <;> fin_cases j <;>
    simp_all [State.rank,State.step,Fin.sum_univ_four] <;> omega

theorem rank_bounds {s : State} {k : ℕ} {i j : Fin 4} (L : s.legal i j) :
    (s.step k i j).rank ≤ s.rank ∧ s.rank ≤ (s.step k i j).rank+1 := by
  have H := rank_step (k:=k) L
  split at H <;> omega

theorem endpoint_ranks (k : ℕ) (hk : 9≤k) (s : State) (h : s.bounded k)
    (total : s.total k = 7*k+1) : 3≤ s.rank ∧ s.rank≤6 := by
  rw [total_eq] at total
  have rem : (∑ i,s.r i) ≤ 4*k := by
    rw [Fin.sum_univ_four];have := h 0;have := h 1;have := h 2;have := h 3;omega
  constructor
  · by_contra! a
    have := Nat.mul_le_mul_right (k+1) (show s.rank≤2 by omega)
    omega
  · by_contra! a
    have := Nat.mul_le_mul_right (k+1) (show 7≤ s.rank by omega)
    omega

end PebbleQuotient
#print axioms PebbleQuotient.board_step
#print axioms PebbleQuotient.endpoint_ranks
