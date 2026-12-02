import Quotient
namespace PebbleQuotient
open OMA.S_oeis_a347637
open OMA.R_oeis_a347637_R1.PebblingLift

def Loses (k : ℕ) (s : State) := nextWins k (s.board k)=false

theorem wins_iff {s : State} {k : ℕ} (h : s.bounded k) :
    ¬ Loses k s ↔ ∃ i j : Fin 4, s.legal i j ∧ Loses k (s.step k i j) := by
  rw [Loses,Bool.not_eq_false,winning_move]
  constructor
  · rintro ⟨i,j,ne,avail,loss⟩
    have L := (legal_iff h i j).mpr ⟨ne,avail⟩
    refine ⟨i,j,L,?_⟩
    simpa only [Loses,board_step L] using loss
  · rintro ⟨i,j,L,loss⟩
    exact ⟨i,j,L.1,((legal_iff h i j).mp L).2,by simpa only [Loses,board_step L] using loss⟩

theorem loses_iff {s : State} {k : ℕ} (h : s.bounded k) :
    Loses k s ↔ ∀ i j : Fin 4, s.legal i j → ¬ Loses k (s.step k i j) := by
  classical
  rw [← not_iff_not]
  push_neg
  exact wins_iff h

def closedThree (k : ℕ) (P : State → Prop) := ∀ s : State, s.bounded k → s.rank=3 →
  (P s ↔ ∀ i j, s.legal i j → ¬P (s.step k i j))

def closedUpper (k : ℕ) (P : State → Prop) := ∀ s : State, s.bounded k → 4 ≤ s.rank →
  s.rank ≤ 6 → Even (s.total k) → s.total k ≤ 7*k+1 →
  (P s ↔ ∀ i j, s.legal i j →
    let c := s.step k i j
    if c.rank=3 then ¬P c else ∃ a b, c.legal a b ∧ P (c.step k a b))

/-- The rank-three classifier is single-ply. Higher ranks use a two-ply recurrence,
except that entry directly into the already-classified odd rank-three layer stops
the query. Each recursive application decreases the actual number of pebbles. -/
theorem classified {k : ℕ} {P : State → Prop}
    (two : ∀ s : State, s.bounded k → s.rank=2 → (P s ↔ Loses k s))
    (three : closedThree k P) (upper : closedUpper k P)
    (s : State) (h : s.bounded k) (lo : 2 ≤ s.rank) (hi : s.rank ≤ 6)
    (domain : s.rank ≤ 3 ∨ (Even (s.total k) ∧ s.total k ≤ 7*k+1)) :
    P s ↔ Loses k s := by
  generalize ht : s.total k=n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h2 : s.rank=2
    · exact two s h h2
    by_cases h3 : s.rank=3
    · rw [three s h h3,loses_iff h]
      apply forall_congr'; intro i
      apply forall_congr'; intro j
      apply forall_congr'; intro L
      have R := rank_bounds (k:=k) L
      have T := total_step h L
      exact not_congr (ih _ (by omega) _ (step_bounded h i j) (by omega) (by omega) (Or.inl (by omega)) rfl)
    obtain ⟨even,cap⟩ := domain.resolve_left (by omega)
    rw [upper s h (by omega) hi even cap,loses_iff h]
    apply forall_congr'; intro i
    apply forall_congr'; intro j
    apply forall_congr'; intro L
    let c := s.step k i j
    have Rc := rank_bounds (k:=k) L
    have Tc := total_step h L
    have Bh : c.bounded k := step_bounded h i j
    change (if c.rank=3 then ¬P c else ∃ a b, c.legal a b ∧ P (c.step k a b)) ↔ ¬Loses k c
    change c.rank≤ s.rank ∧ s.rank≤c.rank+1 at Rc
    change c.total k +1=s.total k at Tc
    split
    · exact not_congr (ih _ (by omega) c Bh (by omega) (by omega) (Or.inl (by omega)) rfl)
    · rw [wins_iff Bh]
      apply exists_congr;intro a
      apply exists_congr;intro b
      apply and_congr_right;intro L2
      have R := rank_bounds (k:=k) L2
      have T := total_step Bh L2
      obtain ⟨t,eq⟩ := even
      apply ih _ (by omega) _ (step_bounded Bh a b) (by omega) (by omega) _ rfl
      right
      exact ⟨⟨t-1,by omega⟩,by omega⟩

end PebbleQuotient
#print axioms PebbleQuotient.classified
