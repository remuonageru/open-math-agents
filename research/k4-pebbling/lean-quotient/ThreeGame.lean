import Permute
namespace QRTrees
open PebbleQuotient

/-- On quotient rank two and three, no upper-rank recurrence is needed. -/
theorem lossUnder_iff_of_closed {k : ℕ} (hk : 0<k) (closed : closedThree k (lossUnder k))
    (s : State) (hb : s.bounded k) (low : 2 ≤ s.rank) (high : s.rank≤3) :
    lossUnder k s ↔ Loses k s := by
  generalize hn : s.total k=n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases base : s.rank=2
    · simpa [lossUnder,base] using two_iff hk hb base
    · have hr : s.rank=3 := by omega
      rw [closed s hb hr,loses_iff hb]
      apply forall_congr'; intro i
      apply forall_congr'; intro j
      apply forall_congr'; intro legal
      have rank := rank_bounds (k:=k) legal
      have total := total_step hb legal
      exact not_congr (ih _ (by omega) _ (step_bounded hb i j) (by omega) (by omega) rfl)

theorem three_iff_of_closed {k : ℕ} (hk : 0<k) (closed : closedThree k (lossUnder k))
    {s : State} (hb : s.bounded k) (hr : s.rank=3) : three k s ↔ Loses k s := by
  simpa [lossUnder,hr] using lossUnder_iff_of_closed hk closed s hb (by omega) (by omega)

end QRTrees
#print axioms QRTrees.three_iff_of_closed
