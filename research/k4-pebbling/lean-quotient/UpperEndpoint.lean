import H3Endpoints
import ThreeGame
namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleQuotient QRTrees

/-- The explicit classifier only queries board arithmetic. -/
abbrev classifier (k : ℕ) := model two (three k) k

private theorem lower_agrees (k : ℕ) (s : State) (lo : 2 ≤ s.rank) (hi : s.rank ≤ 3) :
    classifier k s ↔ lossUnder k s := by
  obtain h | h : s.rank = 2 ∨ s.rank = 3 := by omega
  · simp [classifier,model,lossUnder,h]
  · simp [classifier,model,lossUnder,h]

theorem h3_of_upper (hThree : ∀ k : ℕ, 9 ≤ k → Odd k → closedThree k (lossUnder k))
    (upper : ∀ k : ℕ, 9 ≤ k → Odd k → closedUpper k (classifier k)) :
    OMA.R_oeis_a347637_R1.H3 := by
  apply h3_of_recurrences (fun _ => two) three
  · intro k _ hk s hb hr
    exact two_iff (by omega) hb hr
  · intro k odd hk s hb hr
    rw [show model two (three k) k s ↔ lossUnder k s from lower_agrees k s (by omega) (by omega),
      hThree k hk odd s hb hr]
    apply forall_congr'; intro i
    apply forall_congr'; intro j
    apply forall_congr'; intro legal
    have b := rank_bounds (k:=k) legal
    exact not_congr (lower_agrees k _ (by omega) (by omega)).symm
  · intro k odd hk
    exact upper k hk odd
end PebbleEndpoint
#print axioms PebbleEndpoint.h3_of_upper
