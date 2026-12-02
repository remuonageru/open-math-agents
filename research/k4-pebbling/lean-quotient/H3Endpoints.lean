import Four
import High
import ThreeExact
import Induction

namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleQuotient PebbleH4

def model (two three : State → Prop) (k : ℕ) (s : State) : Prop :=
  match s.rank with
  | 2 => two s
  | 3 => three s
  | 4 => Four k s.q s.r
  | 5 => Five k (s.board k)
  | 6 => Six k (s.board k)
  | _ => False

/-- The layers have purely local one- and two-move obligations. Once these
hold, their explicit end shapes imply exactly the H3 used in the reduction. -/
theorem h3_of_recurrences (two three : ℕ → State → Prop)
    (low : ∀ k, Odd k → 9≤k → ∀ s : State, s.bounded k → s.rank=2 → (two k s ↔ Loses k s))
    (mid : ∀ k, Odd k → 9≤k → closedThree k (model (two k) (three k) k))
    (high : ∀ k, Odd k → 9≤k → closedUpper k (model (two k) (three k) k)) :
    OMA.R_oeis_a347637_R1.H3 := by
  intro k odd hk p tot lost
  let s := decode k p
  have bd : s.bounded k := decode_bounded _ _
  have board : s.board k=p := decode_board _ _
  have total : s.total k=7*k+1 := by simpa only [State.total,board] using tot
  have rank := endpoint_ranks k hk s bd total
  have domain : Even (s.total k) := by obtain ⟨t,ht⟩ := odd; exact ⟨7*t+4,by omega⟩
  have pl := (classified (P:=model (two k) (three k) k)
    (fun z hb hr => by simpa [model,hr] using low k odd hk z hb hr)
    (mid k odd hk) (high k odd hk) s bd (by omega) rank.2 (Or.inr ⟨domain,total.le⟩)).mpr
    (show Loses k s by simpa only [Loses,board] using lost)
  change NAllowed k p
  have R : s.rank=3 ∨ s.rank=4 ∨ s.rank=5 ∨ s.rank=6 := by omega
  rcases R with h|h|h|h
  · exact PebbleThreeCert.h3_three_tokens k hk odd p tot h lost
  · have good := four_allowed k s.q s.r hk odd bd total (by simpa [model,h] using pl)
    change NAllowed k (s.board k) at good
    simpa only [board] using good
  · apply five_allowed k hk p tot
    simpa only [model,h,board] using pl
  · apply six_allowed k hk p tot
    simpa only [model,h,board] using pl

end PebbleEndpoint
#print axioms PebbleEndpoint.h3_of_recurrences
