import H2LinkCore
import H4Cases
import Table3
import Table5
import SevenBase

namespace PebbleH4
open OMA.S_oeis_a347637

/-- The two reductions both use the namespace `OMA.R_oeis_a347637_R1`, so they
cannot both be imported. `RemuonageruH2` is copied verbatim from PR #166292. -/
def RemuonageruH2 : Prop :=
  let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
  ∀ k : ℕ, Odd k → 3≤k → ∃ m : ℕ, Even m ∧ 8*k+2≤ m ∧
    ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c

/-- For a given k the only assumption is the sparse bound at 7k+1 for that k. -/
theorem high_base_of_7k1 (k : ℕ) (odd : Odd k) (large : 9≤k)
    (h : ∀ c : Position, (∑ i,c i)=7*k+1 → nextWins k c=false → NAllowed k c) :
    IsBase k (8*k+6) := paired_of_initial (h4_of_cases all_cases) k odd large h

/-- Whiteblueman's H3 alone now implies the entire remaining H2 of PR #166292.
At k=3,5,7 the finite kernel-checked bases are respectively 48,48,62. -/
theorem ourH2_of_H3 (h : OMA.R_oeis_a347637_R1.H3) : RemuonageruH2 := by
  intro k odd hk
  by_cases large : 9≤k
  · exact ⟨8*k+6,⟨4*k+3,by omega⟩,by omega,high_base_of_7k1 k odd large (h k odd large)⟩
  · obtain ⟨a,ha⟩ := odd
    have which : k=3 ∨ k=5 ∨ k=7 := by omega
    rcases which with rfl|rfl|rfl
    · exact ⟨48,by decide,by decide,PebbleDP.classification3⟩
    · exact ⟨48,by decide,by decide,PebbleDP.classification5⟩
    · exact ⟨62,by decide,by decide,PebbleSeven.classification7⟩

end PebbleH4
