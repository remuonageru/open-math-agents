import OMAReductions.R_oeis_a347637_R1
namespace PebbleH4
open OMA.S_oeis_a347637
def RemuonageruH2 : Prop :=
  let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
  ∀ k : ℕ, Odd k → 3≤k → ∃ m : ℕ, Even m ∧ 8*k+2≤ m ∧
    ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c

theorem meets_original_PR166292_H2 : RemuonageruH2 = OMA.R_oeis_a347637_R1.H2 := rfl
end PebbleH4
