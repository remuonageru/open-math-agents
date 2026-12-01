import H4Final

/-! This is the propagation argument from @whiteblueman's note #881663,
extracted at the intermediate conclusion used by @remuonageru's PR #166292. -/
namespace PebbleH4
open OMA.S_oeis_a347637
open OMA.R_oeis_a347637_R1.PebblingLift

/-- The exact finite-layer conclusion required in PR #166292, at one value of k. -/
def IsBase (k m : ℕ) : Prop :=
  ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → PairZ c

/-- Above k=7, H3 and H4 suffice to obtain the paired-only base at 8k+6. -/
theorem paired_of_initial (preserve : OMA.R_oeis_a347637_R1.H4) (k : ℕ) (odd : Odd k) (hk : 9≤k)
    (initial : ∀ c : Position, (∑ i,c i)=7*k+1 → nextWins k c=false → NAllowed k c) :
    IsBase k (8*k+6) := by
  obtain ⟨a,ha⟩ := odd
  have levels : ∀ n (c : Position), (∑ i,c i) = 7*k+1+2*n → nextWins k c=false → NAllowed k c := by
    intro n
    induction n with
    | zero =>
      intro c total
      exact initial c (by omega)
    | succ n ih =>
      intro c total lose
      by_contra outside
      obtain ⟨i,j,ij,legal,response⟩ := preserve k ⟨a,ha⟩ hk c ⟨7*a+n+5,by omega⟩ (by omega) outside
      have child : nextWins k (move k c i j)=false := by
        apply Bool.eq_false_iff.mpr
        intro win
        obtain ⟨u,v,uv,available,grandchild⟩ := (winning_move k _).mp win
        have first := move_total k c i j ij legal
        have second := move_total k (move k c i j) u v uv available
        exact response u v uv available (ih _ (by omega) grandchild)
      have win := (winning_move k _).mpr ⟨i,j,ij,legal,child⟩
      simp [lose] at win
  intro c total lose
  have yes := levels (a+3) c (by omega) lose
  change PairZ c ∨ _ at yes
  rcases yes with p | ⟨t,htk,e,he⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨e,he⟩
  · exact p
  · have eq : (∑ i,c i) = ∑ i, (![t,t,t,t+4*k+2] : Position) i := by
      rw [he]; exact Equiv.sum_comp e _
    rw [eq] at total; simp [Fin.sum_univ_four] at total; omega
  · omega
  · omega
  · omega
  · have eq : (∑ i,c i) = ∑ i, (![0,2*k+1,2*k+1,4*k+2] : Position) i := by
      rw [he]; exact Equiv.sum_comp e _
    rw [eq] at total; simp [Fin.sum_univ_four] at total; omega

end PebbleH4
