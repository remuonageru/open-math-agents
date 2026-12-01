import Lift

namespace PebblingLift
open OMA.S_oeis_a347637

theorem closed_reply_loses (k : ℕ) (P : Position → Prop)
    (closed : ∀ c : Position, P c → ∀ i j : Fin 4, i ≠ j → k+1 ≤ c i →
      ∃ u v : Fin 4, u≠v ∧ k+1 ≤ move k c i j u ∧ P (move k (move k c i j) u v)) :
    ∀ c, P c → nextWins k c=false := by
  suffices h : ∀ n : ℕ, ∀ c : Position, (∑ i,c i)=n → P c → nextWins k c=false by
    exact fun c => h _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c cn hc
    apply Bool.eq_false_iff.mpr
    intro win
    obtain ⟨i,j,ij,hi,opponent_loses⟩ := (winning_move k c).mp win
    obtain ⟨u,v,uv,hu,paired_again⟩ := closed c hc i j ij hi
    have s₁ := move_total k c i j ij hi
    have s₂ := move_total k (move k c i j) u v uv hu
    have short : (∑ w,move k (move k c i j) u v w)<n := by omega
    have loses := ih _ short _ rfl paired_again
    have wins := (winning_move k _).mpr ⟨u,v,uv,hu,loses⟩
    simp_all

theorem paired_mirror (k : ℕ) (c : Position) :
    ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)) →
    nextWins k c=false := by
  let P (d : Position) := (d 0=d 1 ∧ d 2=d 3) ∨
    (d 0=d 2 ∧ d 1=d 3) ∨ (d 0=d 3 ∧ d 1=d 2)
  apply closed_reply_loses k P _ c
  intro d paired i j distinct legal
  rcases paired with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · let s : Fin 4 → Fin 4 := ![1,0,3,2]
    refine ⟨s i,s j,?_,?_,Or.inl ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inl ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![3,2,1,0]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inr ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega

end PebblingLift
