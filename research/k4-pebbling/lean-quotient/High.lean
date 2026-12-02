import Common
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637

/-- Five quotient tokens, even total at most 7k+1. The cutoffs and residual
parameters are those of the independently verified integer classifier. -/
def Five (k : ℕ) (p : Position) : Prop :=
  (∃ t≤k, ∃ r≤k, (t=0 ∨ (r≤t ∧ t≠r+2) ∨ (t=1 ∧ r=k)) ∧
       Reordered p ![0,0,t,5*(k+1)+r]) ∨
  (∃ r≤k, 0<r ∧ Reordered p ![0,k+1,k+1,3*(k+1)+r]) ∨
  Reordered p ![0,1,1,5*(k+1)+2] ∨
  Reordered p ![1,1,1,5*(k+1)+3] ∨
  Reordered p ![1,1,1,6*(k+1)-1] ∨
  Reordered p ![1,k+1,k+1,4*(k+1)-1]

/-- Six quotient tokens in the same domain: all pairs, and three exceptional boards. -/
def Six (k : ℕ) (p : Position) : Prop :=
  PairZ p ∨
  Reordered p ![0,k+1,k+1,4*(k+1)] ∨
  Reordered p ![1,1,k+1,5*(k+1)] ∨
  Reordered p ![k+1,k+1,k+1,3*(k+1)]

private theorem total_perm {p : Position} {a b c d : ℕ} (h : Reordered p ![a,b,c,d]) :
    (∑ i,p i) = a+b+c+d := by
  obtain ⟨e,rfl⟩ := h
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e]
  simp [Fin.sum_univ_four]

/-- The five-token endpoint consists of the two displayed boards. -/
theorem five_exact (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1) :
    Five k p ↔ Reordered p ![0,0,k-2,6*k+3] ∨ Reordered p ![0,0,k,6*k+1] := by
  constructor
  · rintro (⟨t,ht,r,hr,guard,perm⟩|⟨r,hr,_pos,perm⟩|perm|perm|perm|perm)
    · have eq := total_perm perm
      rcases guard with tg|⟨le,ne⟩|⟨tg,rg⟩
      · omega
      · have cases : (t=k-2 ∧ 5*(k+1)+r=6*k+3) ∨ (t=k ∧ 5*(k+1)+r=6*k+1) := by omega
        rcases cases with ⟨a,b⟩|⟨a,b⟩
        · left;simpa only [a,b] using perm
        · right;simpa only [a,b] using perm
      · omega
    all_goals have eq := total_perm perm; omega
  · rintro (h|h)
    · left
      refine ⟨k-2,by omega,k-2,by omega,Or.inr (Or.inl ⟨le_rfl,by omega⟩),?_⟩
      simpa only [show 5*(k+1)+(k-2)=6*k+3 by omega] using h
    · left
      refine ⟨k,le_rfl,k-4,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩),?_⟩
      simpa only [show 5*(k+1)+(k-4)=6*k+1 by omega] using h

theorem five_allowed (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1)
    (h : Five k p) : NAllowed k p := by
  rcases (five_exact k hk p total).mp h with a|b
  · exact Or.inr (Or.inr (Or.inl ⟨total,Or.inl a⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨total,Or.inr (Or.inl b)⟩))

/-- At 7k+1 the exceptional six-token boards all have strictly too few pebbles. -/
theorem six_exact (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1) :
    Six k p ↔ PairZ p := by
  constructor
  · rintro (paired|perm|perm|perm)
    · exact paired
    all_goals have eq := total_perm perm; omega
  · exact Or.inl

theorem six_allowed (k : ℕ) (hk : 9≤k) (p : Position) (total : (∑ i,p i)=7*k+1)
    (h : Six k p) : NAllowed k p := Or.inl ((six_exact k hk p total).mp h)

end PebbleEndpoint
#print axioms PebbleEndpoint.five_exact
#print axioms PebbleEndpoint.six_exact
