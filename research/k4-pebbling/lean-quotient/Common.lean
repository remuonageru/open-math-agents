import H4Equiv
import H4Bridge
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637

def EndpointPattern (k a b c d : ℤ) : Prop :=
  (a=b ∧ c=d) ∨
  (a=b ∧ a=c ∧ d=a+4*k+2 ∧ a≤k) ∨
  (a=0 ∧ b=0 ∧ c=k-2 ∧ d=6*k+3) ∨
  (a=0 ∧ b=0 ∧ c=k ∧ d=6*k+1) ∨
  (a=1 ∧ b=k ∧ c=3*k ∧ d=3*k) ∨
  (a+b=k-1 ∧ c=3*k+1 ∧ d=3*k+1) ∨
  (a=k-1 ∧ b=k ∧ k≤c ∧ c≤k+2) ∨
  (a=k ∧ b=k ∧ k≤c ∧ 2*c≤3*k-1)
theorem pattern_sorted {k a b c d : ℤ} (sum : a+b+c+d=7*k+1) (h : EndpointPattern k a b c d) :
    sortedCases k a b c d := by
  rcases h with h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inr (Or.inl h)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inr (Or.inr (Or.inl h))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨sum, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩))
end PebbleEndpoint
