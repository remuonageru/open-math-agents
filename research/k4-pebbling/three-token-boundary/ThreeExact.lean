import Q3Rows
import Q3Lower
import Q3BoundaryWin
import Q3Orbit
import ThreeTied

namespace PebbleThreeCert
open PebbleH4 PebblingThree OMA.S_oeis_a347637

private theorem first_loses (k : ℕ) (hk : 9≤k) : nextWins k (boundary 0 k)=false := by
  apply shapes_lose k (by omega) _
  let e : Fin 4 → Fin 4 := ![3,0,1,2]
  refine ⟨3,Equiv.ofBijective e (by decide),?_⟩
  change FD k _
  simp [FD,boundary,e] <;> omega

private theorem second_loses (k : ℕ) (hk : 9≤k) : nextWins k (boundary 1 k)=false := by
  let f : Fin 4 → Fin 4 := ![2,3,1,0]
  let e := Equiv.ofBijective f (by decide)
  have he : boundary 1 k = tied k (k-1) ∘ e := by
    funext i; fin_cases i <;> simp [tied,boundary,e,f] <;> omega
  rw [he,PebbleDP.nextWins_perm]
  exact tied_loses k (by omega) _ (by omega)

/-- At the layer 7k+1, precisely two three-token boards lose, up to permutation. -/
theorem exact_three_tokens (k : ℕ) (hk : 9≤k) (odd : Odd k)
    (p : Position) (total : (∑ i,p i)=7*k+1) (tokens : (∑ i,p i/(k+1))=3) :
    nextWins k p=false ↔ Reordered p (boundary 0 k) ∨ Reordered p (boundary 1 k) := by
  constructor
  · intro lost
    obtain ⟨q,e,he⟩ := Q3Orbit.cover_boundary k hk p total tokens
    have h := boundary_proof_strong k hk odd all_rows (small_known k (by omega)) q
    rcases h with ⟨h|h,_⟩|h
    · exact Or.inl ⟨e,h ▸ he⟩
    · exact Or.inr ⟨e,h ▸ he⟩
    · rw [he,PebbleDP.nextWins_perm,h] at lost
      contradiction
  · rintro (⟨e,rfl⟩|⟨e,rfl⟩)
    · rw [PebbleDP.nextWins_perm]; exact first_loses k hk
    · rw [PebbleDP.nextWins_perm]; exact second_loses k hk

/-- The exact allowed predicate in whiteblueman's H3 holds in the three-token case. -/
theorem h3_three_tokens (k : ℕ) (hk : 9≤k) (odd : Odd k)
    (p : Position) (total : (∑ i,p i)=7*k+1) (tokens : (∑ i,p i/(k+1))=3)
    (lost : nextWins k p=false) : NAllowed k p := by
  obtain ⟨q,e,he⟩ := Q3Orbit.cover_boundary k hk p total tokens
  rcases boundary_proof k hk odd all_rows (small_known k (by omega)) q with allowed|won
  · apply (allowed_cast_iff k hk p).mp
    apply allowed_reordered (w := (fun i => (boundary q k i : ℤ))) _ ((allowed_cast_iff k hk _).mpr allowed)
    refine ⟨e,?_⟩
    rw [he] <;> rfl
  · rw [he,PebbleDP.nextWins_perm,won] at lost
    contradiction

end PebbleThreeCert
#print axioms PebbleThreeCert.h3_three_tokens
#print axioms PebbleThreeCert.exact_three_tokens
