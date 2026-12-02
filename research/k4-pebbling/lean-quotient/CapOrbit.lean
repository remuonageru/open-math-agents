import Cap4
import Canonical
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637 PebbleQuotient QRTrees
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 2000
abbrev distinct4 (i j s t : Fin 4) := i≠j ∧ i≠s ∧ i≠t ∧ j≠s ∧ j≠t ∧ s≠t
def equalsPairs (q : Position) (r : Board ℤ) (i j s t : Fin 4) := q i=q j ∧ q s=q t ∧ r i=r j ∧ r s=r t
def capOrbit (k : ℤ) (q : Position) (r : Board ℤ) := ∃ i j s t : Fin 4, distinct4 i j s t ∧ (equalsPairs q r i j s t ∨ capFamily k q r i j s t)
private theorem possible_perm : ∀ i j s t : Fin 4, distinct4 i j s t →
  (i=0 ∧ j=1 ∧ s=2 ∧ t=3) ∨ (i=0 ∧ j=1 ∧ s=3 ∧ t=2) ∨ (i=0 ∧ j=2 ∧ s=1 ∧ t=3) ∨ (i=0 ∧ j=2 ∧ s=3 ∧ t=1) ∨ (i=0 ∧ j=3 ∧ s=1 ∧ t=2) ∨ (i=0 ∧ j=3 ∧ s=2 ∧ t=1) ∨ (i=1 ∧ j=0 ∧ s=2 ∧ t=3) ∨ (i=1 ∧ j=0 ∧ s=3 ∧ t=2) ∨ (i=1 ∧ j=2 ∧ s=0 ∧ t=3) ∨ (i=1 ∧ j=2 ∧ s=3 ∧ t=0) ∨ (i=1 ∧ j=3 ∧ s=0 ∧ t=2) ∨ (i=1 ∧ j=3 ∧ s=2 ∧ t=0) ∨ (i=2 ∧ j=0 ∧ s=1 ∧ t=3) ∨ (i=2 ∧ j=0 ∧ s=3 ∧ t=1) ∨ (i=2 ∧ j=1 ∧ s=0 ∧ t=3) ∨ (i=2 ∧ j=1 ∧ s=3 ∧ t=0) ∨ (i=2 ∧ j=3 ∧ s=0 ∧ t=1) ∨ (i=2 ∧ j=3 ∧ s=1 ∧ t=0) ∨ (i=3 ∧ j=0 ∧ s=1 ∧ t=2) ∨ (i=3 ∧ j=0 ∧ s=2 ∧ t=1) ∨ (i=3 ∧ j=1 ∧ s=0 ∧ t=2) ∨ (i=3 ∧ j=1 ∧ s=2 ∧ t=0) ∨ (i=3 ∧ j=2 ∧ s=0 ∧ t=1) ∨ (i=3 ∧ j=2 ∧ s=1 ∧ t=0) := by decide
theorem cap4_iff_orbit (k : ℤ) (q : Position) (r : Board ℤ) : cap4 k q r ↔ capOrbit k q r := by
  constructor
  · intro h
    rcases h with (h|h|h) | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0,1,2,3,by decide,Or.inl h⟩
    · exact ⟨0,2,1,3,by decide,Or.inl h⟩
    · exact ⟨0,3,1,2,by decide,Or.inl h⟩
    · exact ⟨0,1,2,3,by decide,Or.inr h⟩
    · exact ⟨0,1,3,2,by decide,Or.inr h⟩
    · exact ⟨0,2,1,3,by decide,Or.inr h⟩
    · exact ⟨0,2,3,1,by decide,Or.inr h⟩
    · exact ⟨0,3,1,2,by decide,Or.inr h⟩
    · exact ⟨0,3,2,1,by decide,Or.inr h⟩
    · exact ⟨1,0,2,3,by decide,Or.inr h⟩
    · exact ⟨1,0,3,2,by decide,Or.inr h⟩
    · exact ⟨1,2,0,3,by decide,Or.inr h⟩
    · exact ⟨1,2,3,0,by decide,Or.inr h⟩
    · exact ⟨1,3,0,2,by decide,Or.inr h⟩
    · exact ⟨1,3,2,0,by decide,Or.inr h⟩
    · exact ⟨2,0,1,3,by decide,Or.inr h⟩
    · exact ⟨2,0,3,1,by decide,Or.inr h⟩
    · exact ⟨2,1,0,3,by decide,Or.inr h⟩
    · exact ⟨2,1,3,0,by decide,Or.inr h⟩
    · exact ⟨2,3,0,1,by decide,Or.inr h⟩
    · exact ⟨2,3,1,0,by decide,Or.inr h⟩
    · exact ⟨3,0,1,2,by decide,Or.inr h⟩
    · exact ⟨3,0,2,1,by decide,Or.inr h⟩
    · exact ⟨3,1,0,2,by decide,Or.inr h⟩
    · exact ⟨3,1,2,0,by decide,Or.inr h⟩
    · exact ⟨3,2,0,1,by decide,Or.inr h⟩
    · exact ⟨3,2,1,0,by decide,Or.inr h⟩
  · rintro ⟨i,j,s,t,ne,h⟩
    rcases possible_perm i j s t ne with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;right
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        right;left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact h
    · rcases h with h|h
      · left
        rcases h with ⟨a,b,c,d⟩
        left
        exact ⟨by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption,by first | assumption | symm;assumption⟩
      · right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;exact h
theorem capOrbit_pull {k : ℤ} {q : Position} {r : Board ℤ} (e : Equiv.Perm (Fin 4)) (h : capOrbit k (q∘e) (r∘e)) : capOrbit k q r := by
  obtain ⟨i,j,s,t,ne,c⟩:=h
  exact ⟨e i,e j,e s,e t,by simpa [distinct4] using ne,c⟩
theorem cap4_perm (k : ℤ) (q : Position) (r : Board ℤ) (e : Equiv.Perm (Fin 4)) :
    cap4 k (q∘e) (r∘e) ↔ cap4 k q r := by
  rw [cap4_iff_orbit,cap4_iff_orbit]
  refine ⟨capOrbit_pull e,?_⟩
  intro h
  apply capOrbit_pull (q:=q∘e) (r:=r∘e) e.symm
  simpa [Function.comp_def] using h
end PebbleEndpoint
#print axioms PebbleEndpoint.cap4_perm
