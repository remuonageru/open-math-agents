import SixGeometry
namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleQuotient PebbleH4
abbrev V := Fin 4
def route : Fin 24 → V → V := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
theorem routes_bijective (n : Fin 24) : Function.Bijective (route n) := by
  exact (Finite.injective_iff_bijective).mp ((show ∀ n : Fin 24, Function.Injective (route n) by decide) n)

theorem perm_has_route (p : Equiv.Perm V) : ∃ n, route n = ⇑p := by
  have finite : ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      ∃ n : Fin 24, route n 0=a ∧ route n 1=b ∧ route n 2=c ∧ route n 3=d := by decide
  obtain ⟨n,A,B,C,D⟩ := finite (p 0) (p 1) (p 2) (p 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨n,funext (fun i => by fin_cases i <;> assumption)⟩

def anyRoute (P : V → V → V → V → Prop) := P 0 1 2 3 ∨ P 0 1 3 2 ∨ P 0 2 1 3 ∨ P 0 2 3 1 ∨ P 0 3 1 2 ∨ P 0 3 2 1 ∨ P 1 0 2 3 ∨ P 1 0 3 2 ∨ P 1 2 0 3 ∨ P 1 2 3 0 ∨ P 1 3 0 2 ∨ P 1 3 2 0 ∨ P 2 0 1 3 ∨ P 2 0 3 1 ∨ P 2 1 0 3 ∨ P 2 1 3 0 ∨ P 2 3 0 1 ∨ P 2 3 1 0 ∨ P 3 0 1 2 ∨ P 3 0 2 1 ∨ P 3 1 0 2 ∨ P 3 1 2 0 ∨ P 3 2 0 1 ∨ P 3 2 1 0

theorem anyRoute_iff (P : V → V → V → V → Prop) :
    anyRoute P ↔ ∃ e : Equiv.Perm V, P (e 0) (e 1) (e 2) (e 3) := by
  have h : anyRoute P ↔ ∃ n : Fin 24, P (route n 0) (route n 1) (route n 2) (route n 3) := by
    constructor
    · intro h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
      · exact ⟨6,h⟩
      · exact ⟨7,h⟩
      · exact ⟨8,h⟩
      · exact ⟨9,h⟩
      · exact ⟨10,h⟩
      · exact ⟨11,h⟩
      · exact ⟨12,h⟩
      · exact ⟨13,h⟩
      · exact ⟨14,h⟩
      · exact ⟨15,h⟩
      · exact ⟨16,h⟩
      · exact ⟨17,h⟩
      · exact ⟨18,h⟩
      · exact ⟨19,h⟩
      · exact ⟨20,h⟩
      · exact ⟨21,h⟩
      · exact ⟨22,h⟩
      · exact ⟨23,h⟩
    · rintro ⟨n,h⟩
      fin_cases n <;> simp only [anyRoute] <;> first | exact Or.inl h | (repeat' first | exact h | exact Or.inl h | apply Or.inr)
  rw [h]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨Equiv.ofBijective _ (routes_bijective n),hn⟩
  · rintro ⟨e,he⟩
    obtain ⟨n,hn⟩ := perm_has_route e
    exact ⟨n,by simpa only [hn] using he⟩

theorem coords_qOrbit (s : State) (q r : Position) :
    qOrbit s q r ↔ ∃ e : Equiv.Perm V, (∀ i,s.q (e i)=q i) ∧ (∀ i,s.r (e i)=r i) := by
  constructor
  · rintro ⟨e,hq,hr⟩
    exact ⟨e.symm,fun i => by simp [hq],fun i => by simp [hr]⟩
  · rintro ⟨e,hq,hr⟩
    refine ⟨e.symm,funext (fun i => ?_),funext (fun i => ?_)⟩
    · simpa using hq (e.symm i)
    · simpa using hr (e.symm i)

theorem at4 {P : V → Prop} : (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h;exact ⟨h _,h _,h _,h _⟩
  · rintro ⟨a,b,c,d⟩ i;fin_cases i <;> assumption

theorem orbit4 (s : State) (a b c d A B C D : ℕ) :
    qOrbit s ![a,b,c,d] ![A,B,C,D] ↔ anyRoute (fun i j u v =>
      s.q i=a ∧ s.q j=b ∧ s.q u=c ∧ s.q v=d ∧
      s.r i=A ∧ s.r j=B ∧ s.r u=C ∧ s.r v=D) := by
  rw [coords_qOrbit,anyRoute_iff]
  simp only [at4,and_assoc]
  rfl
end PebbleEndpoint
#print axioms PebbleEndpoint.orbit4
