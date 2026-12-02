import RankTwo
import Canonical
namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637

/-- Adjacent residues agree in gap class: zero, one or at least two. -/
def Gap (a b x y : ℕ) := (b=a ∧ y=x) ∨ (b=a+1 ∧ y=x+1) ∨ (a+2≤b ∧ x+2≤y)

structure SameGaps (s m : State) : Prop where
  q : s.q=m.q
  zero : s.r 0=0 ↔ m.r 0=0
  ab : Gap (s.r 0) (s.r 1) (m.r 0) (m.r 1)
  bc : Gap (s.r 1) (s.r 2) (m.r 1) (m.r 2)
  cd : Gap (s.r 2) (s.r 3) (m.r 2) (m.r 3)

lemma Gap.trans {a b c x y z : ℕ} (h : Gap a b x y) (h' : Gap b c y z) : Gap a c x z := by
  unfold Gap at *; rcases h with h|h|h <;> rcases h' with g|g|g <;> omega

theorem SameGaps.pair {s m : State} (g : SameGaps s m) (i j : Fin 4) (h : i≤j) :
    Gap (s.r i) (s.r j) (m.r i) (m.r j) := by
  have ab := g.ab;have bc:=g.bc;have cd:=g.cd
  fin_cases i <;> fin_cases j <;> first | exact g.ab | exact g.bc | exact g.cd | exact ab.trans bc | exact bc.trans cd | exact (ab.trans bc).trans cd | exact Or.inl ⟨rfl,rfl⟩ | exact False.elim (by revert h;decide)

theorem SameGaps.zero_at {s m : State} (g : SameGaps s m) (i : Fin 4) : s.r i=0 ↔ m.r i=0 := by
  have a := g.pair 0 i (Fin.zero_le _)
  have z := g.zero
  rcases a with h|h|h <;> omega

theorem SameGaps.ordered {s m : State} (g : SameGaps s m) (i j : Fin 4) (a b : ℕ) (ha : a≤1) (hb : b≤1) :
    (s.r i-a ≤ s.r j-b ↔ m.r i-a ≤ m.r j-b) := by
  have zi:=g.zero_at i;have zj:=g.zero_at j
  rcases le_total i j with h|h
  · rcases g.pair i j h with e|e|e <;> omega
  · rcases g.pair j i h with e|e|e <;> omega

theorem SameGaps.step_q {s m : State} (g : SameGaps s m) (i j : Fin 4) (k : ℕ) :
    (s.step k i j).q=(m.step 16 i j).q := by
  have z := g.zero_at j
  funext t
  simp only [State.step,g.q,ne_eq,z]

theorem SameGaps.step_order_pos {s m : State} (g : SameGaps s m) {i j : Fin 4}
    (z : m.r j ≠ 0) (k : ℕ) (a b : Fin 4) :
    (s.step k i j).r a ≤ (s.step k i j).r b ↔ (m.step 16 i j).r a ≤ (m.step 16 i j).r b := by
  have zz : s.r j≠0 := fun h => z ((g.zero_at j).mp h)
  by_cases u:a=j <;> by_cases v:b=j
  · simp [u,v]
  · simpa [State.step,u,v,zz,z] using g.ordered j b 1 0 (by decide) (by decide)
  · simpa [State.step,u,v,zz,z] using g.ordered a j 0 1 (by decide) (by decide)
  · simpa [State.step,u,v] using g.ordered a b 0 0 (by decide) (by decide)

theorem SameGaps.step_order_zero {s m : State} (g : SameGaps s m) (k : ℕ)
    (hb : s.bounded k) (cap : ∀ a,m.r a<16) {i j : Fin 4} (z : m.r j=0)
    {a b : Fin 4} (le : (m.step 16 i j).r a ≤ (m.step 16 i j).r b) :
    (s.step k i j).r a ≤ (s.step k i j).r b := by
  have zz := (g.zero_at j).mpr z
  by_cases u:a=j <;> by_cases v:b=j
  · simp [u,v]
  · have absurd : 16 ≤ m.r b := by simpa [State.step,u,v,z] using le
    exact False.elim ((not_le_of_gt (cap b)) absurd)
  · simpa [State.step,u,v,zz] using hb a
  · have hl : m.r a ≤ m.r b := by simpa [State.step,u,v] using le
    simpa [State.step,u,v] using (g.ordered a b 0 0 (by decide) (by decide)).mpr hl

end QRTrees
