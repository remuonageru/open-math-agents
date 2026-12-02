import Gaps
import Permute

namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637

abbrev Vert := Fin 4
abbrev Route := Vert → Vert
abbrev Routes := Vert → Vert → Route

abbrev lowOrder (c : State) (f : Route) :=
  (c.q (f 0)=2 ∧ c.q (f 1)=0 ∧ c.q (f 2)=0 ∧ c.q (f 3)=0 ∧
    c.r (f 1) ≤ c.r (f 2) ∧ c.r (f 2) ≤ c.r (f 3)) ∨
  (c.q (f 0)=1 ∧ c.q (f 1)=1 ∧ c.q (f 2)=0 ∧ c.q (f 3)=0 ∧
    c.r (f 0) ≤ c.r (f 1) ∧ c.r (f 2) ≤ c.r (f 3))

abbrev hiOrder (c : State) (f : Route) :=
  ∀ a b, a ≤ b → c.r (f a)<c.r (f b) ∨
    c.r (f a)=c.r (f b) ∧ c.q (f a) ≤ c.q (f b)

abbrev allDiff (f : Route) := ∀ a b, f a = f b → a=b

abbrev orderOK (m : State) (i j : Vert) (f : Route) :=
  allDiff f ∧ if m.r j=0 then lowOrder (m.step 16 i j) f else hiOrder (m.step 16 i j) f

abbrev routeOK (m : State) (t : Routes) := ∀ i j, i≠j → 0 < m.q i → orderOK m i j (t i j)

def rawReply (k : ℕ) (s : State) (i j : Vert) (f : Route) :=
  let c := s.step k i j
  if s.r j=0 then
    if c.q (f 0)=2 then ExactTwo.C (c.r (f 0)) (c.r (f 1)) (c.r (f 2)) (c.r (f 3))
    else ExactTwo.S (c.r (f 0)) (c.r (f 1)) (c.r (f 2)) (c.r (f 3))
  else threeRaw (((c.q (f 0)*4+c.q (f 1))*4+c.q (f 2))*4+c.q (f 3))
    k (c.r (f 0)) (c.r (f 1)) (c.r (f 2)) (c.r (f 3))

theorem rawReply_iff {m s : State} (g : SameGaps s m) {k : ℕ} (hk : 0<k)
    (hb : s.bounded k) (cap : ∀ a,m.r a<16) (hr : s.rank=3)
    {i j : Vert} (L : s.legal i j) (f : Route) (ok : orderOK m i j f) :
    rawReply k s i j f ↔ lossUnder k (s.step k i j) := by
  obtain ⟨hinj,ord⟩ := ok
  let e : Equiv.Perm Vert := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  have ef (a : Vert) : e a=f a := rfl
  have rq (a : Vert) := congrFun (g.step_q i j k) (f a)
  have rank := rank_step (k:=k) L
  rw [hr] at rank
  by_cases z:m.r j=0
  · have zz := (g.zero_at j).mpr z
    have rr : (s.step k i j).rank=2 := by rw [if_pos zz] at rank; omega
    rw [if_pos z] at ord
    have ord' (a b : Vert) := @SameGaps.step_order_zero s m g k hb cap i j z (f a) (f b)
    rcases ord with h|h
    · obtain ⟨q0,q1,q2,q3,r12,r23⟩ := h
      have E := two_at_col hk (step_bounded hb i j) rr e
        ((rq 0).trans q0) ((rq 1).trans q1) ((rq 2).trans q2) ((rq 3).trans q3)
        (ord' _ _ r12) (ord' _ _ r23)
      simpa only [rawReply,lossUnder,rr,zz,if_pos,ef,(rq 0).trans q0] using E.symm
    · obtain ⟨q0,q1,q2,q3,r01,r23⟩ := h
      have E := two_at_split hk (step_bounded hb i j) rr e
        ((rq 0).trans q0) ((rq 1).trans q1) ((rq 2).trans q2) ((rq 3).trans q3)
        (ord' _ _ r01) (ord' _ _ r23)
      have nottwo : (s.step k i j).q (f 0)≠2 := by rw [(rq 0).trans q0]; decide
      simpa only [rawReply,lossUnder,rr,zz,if_pos,if_neg nottwo,ef] using E.symm
  · have zz : s.r j≠0 := fun h => z ((g.zero_at j).mp h)
    have rr : (s.step k i j).rank≠2 := by rw [if_neg zz] at rank; omega
    rw [if_neg z] at ord
    have can : canonical (s.step k i j) e := by
      intro a b hab
      apply Prod.Lex.toLex_le_toLex.mpr
      rcases ord a b hab with ab|⟨ab,qq⟩
      · left
        exact lt_of_not_ge (fun h => (not_le_of_gt ab) ((g.step_order_pos z k (f b) (f a)).mp h))
      · right
        refine ⟨le_antisymm ((g.step_order_pos z k (f a) (f b)).mpr ab.le)
          ((g.step_order_pos z k (f b) (f a)).mpr ab.ge),?_⟩
        simpa only [ef,rq] using qq
    simpa only [rawReply,if_neg zz,lossUnder,if_neg rr,codeAt,ef] using (three_sorted can k).symm

def rawAll (k : ℕ) (s : State) (t : Routes) := ¬∃ i j, s.legal i j ∧ rawReply k s i j (t i j)

theorem rawAll_iff {m s : State} (g : SameGaps s m) {k : ℕ} (hk : 0<k)
    (hb : s.bounded k) (cap : ∀ a,m.r a<16) (hr : s.rank=3) (t : Routes) (ok : routeOK m t) :
    rawAll k s t ↔ ∀ i j, s.legal i j → ¬lossUnder k (s.step k i j) := by
  have imp i j (L : s.legal i j) :=
    rawReply_iff g hk hb cap hr L (t i j) (ok i j L.1 (g.q ▸ L.2))
  constructor
  · intro h i j l hg
    exact h ⟨i,j,l,(imp _ _ l).mpr hg⟩
  · rintro h ⟨i,j,l,hg⟩
    exact h i j l ((imp _ _ l).mp hg)

theorem exists4 (P : Vert → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i,h⟩; fin_cases i <;> tauto
  · rintro (h|h|h|h)
    exact ⟨0,h⟩
    exact ⟨1,h⟩
    exact ⟨2,h⟩
    exact ⟨3,h⟩
end QRTrees
#print axioms QRTrees.rawAll_iff
