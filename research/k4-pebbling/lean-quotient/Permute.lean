import RankTwo
import Canonical
namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637 Finset

def label (s : State) (e : Equiv.Perm (Fin 4)) : State := ⟨s.q ∘ e, s.r ∘ e⟩
theorem label_rank (s : State) (e : Equiv.Perm (Fin 4)) : (label s e).rank = s.rank :=
  Equiv.sum_comp e s.q
theorem label_bounded (s : State) (k : ℕ) (e : Equiv.Perm (Fin 4)) (hb : s.bounded k) :
    (label s e).bounded k := fun i => hb (e i)
theorem label_legal (s : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (label s e).legal i j ↔ s.legal (e i) (e j) := by simp [State.legal,label]
theorem label_step (s : State) (k : ℕ) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (label s e).step k i j = label (s.step k (e i) (e j)) e := by
  simp only [State.step,label,State.mk.injEq]
  constructor <;> funext a <;> simp only [Function.comp_apply,EmbeddingLike.apply_eq_iff_eq] <;> rfl

theorem two_label (s : State) (e : Equiv.Perm (Fin 4)) : two (label s e) ↔ two s := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.trans e,h⟩
  · rintro ⟨f,h⟩
    refine ⟨f.trans e.symm,?_⟩
    simpa only [label,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem liftRaw_label (base : ℕ) (raw : Raw) (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :
    liftRaw base raw k (label s e) ↔ liftRaw base raw k s := by
  constructor
  · rintro ⟨f,cf,hf⟩;exact ⟨f.trans e,cf,hf⟩
  · rintro ⟨f,cf,hf⟩
    refine ⟨f.trans e.symm,?_,?_⟩
    · intro i j hij
      simpa only [skey,label,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using cf hij
    · simpa only [rawAt,codeAt,label,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using hf

theorem three_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :
    three k (label s e) ↔ three k s := liftRaw_label _ _ _ _ _

def lossUnder (k : ℕ) (s : State) := if s.rank=2 then two s else three k s
theorem lossUnder_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :
    lossUnder k (label s e) ↔ lossUnder k s := by
  unfold lossUnder
  rw [label_rank]
  split <;> first | exact two_label _ _ | exact three_label _ _ _

theorem label_canonical {s : State} {e : Equiv.Perm (Fin 4)} (h : canonical s e) :
    canonical (label s e) (Equiv.refl _) := h

/-- A complete check in any sorted position proves the one-ply recurrence in every labeling. -/
theorem closedThree_of_sorted (k : ℕ)
    (sorted : ∀ s : State, s.bounded k → s.rank=3 → canonical s (Equiv.refl _) →
      (lossUnder k s ↔ ∀ i j, s.legal i j → ¬lossUnder k (s.step k i j))) :
    closedThree k (lossUnder k) := by
  intro s hb hr
  obtain ⟨e,he⟩ := has_canonical s
  have h := sorted (label s e) (label_bounded s k e hb)
    ((label_rank s e).trans hr) (label_canonical he)
  rw [lossUnder_label] at h
  refine h.trans ⟨?_,?_⟩
  · intro all i j legal
    have l : s.legal (e (e.symm i)) (e (e.symm j)) := by simpa using legal
    have result := all (e.symm i) (e.symm j) ((label_legal _ _ _ _).mpr l)
    rw [label_step,lossUnder_label] at result
    simpa using result
  · intro all i j legal
    rw [label_step,lossUnder_label]
    exact all _ _ ((label_legal _ _ _ _).mp legal)

end QRTrees
#print axioms QRTrees.closedThree_of_sorted
