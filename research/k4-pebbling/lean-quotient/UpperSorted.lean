import UpperEndpoint
import Permute

namespace PebbleEndpoint
open PebbleQuotient PebbleH4 QRTrees OMA.S_oeis_a347637

theorem four_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :
    Four k (label s e).q (label s e).r ↔ Four k s.q s.r := by
  constructor
  · rintro ⟨n,f,q,ord,p⟩
    exact ⟨n,f.trans e,q,ord,p⟩
  · rintro ⟨n,f,q,ord,p⟩
    refine ⟨n,f.trans e.symm,?_,?_,?_⟩
    · funext a
      simpa [label] using congrFun q a
    · simpa only [label,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using ord
    · simpa only [label,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using p

theorem reordered_comp {A : Type*} (p q : Board A) (e : Equiv.Perm (Fin 4)) :
    Reordered (p ∘ e) q ↔ Reordered p q := by
  have h : Reordered (p ∘ e) p := ⟨e,rfl⟩
  exact ⟨h.symm.trans,h.trans⟩

private theorem map_pair {A B : Type*} (f : A → B) {p : Board A} (h : PairZ p) : PairZ (f ∘ p) := by
  rcases h with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · exact Or.inl ⟨congrArg f h,congrArg f j⟩
  · exact Or.inr (.inl ⟨congrArg f h,congrArg f j⟩)
  · exact Or.inr (.inr ⟨congrArg f h,congrArg f j⟩)

private theorem pair_comp {A : Type*} {p : Board A} (hp : PairZ p) (e : Equiv.Perm (Fin 4)) : PairZ (p ∘ e) := by
  have via (t : Fin 4 → Fin 2) (v : Fin 2 → A) (h : p=v ∘ t)
      (ok : ∀ f : Equiv.Perm (Fin 4),PairZ (t ∘ f)) : PairZ (p ∘ e) := by
    rw [h]
    exact map_pair v (ok e)
  rcases hp with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply via ![0,0,1,1] ![p 0,p 2] _ (by unfold PairZ; decide)
    funext i; fin_cases i <;> simp [a,b]
  · apply via ![0,1,0,1] ![p 0,p 1] _ (by unfold PairZ; decide)
    funext i; fin_cases i <;> simp [a,b]
  · apply via ![0,1,1,0] ![p 0,p 1] _ (by unfold PairZ; decide)
    funext i; fin_cases i <;> simp [a,b]

theorem paired_label {A : Type*} (p : Board A) (e : Equiv.Perm (Fin 4)) : PairZ (p ∘ e) ↔ PairZ p := by
  constructor
  · intro h
    have H := pair_comp h e.symm
    simpa [Function.comp_def] using H
  · exact fun h => pair_comp h e

theorem five_label (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) :
    Five k (p ∘ e) ↔ Five k p := by simp only [Five, reordered_comp]

theorem six_label (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) :
    Six k (p ∘ e) ↔ Six k p := by simp only [Six,reordered_comp,paired_label]

theorem classifier_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :
    classifier k (label s e) ↔ classifier k s := by
  unfold classifier model
  rw [label_rank]
  cases H:s.rank with
  | zero => rfl
  | succ a =>
    rcases a with _|a; · rfl
    rcases a with _|a; · exact two_label _ _
    rcases a with _|a; · exact three_label _ _ _
    rcases a with _|a; · exact four_label _ _ _
    rcases a with _|a; · exact five_label k (s.board k) e
    rcases a with _|a; · exact six_label k (s.board k) e
    rfl

def allMoves (k : ℕ) (P : State → Prop) (s : State) :=
  ∀ i j, s.legal i j → P (s.step k i j)

def someMove (k : ℕ) (P : State → Prop) (s : State) :=
  ∃ i j, s.legal i j ∧ P (s.step k i j)

def secondReply (k : ℕ) (s : State) :=
  if s.rank=3 then ¬classifier k s else someMove k (classifier k) s

abbrev symmetricP (P : State → Prop) := ∀ s e, P (label s e) ↔ P s

theorem allMoves_label (k : ℕ) {P : State → Prop} (sym : symmetricP P) : symmetricP (allMoves k P) := by
  intro s e
  constructor
  · intro h i j L
    have lm : (label s e).legal (e.symm i) (e.symm j) :=
      (label_legal _ _ _ _).mpr (by simpa using L)
    have hr := h _ _ lm
    rw [label_step,sym] at hr
    simpa using hr
  · intro h i j L
    rw [label_step,sym]
    exact h _ _ ((label_legal _ _ _ _).mp L)

theorem someMove_label (k : ℕ) {P : State → Prop} (sym : symmetricP P) : symmetricP (someMove k P) := by
  intro s e
  constructor
  · rintro ⟨i,j,L,H⟩
    rw [label_step,sym] at H
    exact ⟨e i,e j,(label_legal _ _ _ _).mp L,H⟩
  · rintro ⟨i,j,L,H⟩
    refine ⟨e.symm i,e.symm j,(label_legal _ _ _ _).mpr (by simpa using L),?_⟩
    rw [label_step,sym]
    simpa using H

theorem secondReply_label (k : ℕ) : symmetricP (secondReply k) := by
  intro s e
  unfold secondReply
  rw [label_rank]
  split
  · exact not_congr (classifier_label k _ _)
  · exact someMove_label k (classifier_label k) s e

def rowObligation (k : ℕ) (s : State) : Prop :=
  classifier k s ↔ allMoves k (secondReply k) s

theorem rowObligation_label (k : ℕ) : symmetricP (rowObligation k) := by
  intro s e
  unfold rowObligation
  rw [classifier_label,allMoves_label k (secondReply_label k)]

theorem upper_of_sorted (k : ℕ)
    (rows : ∀ s : State, canonical s (Equiv.refl _) → s.bounded k →
       4 ≤ s.rank → s.rank ≤ 6 → Even (s.total k) → s.total k ≤ 7*k+1 → rowObligation k s) :
    closedUpper k (classifier k) := by
  intro s hb lo hi even bound
  obtain ⟨e,he⟩ := has_canonical s
  have tot : (label s e).total k=s.total k := Equiv.sum_comp e (s.board k)
  exact (rowObligation_label k s e).mp
    (rows _ (label_canonical he) (label_bounded _ _ _ hb) (by simpa [label_rank] using lo)
      (by simpa [label_rank] using hi) (tot ▸ even) (tot ▸ bound))

end PebbleEndpoint
#print axioms PebbleEndpoint.upper_of_sorted
