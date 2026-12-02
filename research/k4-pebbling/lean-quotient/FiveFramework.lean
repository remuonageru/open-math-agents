import UpperEndpoint
import Routes
import Permute
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637 PebbleQuotient QRTrees

noncomputable def namedPerm (n : Fin 24) : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (routes_bijective n)
theorem namedPerm_apply (n : Fin 24) (i : Fin 4) : namedPerm n i = route n i := rfl

def withDigits (q0 q1 q2 q3 r0 r1 r2 r3 : ℕ) : State := ⟨![q0,q1,q2,q3],![r0,r1,r2,r3]⟩

def fiveReplies (k : ℕ) (s : State) := ∀ i j, s.legal i j →
  ∃ u v, (s.step k i j).legal u v ∧ classifier k ((s.step k i j).step k u v)

theorem state_eq {s m : State} (hq : ∀ i, s.q i=m.q i) (hr : ∀ i,s.r i=m.r i) : s=m := by
  cases s;cases m;congr <;> funext i <;> first | apply hq | apply hr

theorem canonical_of_edges {s : State} {e : Equiv.Perm (Fin 4)}
   (a : skey s (e 0) ≤ skey s (e 1)) (b : skey s (e 1) ≤ skey s (e 2))
   (c : skey s (e 2) ≤ skey s (e 3)) : canonical s e := by
  apply Fin.monotone_iff_le_succ.mpr
  intro j
  fin_cases j <;> first | exact a | exact b | exact c

theorem reordered_label {p t : Position} (e : Equiv.Perm (Fin 4)) : Reordered (p∘e) t ↔ Reordered p t := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨e.symm.trans f,funext (fun i => by simpa using congrFun h (e.symm i))⟩
  · rintro ⟨f,h⟩
    exact ⟨e.trans f,congrArg (fun v => v ∘ e) h⟩

theorem five_perm (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) : Five k (p∘e) ↔ Five k p := by
  unfold Five
  simp only [reordered_label]

theorem four_perm (k : ℕ) (q r : Position) (e : Equiv.Perm (Fin 4)) :
    Four k (q∘e) (r∘e) ↔ Four k q r := by
  constructor
  · rintro ⟨n,f,hq,ord,pred⟩
    exact ⟨n,f.trans e,hq,ord,pred⟩
  · rintro ⟨n,f,hq,ord,pred⟩
    refine ⟨n,f.trans e.symm,?_,?_,?_⟩
    · simpa [Function.comp_def] using hq
    · simpa [Function.comp_def] using ord
    · simpa [Function.comp_def] using pred

theorem classifier_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) (lo : 3 ≤ s.rank) (hi : s.rank ≤ 5) :
    classifier k (label s e) ↔ classifier k s := by
  have cases : s.rank=3 ∨ s.rank=4 ∨ s.rank=5 := by omega
  rcases cases with h|h|h <;> simp only [classifier,model,label_rank,h]
  · exact three_label k s e
  · exact four_perm k s.q s.r e
  · exact five_perm k (s.board k) e

theorem fiveReplies_label (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) (hr : s.rank=5)
    (resp : fiveReplies k s) : fiveReplies k (label s e) := by
  intro i j hi
  let c := s.step k (e i) (e j)
  have legal := (label_legal _ _ _ _).mp hi
  obtain ⟨u,v,hu,hw⟩:=resp _ _ legal
  have rc := rank_bounds (k:=k) legal
  have rg := rank_bounds (k:=k) hu
  refine ⟨e.symm u,e.symm v,?_,?_⟩
  · rw [label_step,label_legal]
    simpa using hu
  · rw [label_step,label_step]
    simp only [Equiv.apply_symm_apply]
    exact (classifier_label _ _ e (by omega) (by omega)).mpr hw

end PebbleEndpoint
namespace PebbleEndpoint
open PebbleQuotient OMA.S_oeis_a347637
theorem forFour {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro j;fin_cases j <;> assumption
theorem state_eq_four {s m : State}
    (q0 : s.q 0=m.q 0) (q1 : s.q 1=m.q 1) (q2 : s.q 2=m.q 2) (q3 : s.q 3=m.q 3)
    (r0 : s.r 0=m.r 0) (r1 : s.r 1=m.r 1) (r2 : s.r 2=m.r 2) (r3 : s.r 3=m.r 3) : s=m :=
  state_eq (forFour q0 q1 q2 q3) (forFour r0 r1 r2 r3)
theorem for_position_eq {p q : Position} (a : p 0=q 0) (b : p 1=q 1) (c : p 2=q 2) (d : p 3=q 3) : p=q :=
  funext (forFour a b c d)
end PebbleEndpoint
