import Induction
import RawThree

namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637

def skey (s : State) (i : Fin 4) : ℕ ×ₗ ℕ := toLex (s.r i,s.q i)
def canonical (s : State) (e : Equiv.Perm (Fin 4)) := Monotone (skey s ∘ e)
theorem has_canonical (s : State) : ∃ e, canonical s e :=
  ⟨Tuple.sort (skey s),Tuple.monotone_sort _⟩

def codeAt (base : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :=
  ((s.q (e 0)*base+s.q (e 1))*base+s.q (e 2))*base+s.q (e 3)

abbrev Raw := ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop

def rawAt (base : ℕ) (raw : Raw) (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) :=
  raw (codeAt base s e) k (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3))

def liftRaw (base : ℕ) (raw : Raw) (k : ℕ) (s : State) :=
  ∃ e, canonical s e ∧ rawAt base raw k s e

theorem liftRaw_sorted_iff (base : ℕ) (raw : Raw) (k : ℕ) (s : State)
    (e : Equiv.Perm (Fin 4)) (he : canonical s e) :
    liftRaw base raw k s ↔ rawAt base raw k s e := by
  refine ⟨?_,fun h => ⟨e,he,h⟩⟩
  rintro ⟨f,hf,h⟩
  have same := Tuple.unique_monotone (f:=skey s) hf he
  have qeq (i : Fin 4) : s.q (f i)=s.q (e i) := congrArg (fun z => (ofLex z).2) (congrFun same i)
  have req (i : Fin 4) : s.r (f i)=s.r (e i) := congrArg (fun z => (ofLex z).1) (congrFun same i)
  simpa only [rawAt,codeAt,qeq,req] using h

theorem canon_residue {s : State} {e : Equiv.Perm (Fin 4)} (he : canonical s e)
    {i j : Fin 4} (h : i ≤ j) : s.r (e i) ≤ s.r (e j) := by
  rcases Prod.Lex.toLex_le_toLex.mp (he h) with h|⟨h,_⟩
  · exact h.le
  · exact h.le

def three := liftRaw 4 threeRaw

theorem three_sorted {s : State} {e : Equiv.Perm (Fin 4)} (he : canonical s e) (k : ℕ) :
    three k s ↔ threeRaw (codeAt 4 s e) k (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3)) :=
  liftRaw_sorted_iff 4 threeRaw k s e he

end QRTrees
#print axioms QRTrees.three_sorted
