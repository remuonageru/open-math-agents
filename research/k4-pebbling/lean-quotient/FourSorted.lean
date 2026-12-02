import Four
import Canonical

namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleH4 PebbleQuotient QRTrees

def orderedValues (s : State) (f : Fin 4 → Fin 4) : Board ℤ := fun i => s.r (f i)

theorem canonical_iff_order (s : State) (e : Equiv.Perm (Fin 4)) :
    canonical s e ↔ ordered (s.q ∘ e) (orderedValues s e) := by
  have cmp (i j : Fin 4) : skey s (e i) ≤ skey s (e j) ↔
      if s.q (e i) ≤ s.q (e j) then (s.r (e i):ℤ) ≤ s.r (e j) else (s.r (e i):ℤ) < s.r (e j) := by
    rw [skey,skey,Prod.Lex.toLex_le_toLex]
    split <;> omega
  constructor
  · intro h
    exact ⟨(cmp 0 1).mp (h (by decide : (0:Fin 4)≤1)),(cmp 1 2).mp (h (by decide : (1:Fin 4)≤2)),
      (cmp 2 3).mp (h (by decide : (2:Fin 4)≤3))⟩
  · rintro ⟨ab,bc,cd⟩
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact (cmp 0 1).mpr ab
    · exact (cmp 1 2).mpr bc
    · exact (cmp 2 3).mpr cd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem layout_injective : Function.Injective layout := by
  change ∀ i j : Fin 35, layout i=layout j → i=j
  decide +kernel

/-- All permutation witnesses in the four-token predicate select the same
residual/quotient tuple, even when some pairs are equal. -/
theorem four_sorted_iff (k : ℕ) (s : State) (e : Equiv.Perm (Fin 4)) (row : Fin 35)
    (sorted : canonical s e) (hq : s.q ∘ e=layout row) :
    Four k s.q s.r ↔ prediction row k (orderedValues s e) := by
  constructor
  · rintro ⟨n,f,q,orderedF,p⟩
    have orderF : canonical s f := (canonical_iff_order _ _).mpr (q ▸ orderedF)
    have same := Tuple.unique_monotone (f:=skey s) orderF sorted
    have qe (i : Fin 4) : s.q (f i)=s.q (e i) := congrArg (fun z => (ofLex z).2) (congrFun same i)
    have re (i : Fin 4) : s.r (f i)=s.r (e i) := congrArg (fun z => (ofLex z).1) (congrFun same i)
    have equal : n=row := layout_injective (q.symm.trans ((funext qe).trans hq))
    subst n
    change prediction row (k:ℤ) (fun i => (s.r (e i):ℤ))
    simpa only [re] using p
  · intro h
    refine ⟨row,e,hq,?_,h⟩
    exact hq ▸ (canonical_iff_order _ _).mp sorted

end PebbleEndpoint
#print axioms PebbleEndpoint.four_sorted_iff
