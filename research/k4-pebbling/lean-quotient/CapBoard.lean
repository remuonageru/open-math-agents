import CapOrbit
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637 PebbleQuotient QRTrees
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem row_cover : ∀ a b c d : Fin 5, a.val+b.val+c.val+d.val=4 →
    ∃ row : Fin 35, layout row = ![a.val,b.val,c.val,d.val] := by decide

theorem layout_of_rank {s : State} (rank : s.rank=4) (e : Equiv.Perm (Fin 4)) :
    ∃ row : Fin 35, s.q ∘ e=layout row := by
  have sum : (∑ i,s.q (e i))=4 := (Equiv.sum_comp e s.q).trans rank
  rw [Fin.sum_univ_four] at sum
  obtain ⟨row,h⟩:=row_cover ⟨s.q (e 0),by omega⟩ ⟨s.q (e 1),by omega⟩
    ⟨s.q (e 2),by omega⟩ ⟨s.q (e 3),by omega⟩ (by simpa using sum)
  refine ⟨row,?_⟩
  rw [h]; funext j; fin_cases j <;> rfl

theorem ordered_of_canonical {s : State} {e : Equiv.Perm (Fin 4)} (h : canonical s e) :
    ordered (s.q ∘ e) (fun i => (s.r (e i) : ℤ)) := by
  have pair (i j : Fin 4) (lt : i ≤ j) := Prod.Lex.toLex_le_toLex.mp (h lt)
  have edge (i j : Fin 4) (lt : i ≤ j) :
      if s.q (e i) ≤ s.q (e j) then (s.r (e i):ℤ) ≤ s.r (e j) else (s.r (e i):ℤ) < s.r (e j) := by
    have cmp := pair i j lt
    change s.r (e i)<s.r (e j) ∨ s.r (e i)=s.r (e j) ∧ s.q (e i) ≤ s.q (e j) at cmp
    split <;> omega
  exact ⟨edge 0 1 (by decide),edge 1 2 (by decide),edge 2 3 (by decide)⟩

private theorem cap_ordered {k : ℕ} {s : State} (hb : s.bounded k) (e : Equiv.Perm (Fin 4))
    (caps : ∃ i j, i≠j ∧ s.r i=k ∧ s.r j=k) {v : Board ℤ}
    (hv : v=fun a => (s.r (e a):ℤ)) (mon : v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3) :
    v 2=k ∧ v 3=k := by
  obtain ⟨i,j,ne,hi,hj⟩:=caps
  have vali : v (e.symm i)=k := by simp [hv,hi]
  have valj : v (e.symm j)=k := by simp [hv,hj]
  have bound (w : Fin 4) : v w ≤ k := by rw [hv];change (s.r (e w):ℤ) ≤ (k:ℤ);exact_mod_cast hb (e w)
  have h2 : v 2=k := by
    by_contra no
    have unique (w : Fin 4) (hw : v w=k) : w=3 := by
      have t:=bound 2
      fin_cases w
      · change v 0=k at hw; omega
      · change v 1=k at hw; omega
      · change v 2=k at hw; omega
      · rfl
    exact ne (e.symm.injective ((unique _ vali).trans (unique _ valj).symm))
  exact ⟨h2,by have t:=bound 3; omega⟩

private theorem sorted_caps {k : ℕ} {s : State} (hk : 9≤k) (odd : Odd k) (hb : s.bounded k)
    (hr : s.rank=4) (even : Even (s.total k)) (limit : s.total k≤7*k-1)
    (caps : ∃ i j, i≠j ∧ s.r i=k ∧ s.r j=k)
    (row : Fin 35) (e : Equiv.Perm (Fin 4)) (hq : s.q∘e=layout row)
    (ord : ordered (layout row) (fun i => (s.r (e i):ℤ))) :
    cap4 k s.q (fun i => (s.r i:ℤ)) ↔ prediction row k (fun i => (s.r (e i):ℤ)) := by
  let v : Board ℤ := fun i => s.r (e i)
  change ordered (layout row) v at ord
  have mono : v 0≤v 1 ∧ v 1≤v 2 ∧ v 2≤v 3 := by
    obtain ⟨a,b,c⟩:=ord
    split at a <;> split at b <;> split at c <;> omega
  obtain ⟨hc,hd⟩ := cap_ordered hb e caps (v:=v) rfl mono
  have hv : v=![v 0,v 1,(k:ℤ),k] := by
    funext i; fin_cases i <;> first | rfl | exact hc | exact hd
  have norm := total_eq s k
  rw [hr,←Equiv.sum_comp e s.r,Fin.sum_univ_four] at norm
  have nr : v 0+v 1+v 2+v 3+4*((k:ℤ)+1)=(s.total k:ℤ) := by
    change (s.r (e 0):ℤ)+(s.r (e 1):ℤ)+(s.r (e 2):ℤ)+(s.r (e 3):ℤ)+4*((k:ℤ)+1)=(s.total k:ℤ)
    exact_mod_cast (by omega : s.r (e 0)+s.r (e 1)+s.r (e 2)+s.r (e 3)+4*(k+1)=s.total k)
  have ord' : ordered (layout row) ![v 0,v 1,(k:ℤ),k] := hv ▸ ord
  obtain ⟨x,hx⟩:=even; obtain ⟨y,hy⟩:=odd
  have ch := cap4_iff_prediction row (k:ℤ) (v 0) (v 1) (by omega) (by omega)
    (by change (0:ℤ) ≤ s.r (e 0);omega) ord' (by omega) (by omega)
  rw [←hv,←hq] at ch
  change cap4 k s.q (fun i => (s.r i:ℤ)) ↔ prediction row k v
  exact (cap4_perm k s.q (fun i => (s.r i:ℤ)) e).symm.trans ch

/-- Full four-token classifier on the surface with two distinct maximal residues. -/
theorem cap4_iff_four (s : State) (k : ℕ) (hk : 9≤k) (odd : Odd k) (hb : s.bounded k)
    (hr : s.rank=4) (even : Even (s.total k)) (limit : s.total k≤7*k-1)
    (caps : ∃ i j, i≠j ∧ s.r i=k ∧ s.r j=k) :
    cap4 (k:ℤ) s.q (fun i => (s.r i:ℤ)) ↔ Four k s.q s.r := by
  constructor
  · intro h
    obtain ⟨e,he⟩:=has_canonical s
    obtain ⟨row,hq⟩:=layout_of_rank hr e
    have ord:=ordered_of_canonical he
    rw [hq] at ord
    exact ⟨row,e,hq,ord,(sorted_caps hk odd hb hr even limit caps row e hq ord).mp h⟩
  · rintro ⟨row,e,hq,ord,h⟩
    exact (sorted_caps hk odd hb hr even limit caps row e hq ord).mpr h
end PebbleEndpoint
#print axioms PebbleEndpoint.cap4_iff_four
