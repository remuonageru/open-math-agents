import UpperSorted
import FourSorted
import SixGeometry

namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleH4 PebbleQuotient QRTrees

private theorem sorted_pairs {A : Type*} [LinearOrder A] {v : Fin 4 → A} (h : Monotone v)
    (p : PairZ v) : v 0=v 1 ∧ v 2=v 3 := by
  have a := h (by decide : (0:Fin 4)≤1)
  have b := h (by decide : (1:Fin 4)≤2)
  have c := h (by decide : (2:Fin 4)≤3)
  rcases p with p|⟨p,q⟩|⟨p,q⟩
  · exact p
  · exact ⟨le_antisymm a (p ▸ b),le_antisymm c (q ▸ b)⟩
  · refine ⟨le_antisymm a (by simpa only [p] using b.trans c),?_⟩
    exact le_antisymm c (by simpa only [←p] using a.trans b)

private theorem paired_keys {s : State} (h : pairDigits s) : PairZ (skey s) := by
  have conv (i j : Fin 4) (eq : (s.q i,s.r i)=(s.q j,s.r j)) : skey s i=skey s j := by
    obtain ⟨q,r⟩ := Prod.mk.inj eq
    simp [skey,q,r]
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨conv _ _ a,conv _ _ b⟩
  · exact Or.inr (.inl ⟨conv _ _ a,conv _ _ b⟩)
  · exact Or.inr (.inr ⟨conv _ _ a,conv _ _ b⟩)

private theorem paired_preds (k a b : ℤ) (odd : k%2=1) (lo : 0≤a) (ab : a≤b) (hi : b≤k)
    (bound : 2*a+2*b≤3*k-3) :
    row2 k a a b b ∧ row20 k a a b b ∧ row30 k a a b b := by
  unfold row2 row20 row30
  grind only

theorem four_of_paired (k : ℕ) (odd : Odd k) (s : State) (hb : s.bounded k)
    (rank : s.rank=4) (cap : s.total k ≤ 7*k+1) (P : PairZ (s.board k)) : Four k s.q s.r := by
  have pair := paired_keys ((pairDigits_iff s k hb).mpr P)
  obtain ⟨e,he⟩ := has_canonical s
  obtain ⟨eq0,eq2⟩ := sorted_pairs he ((paired_label (skey s) e).mpr pair)
  have Q0 : s.q (e 0)=s.q (e 1) := congrArg (fun x => (ofLex x).2) eq0
  have Q2 : s.q (e 2)=s.q (e 3) := congrArg (fun x => (ofLex x).2) eq2
  have R0 : s.r (e 0)=s.r (e 1) := congrArg (fun x => (ofLex x).1) eq0
  have R2 : s.r (e 2)=s.r (e 3) := congrArg (fun x => (ofLex x).1) eq2
  have eq := total_eq s k
  rw [rank,←Equiv.sum_comp e s.r,Fin.sum_univ_four,←R0,←R2] at eq
  have sorted := canon_residue he (by decide : (0:Fin 4)≤2)
  obtain ⟨h2,h20,h30⟩ := paired_preds (k:ℤ) (s.r (e 0)) (s.r (e 2))
    (by obtain ⟨t,ht⟩:=odd;omega) (by omega) (by exact_mod_cast sorted)
    (by exact_mod_cast hb (e 2)) (by omega)
  have sum : (∑ i,s.q (e i))=4 := (Equiv.sum_comp e s.q).trans rank
  rw [Fin.sum_univ_four,←Q0,←Q2] at sum
  have which : (s.q (e 0)=0 ∧ s.q (e 2)=2) ∨ (s.q (e 0)=1 ∧ s.q (e 2)=1) ∨
       (s.q (e 0)=2 ∧ s.q (e 2)=0) := by omega
  rcases which with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply (four_sorted_iff k s e 2 he (by funext i; fin_cases i <;> simp [layout,←Q0,←Q2,a,b])).mpr
    change row2 k (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3))
    simpa only [←R0,←R2] using h2
  · apply (four_sorted_iff k s e 20 he (by funext i; fin_cases i <;> simp [layout,←Q0,←Q2,a,b])).mpr
    change row20 k (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3))
    simpa only [←R0,←R2] using h20
  · apply (four_sorted_iff k s e 30 he (by funext i; fin_cases i <;> simp [layout,←Q0,←Q2,a,b])).mpr
    change row30 k (s.r (e 0)) (s.r (e 1)) (s.r (e 2)) (s.r (e 3))
    simpa only [←R0,←R2] using h30

/-- Pairing makes the quotient sum even as well as the number of pebbles. -/
theorem paired_even_rank {s : State} {k : ℕ} (hb : s.bounded k) (p : PairZ (s.board k)) : Even s.rank := by
  have pair := (pairDigits_iff s k hb).mpr p
  rcases pair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    obtain ⟨a,_⟩ := Prod.mk.inj a <;> obtain ⟨b,_⟩ := Prod.mk.inj b <;>
    unfold State.rank <;> rw [Fin.sum_univ_four]
  · exact ⟨s.q 0+s.q 2,by omega⟩
  · exact ⟨s.q 0+s.q 1,by omega⟩
  · exact ⟨s.q 0+s.q 1,by omega⟩

theorem classifier_of_paired {k : ℕ} (hk : 0<k) (odd : Odd k) {s : State} (hb : s.bounded k)
    (lo : 2 ≤ s.rank) (hi : s.rank ≤ 6) (bound : s.total k ≤ 7*k+1)
    (pair : PairZ (s.board k)) : classifier k s := by
  obtain ⟨t,ht⟩:=paired_even_rank hb pair
  have cases : s.rank=2 ∨ s.rank=4 ∨ s.rank=6 := by omega
  rcases cases with r|r|r
  · simpa only [classifier,model,r] using (two_iff hk hb r).mpr
      (OMA.R_oeis_a347637_R1.PebblingLift.paired_mirror k (s.board k) pair)
  · simpa only [classifier,model,r] using four_of_paired k odd s hb r bound pair
  · exact (show Six k (s.board k) → classifier k s by intro h;simpa [classifier,model,r] using h) (Or.inl pair)

end PebbleEndpoint
#print axioms PebbleEndpoint.classifier_of_paired
