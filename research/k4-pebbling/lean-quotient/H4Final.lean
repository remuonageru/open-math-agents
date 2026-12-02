import H4Bridge
import H4Equiv
import H4Verify
import PairSeven
import PeerReduction

namespace PebbleH4
open OMA.S_oeis_a347637

def NSafe (k : ℕ) (c : Position) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ k + 1 ≤ c i ∧ ∀ u v : Fin 4, u ≠ v →
    k + 1 ≤ move k c i j u → ¬ NAllowed k (move k (move k c i j) u v)

private theorem cast_move (k : ℕ) (c : Position) (i j : Fin 4) (legal : k+1≤c i) :
    (fun w => (move k c i j w : ℤ)) = zmove k (fun w => (c w : ℤ)) i j := by
  funext w
  by_cases wi : w=i
  · subst w
    simp [move,zmove,Nat.cast_sub legal]; omega
  · by_cases wj : w=j
    · subst w; simp [move,zmove,wi]
    · simp [move,zmove,wi,wj]

theorem nat_safe_of_zsafe (k : ℕ) (hk : 9≤k) (c : Position)
    (h : ZSafe k (fun w => (c w:ℤ))) : NSafe k c := by
  obtain ⟨i,j,ij,legal,answers⟩ := h
  change (k:ℤ)+1 ≤ (c i:ℤ) at legal
  have li : k+1≤c i := by exact_mod_cast legal
  refine ⟨i,j,ij,li,?_⟩
  intro u v uv lu ok
  have cast₁ := cast_move k c i j li
  have cast₂ := cast_move k (move k c i j) u v lu
  have ok' := (allowed_cast_iff k hk _).mpr ok
  rw [cast₂,cast₁] at ok'
  apply answers u v uv _ ok'
  rw [←cast₁]
  change (k:ℤ)+1 ≤ (move k c i j u:ℤ)
  exact_mod_cast lu

private theorem triple_allowed (k : ℕ) (c : Position) (h : PebbleClosure.triple k c) :
    NAllowed k c := by
  obtain ⟨p,t,le,one,others⟩ := h
  right; left
  let e := Equiv.swap p (3 : Fin 4)
  have ep : e p = 3 := Equiv.swap_apply_left p 3
  have eh (w : Fin 4) : e w=3 ↔ w=p := by
    rw [←ep,Equiv.apply_eq_iff_eq]
  have vec (w:Fin 4) : (![t,t,t,t+4*k+2] : Position) w =
      if w=3 then t+4*k+2 else t := by fin_cases w <;> rfl
  refine ⟨t,le,e,?_⟩
  funext w
  change c w=(![t,t,t,t+4*k+2] : Position) (e w)
  rw [vec, if_congr (eh w) rfl rfl]
  split <;> rename_i hw
  · simpa [hw] using one
  · exact others w hw

private theorem inverse_trajectory (k t : ℤ) (q : Fin 15) (z : Board ℤ)
    (i j u v : Fin 4) (ij : i≠j) (uv : u≠v)
    (h : Reordered (zmove k (zmove k z i j) u v) (shape q k t 1)) :
    ∃ m n : Ix, Reordered z (start q m n k t 1) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨m,sm,dm⟩ := has_index (e i) (e j) (fun a => ij (e.injective a))
  obtain ⟨n,sn,dn⟩ := has_index (e u) (e v) (fun a => uv (e.injective a))
  refine ⟨m,n,e,?_⟩
  funext w
  have hew := congrFun he w
  simp only [zmove,Function.comp_apply] at hew
  simp only [Function.comp_apply,start,rev,offset,sm,dm,sn,dn,Equiv.apply_eq_iff_eq]
  omega

theorem h4_of_cases_at (k : ℕ) (hk : 9≤k)
    (cert : ∀ (q : Fin 15) (m n : Ix) (t : ℕ), Case q m n (k:ℤ) (t:ℤ))
    (c : Position) (total : 7*k+3 ≤ ∑ i,c i) (none : ¬NAllowed k c) : NSafe k c := by
  classical
  obtain ⟨i,j,ij,li,no_pair⟩ :=
    PebbleClosure.structural_seven k (by omega) c total (fun h => none (Or.inl h))
      (fun h => none (triple_allowed k c h))
  by_cases done : ∀ u v : Fin 4, u≠v → k+1≤ move k c i j u →
        ¬NAllowed k (move k (move k c i j) u v)
  · exact ⟨i,j,ij,li,done⟩
  push_neg at done
  obtain ⟨u,v,uv,lu,ok⟩ := done
  let d := move k (move k c i j) u v
  have no : ¬PairZ (fun w => (d w:ℤ)) := by
    simpa [PairZ,PebbleClosure.Pair,d] using no_pair u v uv lu
  obtain ⟨q,t,ht,gr,perm⟩ := sparse_of_allowed_not_paired (k:ℤ)
    (fun w=>(d w:ℤ)) (by exact_mod_cast hk) (by intro w; exact_mod_cast Nat.zero_le (d w))
    ((allowed_cast_iff k hk d).mpr ok) no
  let z : Board ℤ := fun w => (c w:ℤ)
  change Reordered (fun w => (move k (move k c i j) u v w : ℤ)) _ at perm
  rw [cast_move k _ u v lu,cast_move k c i j li] at perm
  obtain ⟨m,n,per⟩ := inverse_trajectory (k:ℤ) t q z i j u v ij uv perm
  let B : Board ℤ := start q m n (k:ℤ) t 1
  change Reordered z B at per
  obtain ⟨e,he⟩ := per
  have nonneg (w) : 0≤B w := by
    have h : 0≤z (e.symm w) := by dsimp [z]; omega
    simpa only [he,Function.comp_apply,Equiv.apply_symm_apply] using h
  have sameMass : mass B = mass z := by
    have eq : ∑ w,z w=∑ w,B w := by rw [he]; exact Equiv.sum_comp e B
    simpa only [mass,Fin.sum_univ_four] using eq.symm
  have large : 7*(k:ℤ)+3 ≤ mass B := by
    rw [sameMass]
    rw [Fin.sum_univ_four] at total
    dsimp [mass,z]
    exact_mod_cast total
  have cert' := cert q m n t.toNat
  rw [Int.toNat_of_nonneg ht] at cert'
  rcases cert' gr nonneg large with allowed|safe
  · exact False.elim (none ((allowed_cast_iff k hk c).mp (allowed_reordered ⟨e,he⟩ allowed)))
  · exact nat_safe_of_zsafe k hk c (zsafe_reordered ⟨e,he⟩ safe)

theorem h4_of_cases (cert : ∀ k : ℕ, Odd k → 9≤k →
    ∀ (q : Fin 15) (m n : Ix) (t : ℕ), Case q m n (k:ℤ) (t:ℤ)) :
    OMA.R_oeis_a347637_R1.H4 := by
  change ∀ k : ℕ, Odd k → 9≤k → ∀ c : Position, Even (∑ i,c i) →
    7*k+3≤∑ i,c i → ¬NAllowed k c → NSafe k c
  intro k odd hk c _ total no
  exact h4_of_cases_at k hk (cert k odd hk) c total no

end PebbleH4
