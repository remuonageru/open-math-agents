import H4Core
import OMAStatements.S_oeis_a347637

namespace PebbleH4
open OMA.S_oeis_a347637

def NAllowed (k : ℕ) (c : Position) : Prop :=
    let T := ∑ i, c i
    let permuted := fun p : Position => ∃ e : Equiv.Perm (Fin 4), c = p ∘ e
    ((c 0 = c 1 ∧ c 2 = c 3) ∨ (c 0 = c 2 ∧ c 1 = c 3) ∨ (c 0 = c 3 ∧ c 1 = c 2)) ∨
    (∃ t ≤ k, permuted ![t, t, t, t + 4 * k + 2]) ∨
    (T = 7 * k + 1 ∧ (
      permuted ![0, 0, k - 2, 6 * k + 3] ∨ permuted ![0, 0, k, 6 * k + 1] ∨
      permuted ![1, k, 3 * k, 3 * k] ∨
      (∃ a b : ℕ, a + b = k - 1 ∧ permuted ![a, b, 3 * k + 1, 3 * k + 1]) ∨
      (∃ t ≤ 2, permuted ![k - 1, k, k + t, 4 * k + 2 - t]) ∨
      (∃ a : ℕ, k ≤ a ∧ 2 * a ≤ 3 * k - 1 ∧ permuted ![k, k, a, 5 * k + 1 - a]))) ∨
    (T = 7 * k + 3 ∧ (permuted ![0, 0, k - 1, 6 * k + 4] ∨
      ∃ t ≤ 2, permuted ![k, k, k + t, 4 * k + 3 - t])) ∨
    (T = 7 * k + 5 ∧ permuted ![0, 0, k, 6 * k + 5]) ∨
    permuted ![0, 2 * k + 1, 2 * k + 1, 4 * k + 2]

def PairZ {R : Type*} (z : Board R) : Prop :=
  (z 0=z 1 ∧ z 2=z 3) ∨ (z 0=z 2 ∧ z 1=z 3) ∨ (z 0=z 3 ∧ z 1=z 2)

private theorem reordered_trans {R : Type*} {x y z : Board R}
    (xy : Reordered x y) (yz : Reordered y z) : Reordered x z := by
  obtain ⟨e,rfl⟩ := xy
  obtain ⟨f,rfl⟩ := yz
  exact ⟨e.trans f,rfl⟩

private theorem pair_of_canonical {R : Type*} (z : Board R) (a c : R)
    (perm : Reordered z ![a,a,c,c]) : PairZ z := by
  obtain ⟨e,rfl⟩ := perm
  let tag : Fin 4 → Bool := ![false,false,true,true]
  have help : ∀ e : Equiv.Perm (Fin 4), PairZ (tag ∘ e) := by unfold PairZ; decide
  have lookup (i : Fin 4) : (![a,a,c,c] : Board R) i = if tag i then c else a := by
    fin_cases i <;> rfl
  unfold PairZ at *
  simp only [Function.comp_apply] at *
  simp only [lookup]
  rcases help e with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩
  · left; rw [h,l]; exact ⟨rfl,rfl⟩
  · right;left; rw [h,l]; exact ⟨rfl,rfl⟩
  · right;right; rw [h,l]; exact ⟨rfl,rfl⟩

theorem sparse_of_allowed_not_paired (k : ℤ) (z : Board ℤ) (_hk : 9≤k) (pos : ∀ i,0≤z i)
    (ok : Allowed k z) (no : ¬PairZ z) :
    ∃ q : Fin 15, ∃ t : ℤ, 0≤t ∧ 0≤guard q k t 1 ∧ Reordered z (shape q k t 1) := by
  obtain ⟨a,b,c,d,ab,bc,cd,r,sc⟩ := ok
  have za : 0≤a := by
    obtain ⟨e,he⟩ := r
    have h := pos (e.symm 0)
    simpa [he] using h
  rcases sc with pair | triple | ⟨total,fixed⟩ | ⟨total,mixed⟩ | last | rigid
  · rcases pair with ⟨rfl,rfl⟩; exact (no (pair_of_canonical _ _ _ r)).elim
  · obtain ⟨h1,h2,h3,h4⟩ := triple
    refine ⟨0,a,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · rcases fixed with h|h|h|h|h|h
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨1,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨2,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨3,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2⟩ := h
      refine ⟨4,a,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      have possibilities : c=k ∨ c=k+1 ∨ c=k+2 := by omega
      rcases possibilities with h|h|h
      · refine ⟨5,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨6,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨7,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨8,c-k,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · rcases mixed with h|h
    · obtain ⟨h0,h1,h2,h3⟩ := h
      refine ⟨9,0,by omega,by simp [guard] <;> omega,?_⟩
      convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
    · obtain ⟨h0,h1,h2,h3⟩ := h
      have possibilities : c=k ∨ c=k+1 ∨ c=k+2 := by omega
      rcases possibilities with h|h|h
      · refine ⟨10,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨11,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
      · refine ⟨12,0,by omega,by simp [guard] <;> omega,?_⟩
        convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · obtain ⟨total,h0,h1,h2,h3⟩ := last
    refine ⟨13,0,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)
  · obtain ⟨h0,h1,h2,h3⟩ := rigid
    refine ⟨14,0,by omega,by simp [guard] <;> omega,?_⟩
    convert r using 1 <;> first | rfl | (congr 1; funext i; fin_cases i <;> simp [shape] <;> omega)

private theorem cast_reorder (k : ℕ) {p : Position} (a b c d : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d) (sc : sortedCases k a b c d)
    (r : Reordered p ![a,b,c,d]) : Allowed k (fun i => (p i : ℤ)) := by
  refine ⟨a,b,c,d,by exact_mod_cast ab,by exact_mod_cast bc,by exact_mod_cast cd,?_,sc⟩
  obtain ⟨e,rfl⟩ := r
  refine ⟨e,?_⟩; funext i
  change ((![a,b,c,d] (e i) : ℕ) : ℤ)=![↑a,↑b,↑c,↑d] (e i)
  generalize e i=j; fin_cases j <;> rfl

private theorem perm_pair_sorted (p : Position) (hp : PairZ p) :
    ∃ a b : ℕ, a≤b ∧ Reordered p ![a,a,b,b] := by
  rcases hp with ⟨h,l⟩ | ⟨h,l⟩ | ⟨h,l⟩
  · by_cases H : p 0 ≤ p 2
    · let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 2,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,3,0,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 2,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
  · by_cases H : p 0 ≤ p 1
    · let f : Fin 4 → Fin 4 := ![0,2,1,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 1,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,0,3,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 1,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
  · by_cases H : p 0 ≤ p 1
    · let f : Fin 4 → Fin 4 := ![0,2,3,1]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 0,p 1,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]
    · let f : Fin 4 → Fin 4 := ![2,0,1,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨p 1,p 0,by omega,e,?_⟩
      funext i; fin_cases i <;> simp_all [e,f]

private theorem allowed_of_nat (k : ℕ) (hk : 9≤k) (p : Position) (h : NAllowed k p) :
    Allowed k (fun i => (p i : ℤ)) := by
  rcases h with pair | triple | ⟨total,fixed⟩ | ⟨total,mixed⟩ | ⟨total,last⟩ | rigid
  · obtain ⟨a,b,le,r⟩ := perm_pair_sorted p pair
    exact cast_reorder k a a b b (by omega) le (by omega) (Or.inl ⟨rfl,rfl⟩) r
  · obtain ⟨t,le,h⟩ := triple
    apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
    exact Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))
  · rcases fixed with h|h|h|h|h|h
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inl (by push_cast <;> (try simp) <;> omega)⟩))
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))⟩))
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))⟩))
    · obtain ⟨a,b,eq,r⟩ := h
      by_cases ab : a≤b
      · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
        exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))))⟩))
      · have swapped : Reordered p ![b,a,3*k+1,3*k+1] := by
          apply reordered_trans r
          refine ⟨Equiv.swap 0 1,?_⟩
          funext i; fin_cases i <;> rfl
        apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ swapped
        exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega))))⟩))
    · obtain ⟨t,ht,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))))⟩))
    · obtain ⟨a,lo,hi,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by push_cast <;> (try simp) <;> omega))))))⟩))
  · rcases mixed with h|h
    · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inl (by push_cast <;> (try simp) <;> omega)⟩)))
    · obtain ⟨t,ht,r⟩ := h
      apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ r
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by push_cast <;> (try simp) <;> omega,Or.inr (by push_cast <;> (try simp) <;> omega)⟩)))
  · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ last
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast <;> (try simp) <;> omega)))))
  · apply cast_reorder k _ _ _ _ (by omega) (by omega) (by omega) _ rigid
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by push_cast <;> (try simp) <;> omega))))))

private def natShape (q : Fin 15) (k t : ℕ) : Position :=
  match q.val with
  | 0 => ![t,t,t,t+4*k+2]
  | 1 => ![0,0,k-2,6*k+3]
  | 2 => ![0,0,k,6*k+1]
  | 3 => ![1,k,3*k,3*k]
  | 4 => ![t,k-1-t,3*k+1,3*k+1]
  | 5 => ![k-1,k,k+0,4*k+2-0]
  | 6 => ![k-1,k,k+1,4*k+2-1]
  | 7 => ![k-1,k,k+2,4*k+2-2]
  | 8 => ![k,k,k+t,5*k+1-(k+t)]
  | 9 => ![0,0,k-1,6*k+4]
  | 10 => ![k,k,k+0,4*k+3-0]
  | 11 => ![k,k,k+1,4*k+3-1]
  | 12 => ![k,k,k+2,4*k+3-2]
  | 13 => ![0,0,k,6*k+5]
  | _ => ![0,2*k+1,2*k+1,4*k+2]

private theorem nat_from_template (k : ℕ) (hk : 9≤k) (p : Position) (q : Fin 15) (t : ℤ)
    (ht : 0≤t) (g : 0≤guard q (k:ℤ) t 1)
    (r : Reordered (fun i => (p i : ℤ)) (shape q (k:ℤ) t 1)) : NAllowed k p := by
  let n := t.toNat
  have nt : (n:ℤ)=t := Int.toNat_of_nonneg ht
  have rz : ∀ i,shape q (k:ℤ) t 1 i=(natShape q k n i : ℤ) := by
    intro i
    fin_cases q <;> fin_cases i <;> simp [natShape,shape,guard] at * <;> omega
  have rn : Reordered p (natShape q k n) := by
    obtain ⟨e,he⟩ := r
    refine ⟨e,?_⟩; funext i
    have hi := congrFun he i
    change (p i : ℤ)=shape q (k:ℤ) t 1 (e i) at hi
    rw [rz] at hi
    exact_mod_cast hi
  have tot : (∑ i,p i)=∑ i,natShape q k n i := by
    obtain ⟨e,he⟩ := rn
    rw [he]
    exact Equiv.sum_comp e _
  fin_cases q
  · simp [guard] at g
    exact Or.inr (Or.inl ⟨n,by omega,rn⟩)
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inl rn⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inl rn)⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inl rn))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨n,k-1-n,by omega,rn⟩)))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2,by decide,rn⟩))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+1 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨k+n,by omega,by omega,rn⟩)))))⟩))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inl rn⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨0,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨1,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+3 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨2,by decide,rn⟩⟩)))
  · simp [guard] at g
    have finish : (∑ i,p i)=7*k+5 := tot.trans (by simp [natShape,Fin.sum_univ_four] <;> omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,rn⟩))))
  · simp [guard] at g
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rn)))))

theorem allowed_cast_iff (k : ℕ) (hk : 9≤k) (p : Position) :
    Allowed (k:ℤ) (fun i => (p i : ℤ)) ↔ NAllowed k p := by
  refine ⟨?_,allowed_of_nat k hk p⟩
  intro ok
  by_cases paired : PairZ (fun i => (p i : ℤ))
  · left; simpa [PairZ] using paired
  obtain ⟨q,t,ht,g,r⟩ := sparse_of_allowed_not_paired (k:ℤ) _ (by exact_mod_cast hk)
    (fun _ => Int.natCast_nonneg _) ok paired
  exact nat_from_template k hk p q t ht g r

end PebbleH4
