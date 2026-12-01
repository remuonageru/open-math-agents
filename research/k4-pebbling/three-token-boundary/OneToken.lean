import Backward

/-! The one-token criterion is also described in Left to Solve note 835012.
A legal move to a nonempty residual heap shifts the single token and
decreases that residual by one. The minimum-residual criterion follows
by returning it to the original donor. -/

namespace PebblingLift
open OMA.S_oeis_a347637 Finset

private theorem all_small (k : ℕ) (c : Position) (small : ∀ v,c v≤k) :
    nextWins k c=false := by
  apply Bool.eq_false_iff.mpr
  intro win
  obtain ⟨i,_,_,enough,_⟩ := (winning_move k c).mp win
  have := small i
  omega

theorem one_token_of_smallest (k : ℕ) (c : Position) (i : Fin 4)
    (rich : k+1≤c i) (small : ∀ v,v≠i → c v≤k)
    (least : ∀ v,v≠i → c i-(k+1)<c v) : nextWins k c=false := by
  suffices by_total : ∀ n : ℕ, ∀ b : Position, (∑ v,b v)=n → k+1≤b i →
      (∀ v,v≠i → b v≤k) → (∀ v,v≠i → b i-(k+1)<b v) → nextWins k b=false by
    exact by_total _ c rfl rich small least
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b total hi others smaller
    apply Bool.eq_false_iff.mpr
    intro wins
    obtain ⟨u,j,uj,hu,childLoses⟩ := (winning_move k b).mp wins
    have ui : u=i := by
      by_contra h
      have := others u h
      omega
    subst u
    let d := move k b i j
    let e := move k d j i
    have dj : d j=b j+k := by simp [d,move,Ne.symm uj]
    have li := smaller j (Ne.symm uj)
    have hj : k+1≤d j := by omega
    have ei : e i=b i-1 := by simp [e,d,move,uj]; omega
    have ej : e j=b j-1 := by simp [e,dj,move]; omega
    have es (v : Fin 4) (vi : v≠i) : e v≤k := by
      by_cases vj : v=j
      · subst v; rw [ej]; have := others j vi; omega
      simpa [e,d,move,vi,vj] using others v vi
    have lost : nextWins k e=false := by
      by_cases cap : e i≤k
      · apply all_small k e; intro v; by_cases v_i : v=i
        · simpa [v_i] using cap
        · exact es v v_i
      have s₁ := move_total k b i j uj hi
      have s₂ := move_total k d j i (Ne.symm uj) hj
      change (∑ v,d v)+1=∑ v,b v at s₁
      change (∑ v,e v)+1=∑ v,d v at s₂
      apply ih _ (show (∑ v,e v)<n by omega) e rfl (by omega) es
      intro v vi
      have h := smaller v vi
      rw [ei]
      by_cases vj : v=j
      · subst v; rw [ej]; omega
      have ev : e v=b v := by simp [e,d,move,vi,vj]
      rw [ev]; omega
    have childWins := (winning_move k d).mpr ⟨j,i,Ne.symm uj,hj,lost⟩
    change nextWins k d=false at childLoses
    simp_all

theorem one_token_iff (k : ℕ) (c : Position) (i : Fin 4)
    (rich : k+1≤c i) (one : c i<2*(k+1)) (small : ∀ v,v≠i → c v≤k) :
    nextWins k c=false ↔ ∀ v,v≠i → c i-(k+1)<c v := by
  refine ⟨?_,one_token_of_smallest k c i rich small⟩
  intro lose
  by_contra! fail
  obtain ⟨x,xi,hx⟩ := fail
  let W := univ.erase i
  have xm : x∈W := by simp [W,xi]
  obtain ⟨j,jm,minj⟩ := exists_min_image W c ⟨x,xm⟩
  have ji : j≠i := (mem_erase.mp jm).1
  have lj : c j≤c i-(k+1) := (minj x xm).trans hx
  let d := move k c i j
  have di : d i=c i-(k+1) := by simp [d,move]
  have dj : d j=c j+k := by simp [d,move,ji]
  have ds (v : Fin 4) (vj : v≠j) : d v≤k := by
    by_cases vi : v=i
    · subst v; rw [di]; omega
    simpa [d,move,vi,vj] using small v vi
  have dl : nextWins k d=false := by
    by_cases z : c j=0
    · apply all_small k d; intro v; by_cases vj : v=j
      · subst v; omega
      · exact ds v vj
    apply one_token_of_smallest k d j (by omega) ds
    intro v vj
    by_cases vi : v=i
    · subst v; omega
    have mv : v ∈ W := by simp [W,vi]
    have vv : d v=c v := by simp [d,move,vi,vj]
    have := minj v mv
    omega
  have wins := (winning_move k c).mpr ⟨i,j,Ne.symm ji,rich,dl⟩
  simp_all

theorem losing_at_five_k (k : ℕ) (pos : 0<k) :
    ∃ c : Position, (∑ i,c i)=5*k ∧ nextWins k c=false := by
  let c : Position := ![2*k,k,k,k]
  refine ⟨c,?_,one_token_of_smallest k c 0 (by simp [c];omega) ?_ ?_⟩
  · simp [c,Fin.sum_univ_four]; omega
  · intro v ne; fin_cases v <;> simp_all [c]
  · intro v ne; fin_cases v <;> simp_all [c] <;> omega

theorem losing_through_five_k (k m : ℕ) (hk : Odd k) (hm : m≤5*k) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  rcases Nat.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
  · let c : Position := ![a,a,0,0]
    refine ⟨c,?_,paired_mirror k c (Or.inl ⟨rfl,rfl⟩)⟩
    simpa [c,Fin.sum_univ_four] using ha.symm
  · obtain ⟨b,hb⟩ := hk
    have oddTotal := losing_at_five_k k (by omega)
    have t : m+2*((5*k-m)/2)=5*k := by omega
    exact back_even_distance k m ((5*k-m)/2) (t.symm ▸ oddTotal)

end PebblingLift
