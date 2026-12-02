import Closure

namespace PebbleClosure
open OMA.S_oeis_a347637

/-- A triple with its fourth pile higher by exactly `4*k+2`. -/
def triple (k : ℕ) (c : Position) : Prop :=
  ∃ p : Fin 4, ∃ t ≤ k, c p = t+4*k+2 ∧ ∀ w, w ≠ p → c w = t

/-- From a single donor higher than `4*k+2`, a paired board after two moves
requires both transfers to the same recipient from this donor. -/
lemma same_recipient_of_pair (k : ℕ) (c : Position) (p j : Fin 4)
    (one : ∀ i, i ≠ p → c i ≤ k) (big : 4*k+2 < c p) (pj : p ≠ j)
    (u v : Fin 4) (uv : u ≠ v)
    (pair : Pair (move k (move k c p j) u v)) : c p = c j+4*k+2 := by
  obtain ⟨w,wp,eq⟩ := has_mate _ pair p
  have hw := one w wp
  have pp : move k c p j p = c p-(k+1) := by simp [move]
  by_cases up : u = p
  · subst u
    have pp' : move k (move k c p j) p v p = c p - (k+1) - (k+1) := by simp [move]
    rw [pp'] at eq
    by_cases wj : w=j
    · by_cases wv : w=v
      · simp only [move,if_neg wp,if_pos wj,if_pos wv] at eq
        rw [←wj]; omega
      · simp only [move,if_neg wp,if_pos wj,if_neg wv] at eq
        omega
    · by_cases wv : w=v
      · simp only [move,if_neg wp,if_neg wj,if_pos wv] at eq
        omega
      · simp only [move,if_neg wp,if_neg wj,if_neg wv] at eq
        omega
  · have bound := (move_bounds k (move k c p j) u v w).2
    have bound' := (move_bounds k c p j w).2
    have donor : c p-(k+1) ≤ move k (move k c p j) u v p := by
      unfold move
      rw [if_neg (Ne.symm up),if_pos rfl]
      split <;> omega
    omega

/-- Above `7*k+2`, the equal-low triple family is the only additional
obstruction to the two-move pair-avoidance strategy. -/
theorem structural_seven (k : ℕ) (hk : 3 ≤ k) (c : Position)
    (total : 7*k+3 ≤ ∑ i,c i) (hpairs : ¬Pair c) (htriple : ¬triple k c) :
    ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1 ≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  classical
  obtain ⟨p,_,largest⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have maxp (i : Fin 4) : c i≤ c p := largest i (Finset.mem_univ _)
  have hp : k+1≤ c p := by
    rw [Fin.sum_univ_four] at total
    have := maxp 0; have := maxp 1; have := maxp 2; have := maxp 3
    omega
  by_cases two : ∃ q, p≠q ∧ k+1≤ c q
  · obtain ⟨q,pq,hq⟩ := two
    exact two_donors k hk c hpairs p q pq hp hq
  · have others (i : Fin 4) (h : i≠p) : c i≤k := by
      by_contra! bad
      exact two ⟨i,h.symm,bad⟩
    have sum : (∑ i∈Finset.univ.erase p,c i) ≤ 3*k := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase p,k := Finset.sum_le_sum fun i hi => others i (Finset.mem_erase.mp hi).1
        _ = 3*k := by simp
    have eq := Finset.sum_erase_add Finset.univ c (Finset.mem_univ p)
    have big : 4*k+2 < c p := by omega
    obtain ⟨j,pj,unequal⟩ : ∃ j : Fin 4, j ≠ p ∧ c p ≠ c j+4*k+2 := by
      by_contra! bad
      obtain ⟨j,jp⟩ := exists_ne p
      apply htriple ⟨p,c j,others _ jp,bad j jp,?_⟩
      intro w wp
      have := bad w wp
      have := bad j jp
      omega
    refine ⟨p,j,pj.symm,hp,?_⟩
    intro u v uv _ pair
    exact unequal (same_recipient_of_pair k c p j others big pj.symm u v uv pair)

end PebbleClosure
