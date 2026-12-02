import Mirror

namespace PebblingLift
open OMA.S_oeis_a347637

theorem terminal_below (k m : ℕ) (hm : m ≤ 4*k) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  let c : Position := ![min k m,min k (m-k),min k (m-2*k),m-3*k]
  have total : (∑ i,c i)=m := by
    simp [c,Fin.sum_univ_four]
    omega
  refine ⟨c,total,Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨i,j,_,enough,_⟩ := (winning_move k c).mp h
  fin_cases i <;> simp [c] at enough
  omega

theorem back_two (k m : ℕ)
    (at_next : ∃ c : Position, (∑ i,c i)=m+2 ∧ nextWins k c=false) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  by_cases small : m≤4*k
  · exact terminal_below k m small
  obtain ⟨c,total,loses⟩ := at_next
  have donor : ∃ i, k+1≤c i := by
    by_contra! few
    have d0 := few 0
    have d1 := few 1
    have d2 := few 2
    have d3 := few 3
    rw [Fin.sum_univ_four] at total
    omega
  obtain ⟨i,rich⟩ := donor
  have distinct : i ≠ i+1 := by fin_cases i <;> decide
  have childWins : nextWins k (move k c i (i+1))=true := by
    cases ch : nextWins k (move k c i (i+1)) with
    | true => rfl
    | false =>
      have won := (winning_move k c).mpr ⟨i,i+1,distinct,rich,ch⟩
      simp_all
  obtain ⟨u,v,uv,enough,lost⟩ := (winning_move k _).mp childWins
  have one := move_total k c i (i+1) distinct rich
  have two := move_total k (move k c i (i+1)) u v uv enough
  exact ⟨_,by omega,lost⟩

theorem back_even_distance (k m n : ℕ)
    (at_larger : ∃ c : Position, (∑ i,c i)=m+2*n ∧ nextWins k c=false) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  induction n with
  | zero => simpa using at_larger
  | succ n ih =>
    apply ih
    apply back_two k (m+2*n)
    simpa [Nat.mul_succ,Nat.add_assoc] using at_larger

theorem all_totals_of_unbounded_odd (k : ℕ)
    (cofinal : ∀ n : ℕ, ∃ t : ℕ, n≤t ∧ Odd t ∧
      ∃ c : Position, (∑ i,c i)=t ∧ nextWins k c=false) :
    ∀ m : ℕ, ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  intro m
  rcases Nat.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
  · let c : Position := ![a,a,0,0]
    refine ⟨c,?_,paired_mirror k c (Or.inl ⟨rfl,rfl⟩)⟩
    simpa [c,Fin.sum_univ_four] using ha.symm
  · obtain ⟨t,large,⟨b,hb⟩,h⟩ := cofinal m
    have diff : m+2*((t-m)/2)=t := by omega
    exact back_even_distance k m ((t-m)/2) (diff.symm ▸ h)

end PebblingLift
