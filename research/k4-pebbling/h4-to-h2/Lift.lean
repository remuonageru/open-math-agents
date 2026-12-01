import OMAStatements.S_oeis_a347637
import Mathlib.Tactic

namespace PebblingLift
open OMA.S_oeis_a347637

theorem move_total (k : ℕ) (c : Position) (i j : Fin 4)
    (ij : i ≠ j) (enough : k+1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  fin_cases i <;> fin_cases j <;> simp_all [move, Fin.sum_univ_four] <;> omega

theorem winning_move (k : ℕ) (c : Position) :
    nextWins k c = true ↔ ∃ i j : Fin 4, i ≠ j ∧ k+1 ≤ c i ∧
      nextWins k (move k c i j) = false := by
  unfold nextWins
  generalize total : (∑ i,c i) = n
  cases n with
  | zero =>
    simp only [winsWithFuel,Bool.false_eq_true,false_iff,not_exists]
    intro i j ⟨_,h,_⟩
    have small : c i ≤ ∑ i,c i := Finset.single_le_sum (fun v _ => Nat.zero_le (c v)) (Finset.mem_univ i)
    omega
  | succ n =>
    simp only [winsWithFuel,List.any_eq_true,List.mem_finRange,
      true_and,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨i,j,⟨ij,h⟩,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,ij,h,eq.symm ▸ win⟩
    · rintro ⟨i,j,ij,h,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,⟨ij,h⟩,eq ▸ win⟩

theorem even_step (k m : ℕ) (P : Position → Prop)
    (paired_loses : ∀ c, P c → nextWins k c = false)
    (before : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c)
    (structural : ∀ c : Position, (∑ i,c i)=m+2 → ¬P c →
       ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
         k+1 ≤ move k c i j u → ¬P (move k (move k c i j) u v)) :
    ∀ c : Position, (∑ i,c i)=m+2 → (nextWins k c=false ↔ P c) := by
  intro c cm
  refine ⟨?_,paired_loses c⟩
  intro loses
  by_contra unpaired
  obtain ⟨i,j,ij,h,reply⟩ := structural c cm unpaired
  have oddLoss : nextWins k (move k c i j)=false := by
    apply Bool.eq_false_iff.mpr
    intro win
    obtain ⟨u,v,uv,hu,grandLoss⟩ := (winning_move k _).mp win
    have p := move_total k c i j ij h
    have q := move_total k (move k c i j) u v uv hu
    exact reply u v uv hu (before _ (by omega) grandLoss)
  have := (winning_move k c).mpr ⟨i,j,ij,h,oddLoss⟩
  simp_all

theorem even_layers (k m : ℕ) (P : Position → Prop)
    (paired_loses : ∀ c, P c → nextWins k c = false)
    (base : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c)
    (structural : ∀ n : ℕ, ∀ c : Position, (∑ i,c i) = m+2*(n+1) → ¬P c →
       ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
         k+1 ≤ move k c i j u → ¬P (move k (move k c i j) u v)) :
    ∀ n : ℕ, ∀ c : Position, (∑ i,c i)=m+2*n → (nextWins k c=false ↔ P c) := by
  intro n
  induction n with
  | zero =>
    intro c h
    exact ⟨base c (by simpa using h),paired_loses c⟩
  | succ n ih =>
    intro c h
    apply even_step k (m+2*n) P paired_loses (fun d hd => (ih d hd).mp) _ c (by omega)
    intro d hd
    exact structural n d (by omega)

theorem one_pile (k m : ℕ) (large : 2*k<m)
    (complete : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false →
      ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2))) :
    let c : Position := fun i => if i=0 then m+1 else 0
    (∑ i, c i)=m+1 ∧ nextWins k c=false := by
  intro c
  have cnt : (∑ i,c i)=m+1 := by simp [c]
  refine ⟨cnt,Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨i,j,ne,enough,hlose⟩ := (winning_move k c).mp h
  have ht := move_total k c i j ne enough
  have pp := complete _ (by omega) hlose
  fin_cases i <;> fin_cases j <;> simp_all [move,c] <;> omega

theorem stable_tail (k m : ℕ) (large : 2*k<m) :
    let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨
      (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
    (∀ c, P c → nextWins k c=false) →
    (∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c) →
    (∀ n : ℕ, ∀ c : Position, (∑ i,c i)=m+2*(n+1) → ¬P c →
      ∃ i j : Fin 4, i≠j ∧ k+1≤c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤move k c i j u → ¬P (move k (move k c i j) u v)) →
    ∀ n : ℕ,
      (∀ c : Position, (∑ i,c i)=m+2*n → (nextWins k c=false ↔ P c)) ∧
      (let c : Position := fun i => if i=0 then m+2*n+1 else 0
       (∑ i,c i)=m+2*n+1 ∧ nextWins k c=false) := by
  intro P mirror basis closure n
  have last := even_layers k m P mirror basis closure n
  exact ⟨last,one_pile k (m+2*n) (by omega) (fun c hc => (last c hc).mp)⟩

end PebblingLift
