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

end PebblingLift

namespace PebblingLift
open OMA.S_oeis_a347637

theorem closed_reply_loses (k : ℕ) (P : Position → Prop)
    (closed : ∀ c : Position, P c → ∀ i j : Fin 4, i ≠ j → k+1 ≤ c i →
      ∃ u v : Fin 4, u≠v ∧ k+1 ≤ move k c i j u ∧ P (move k (move k c i j) u v)) :
    ∀ c, P c → nextWins k c=false := by
  suffices h : ∀ n : ℕ, ∀ c : Position, (∑ i,c i)=n → P c → nextWins k c=false by
    exact fun c => h _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c cn hc
    apply Bool.eq_false_iff.mpr
    intro win
    obtain ⟨i,j,ij,hi,opponent_loses⟩ := (winning_move k c).mp win
    obtain ⟨u,v,uv,hu,paired_again⟩ := closed c hc i j ij hi
    have s₁ := move_total k c i j ij hi
    have s₂ := move_total k (move k c i j) u v uv hu
    have short : (∑ w,move k (move k c i j) u v w)<n := by omega
    have loses := ih _ short _ rfl paired_again
    have wins := (winning_move k _).mpr ⟨u,v,uv,hu,loses⟩
    simp_all

theorem paired_mirror (k : ℕ) (c : Position) :
    ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)) →
    nextWins k c=false := by
  let P (d : Position) := (d 0=d 1 ∧ d 2=d 3) ∨
    (d 0=d 2 ∧ d 1=d 3) ∨ (d 0=d 3 ∧ d 1=d 2)
  apply closed_reply_loses k P _ c
  intro d paired i j distinct legal
  rcases paired with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · let s : Fin 4 → Fin 4 := ![1,0,3,2]
    refine ⟨s i,s j,?_,?_,Or.inl ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inl ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![3,2,1,0]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inr ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega

end PebblingLift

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

end PebblingLift

/-! A pile holds a token of size k+1 and a residual between zero and k.
A and B have two tokens on different piles; C has two tokens on one
pile; D has three tokens on one pile. S is the strict minimum one-token
family (also in Left to Solve note 835012) and T is terminal.
Each reply either stays in this list or removes a token. -/

namespace PebblingThree
open OMA.S_oeis_a347637
open PebblingLift

def FA (k : ℕ) (d : Position) : Prop :=
  d 0 = d 1 ∧ k+1+d 2 ≤ d 0 ∧ k+1+d 3 ≤ d 0 ∧ d 0 ≤ 2*k+1

def FB (k : ℕ) (d : Position) : Prop :=
  d 0 = d 1 ∧ d 0 ≤ k ∧ k+1 ≤ d 2 ∧ d 2 < k+1+d 0 ∧ k+1 ≤ d 3 ∧ d 3 < k+1+d 0

def FC (k : ℕ) (d : Position) : Prop :=
  2*(k+1)+d 1 ≤ d 0 ∧ 2*(k+1)+d 2 ≤ d 0 ∧ 2*(k+1)+d 3 ≤ d 0 ∧ d 0 ≤ 3*k+2

def FD (k : ℕ) (d : Position) : Prop :=
  3*(k+1) ≤ d 0 ∧ d 0 < 3*(k+1)+d 1 ∧ d 1 ≤ k ∧ d 0 < 3*(k+1)+d 2 ∧ d 2 ≤ k ∧ d 0 < 3*(k+1)+d 3 ∧ d 3 ≤ k

def FS (k : ℕ) (d : Position) : Prop :=
  k+1 ≤ d 0 ∧ d 0 < k+1+d 1 ∧ d 1 ≤ k ∧ d 0 < k+1+d 2 ∧ d 2 ≤ k ∧ d 0 < k+1+d 3 ∧ d 3 ≤ k

def FT (k : ℕ) (d : Position) : Prop :=
  d 0 ≤ k ∧ d 1 ≤ k ∧ d 2 ≤ k ∧ d 3 ≤ k

def normal (q : Fin 6) (k : ℕ) (d : Position) : Prop :=
  ![FA k d, FB k d, FC k d, FD k d, FS k d, FT k d] q

def Shapes (k : ℕ) (d : Position) : Prop :=
  ∃ q : Fin 6, ∃ e : Equiv.Perm (Fin 4), normal q k (d ∘ e)

def HasReply (k : ℕ) (d : Position) (i j : Fin 4) : Prop :=
  ∃ u v : Fin 4, u≠v ∧ k+1 ≤ move k d i j u ∧ Shapes k (move k (move k d i j) u v)

private theorem caseA (k : ℕ) (hk : 0 < k) (d : Position) (hh : FA k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 0 - 1*(k+1)) ≤ d 2
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
      · by_cases hb2 : (d 0 - 1*(k+1)) ≤ d 3
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨1,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
          · refine ⟨1,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
            change FB k _
            simp [FB,move] <;> omega
        · refine ⟨1,0,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FA k _
          simp [FA,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨1,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨1,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨1,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨1,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 0 - 1*(k+1)) ≤ d 2
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![1,2,0,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
      · by_cases hb2 : (d 0 - 1*(k+1)) ≤ d 3
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![1,3,0,2] : Fin 4 → Fin 4) (by decide),?_⟩
            change FB k _
            simp [FB,move] <;> omega
        · refine ⟨0,1,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FA k _
          simp [FA,move] <;> omega
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨0,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨0,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · exact (ne rfl).elim

private theorem caseB (k : ℕ) (hk : 0 < k) (d : Position) (hh : FB k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · refine ⟨3,1,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
    change FA k _
    simp [FA,move] <;> omega
  · refine ⟨3,0,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
    change FA k _
    simp [FA,move] <;> omega
  · exact (ne rfl).elim
  · by_cases hb0 : d 0 ≤ 0+1
    · refine ⟨3,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 2 - 1*(k+1)) ≤ 0
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ (d 2 - 1*(k+1))
        · refine ⟨3,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨3,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ 0
        · refine ⟨3,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨3,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · refine ⟨2,1,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
    change FA k _
    simp [FA,move] <;> omega
  · refine ⟨2,0,by decide,by dsimp [move]; omega,0,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
    change FA k _
    simp [FA,move] <;> omega
  · by_cases hb0 : d 0 ≤ 0+1
    · refine ⟨2,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 2 - 1*(k+1)) ≤ 0
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ (d 2 - 1*(k+1))
        · refine ⟨2,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FT k _
          simp [FT,move] <;> omega
        · refine ⟨2,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ 0
        · refine ⟨2,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FS k _
          simp [FS,move] <;> omega
        · refine ⟨2,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FB k _
          simp [FB,move] <;> omega
  · exact (ne rfl).elim

private theorem caseC (k : ℕ) (hk : 0 < k) (d : Position) (hh : FC k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 2
      · by_cases hb2 : d 1 ≤ 0
        · by_cases hb3 : d 3 ≤ d 1
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FB k _
            simp [FB,move] <;> omega
      · by_cases hb2 : d 1 ≤ d 3
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 3
            · by_cases hb5 : d 2 ≤ 0
              · by_cases hb6 : d 1 ≤ d 2
                · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FT k _
                  simp [FT,move] <;> omega
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
              · by_cases hb6 : d 1 ≤ 0
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · refine ⟨0,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FB k _
                  simp [FB,move] <;> omega
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 3 ≤ d 2
                · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · by_cases hb7 : d 2 ≤ d 1
                  · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FT k _
                    simp [FT,move] <;> omega
                  · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FS k _
                    simp [FS,move] <;> omega
              · refine ⟨1,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                change FC k _
                simp [FC,move] <;> omega
        · refine ⟨1,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FC k _
          simp [FC,move] <;> omega
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 1
      · by_cases hb2 : d 2 ≤ 0
        · by_cases hb3 : d 3 ≤ d 2
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FB k _
            simp [FB,move] <;> omega
      · by_cases hb2 : d 2 ≤ d 3
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 3
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 2 ≤ d 1
                · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FT k _
                  simp [FT,move] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
              · by_cases hb6 : d 2 ≤ 0
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FB k _
                  simp [FB,move] <;> omega
            · by_cases hb5 : d 2 ≤ 0
              · by_cases hb6 : d 3 ≤ d 1
                · refine ⟨0,3,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · by_cases hb7 : d 1 ≤ d 2
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FT k _
                    simp [FT,move] <;> omega
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FS k _
                    simp [FS,move] <;> omega
              · refine ⟨2,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                change FC k _
                simp [FC,move] <;> omega
        · refine ⟨2,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FC k _
          simp [FC,move] <;> omega
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 1
      · by_cases hb2 : d 2 ≤ 0
        · by_cases hb3 : d 3 ≤ d 2
          · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FS k _
            simp [FS,move] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FB k _
            simp [FB,move] <;> omega
      · by_cases hb2 : d 3 ≤ d 2
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
            change FT k _
            simp [FT,move] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 2
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 3 ≤ d 1
                · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FT k _
                  simp [FT,move] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
              · by_cases hb6 : d 3 ≤ 0
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,1,Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FB k _
                  simp [FB,move] <;> omega
            · by_cases hb5 : d 3 ≤ 0
              · by_cases hb6 : d 2 ≤ d 1
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![2,0,1,3] : Fin 4 → Fin 4) (by decide),?_⟩
                  change FS k _
                  simp [FS,move] <;> omega
                · by_cases hb7 : d 1 ≤ d 3
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FT k _
                    simp [FT,move] <;> omega
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![1,0,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                    change FS k _
                    simp [FS,move] <;> omega
              · refine ⟨3,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
                change FC k _
                simp [FC,move] <;> omega
        · refine ⟨3,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
          change FC k _
          simp [FC,move] <;> omega
  · change k+1 ≤ d 1 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · exact (ne rfl).elim

private theorem caseD (k : ℕ) (hk : 0 < k) (d : Position) (hh : FD k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 3*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FC k _
      simp [FC,move] <;> omega
    · refine ⟨1,0,by decide,by dsimp [move]; omega,3,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FD k _
      simp [FD,move] <;> omega
  · by_cases hb0 : (d 0 - 3*(k+1)) ≤ 0
    · refine ⟨2,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FC k _
      simp [FC,move] <;> omega
    · refine ⟨2,0,by decide,by dsimp [move]; omega,3,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FD k _
      simp [FD,move] <;> omega
  · by_cases hb0 : (d 0 - 3*(k+1)) ≤ 0
    · refine ⟨3,0,by decide,by dsimp [move]; omega,2,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FC k _
      simp [FC,move] <;> omega
    · refine ⟨3,0,by decide,by dsimp [move]; omega,3,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FD k _
      simp [FD,move] <;> omega
  · change k+1 ≤ d 1 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · exact (ne rfl).elim

private theorem caseS (k : ℕ) (hk : 0 < k) (d : Position) (hh : FS k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · refine ⟨1,0,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FS k _
      simp [FS,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨2,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · refine ⟨2,0,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FS k _
      simp [FS,move] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨3,0,by decide,by dsimp [move]; omega,5,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FT k _
      simp [FT,move] <;> omega
    · refine ⟨3,0,by decide,by dsimp [move]; omega,4,Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),?_⟩
      change FS k _
      simp [FS,move] <;> omega
  · change k+1 ≤ d 1 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · exact (ne rfl).elim

private theorem caseT (k : ℕ) (hk : 0 < k) (d : Position) (hh : FT k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 0 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 1 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 2 at legal
    omega
  · exact (ne rfl).elim
  · change k+1 ≤ d 2 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · change k+1 ≤ d 3 at legal
    omega
  · exact (ne rfl).elim

private theorem perm_step (k : ℕ) (p : Position) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    move k (p ∘ e) i j = move k p (e i) (e j) ∘ e := by
  funext v; simp [move,Function.comp_apply]

theorem shapes_lose (k : ℕ) (hk : 0<k) (d : Position) (hd : Shapes k d) :
    nextWins k d=false := by
  apply closed_reply_loses k (Shapes k) _ d hd
  intro p shape i j ne legal
  obtain ⟨q,e,normalP⟩ := shape
  have br : HasReply k (p ∘ e) (e.symm i) (e.symm j) := by
    have ne' := e.symm.injective.ne ne
    have legal' : k+1 ≤ (p ∘ e) (e.symm i) := by simpa using legal
    fin_cases q
    · exact caseA k hk (p ∘ e) normalP _ _ ne' legal'
    · exact caseB k hk (p ∘ e) normalP _ _ ne' legal'
    · exact caseC k hk (p ∘ e) normalP _ _ ne' legal'
    · exact caseD k hk (p ∘ e) normalP _ _ ne' legal'
    · exact caseS k hk (p ∘ e) normalP _ _ ne' legal'
    · exact caseT k hk (p ∘ e) normalP _ _ ne' legal'
  obtain ⟨u,v,uv,lu,q',g,hg⟩ := br
  have hh : move k (p ∘ e) (e.symm i) (e.symm j) = move k p i j ∘ e := by simp [perm_step]
  rw [hh] at lu hg
  rw [perm_step] at hg
  exact ⟨e u,e v,e.injective.ne uv,lu,q',g.trans e,hg⟩

theorem losing_at_seven_add_two (k : ℕ) (hk : 0<k) :
    ∃ c : Position, (∑ i,c i)=7*k+2 ∧ nextWins k c=false := by
  let c : Position := ![4*k+2,k,k,k]
  refine ⟨c,?_,shapes_lose k hk c ⟨3,Equiv.refl _,?_⟩⟩
  · simp [c,Fin.sum_univ_four]; omega
  · change FD k _
    simp [FD,c]; omega

theorem losing_through_seven_add_two (k m : ℕ) (hk : Odd k) (hm : m≤7*k+2) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  rcases Nat.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
  · let c : Position := ![a,a,0,0]
    refine ⟨c,?_,paired_mirror k c (Or.inl ⟨rfl,rfl⟩)⟩
    simpa [c,Fin.sum_univ_four] using ha.symm
  · obtain ⟨b,hb⟩ := hk
    have eq : m+2*((7*k+2-m)/2)=7*k+2 := by omega
    exact back_even_distance k m ((7*k+2-m)/2) (eq.symm ▸ losing_at_seven_add_two k (by omega))

end PebblingThree

namespace PebblingThree
open OMA.S_oeis_a347637 PebblingLift

/-- A rich pile, one pile of size t, and two empty piles. -/
def five (k t : ℕ) : Position := ![5*k+4+t,t,0,0]

private theorem zero_reply (k t : ℕ) (hk : 0<k) (ht : t≤k) (j v : Fin 4)
    (j0 : j≠0) (v0 : v≠0) (diff : j≠v) (empty₁ : five k t j=0) (empty₂ : five k t v=0) :
    nextWins k (move k (move k (five k t) 0 j) 0 v) = false := by
  apply shapes_lose k hk
  by_cases t0 : t=0
  · refine ⟨2,Equiv.refl _,?_⟩
    change FC k _
    fin_cases j <;> fin_cases v <;> simp_all [FC,five,move] <;> omega
  · refine ⟨3,Equiv.refl _,?_⟩
    change FD k _
    fin_cases j <;> fin_cases v <;> simp_all [FD,five,move] <;> omega

theorem five_family (k : ℕ) (hk : 0<k) (t : ℕ) (ht : t≤k) :
    nextWins k (five k t)=false := by
  induction t with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro w
    obtain ⟨i,j,ij,legal,hl⟩ := (winning_move k _).mp w
    have i0 : i=0 := by fin_cases i <;> simp_all [five] <;> omega
    subst i
    have existsV : ∃ v : Fin 4, v≠0 ∧ j≠v := by fin_cases j <;> decide
    obtain ⟨v,v0,jv⟩ := existsV
    have child := (winning_move k _).mpr ⟨0,v,Ne.symm v0,by simp [five,move];omega,
      zero_reply k 0 hk ht j v (Ne.symm ij) v0 jv (by fin_cases j <;> simp_all [five])
        (by fin_cases v <;> simp_all [five])⟩
    simp_all
  | succ t ih =>
    apply Bool.eq_false_iff.mpr
    intro w
    obtain ⟨i,j,ij,legal,hl⟩ := (winning_move k _).mp w
    have i0 : i=0 := by fin_cases i <;> simp_all [five] <;> omega
    subst i
    by_cases jt : j=1
    · subst j
      have echo : move k (move k (five k (t+1)) 0 1) 1 0 = five k t := by
        funext x; fin_cases x <;> simp [five,move] <;> omega
      have child := (winning_move k _).mpr ⟨1,0,by decide,by simp [five,move],
        echo.symm ▸ ih (by omega)⟩
      simp_all
    have ex : ∃ v : Fin 4, v≠0 ∧ v≠1 ∧ j≠v := by fin_cases j <;> decide
    obtain ⟨v,v0,v1,jv⟩ := ex
    have child := (winning_move k _).mpr ⟨0,v,Ne.symm v0,by simp [five,move];omega,
      zero_reply k (t+1) hk ht j v (Ne.symm ij) v0 jv (by fin_cases j <;> simp_all [five])
        (by fin_cases v <;> simp_all [five])⟩
    simp_all

theorem losing_through_seven_add_four (k m : ℕ) (hk : Odd k) (hm : m≤7*k+4) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  rcases Nat.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
  · let c : Position := ![a,a,0,0]
    refine ⟨c,?_,paired_mirror k c (Or.inl ⟨rfl,rfl⟩)⟩
    simpa [c,Fin.sum_univ_four] using ha.symm
  · obtain ⟨b,hb⟩ := hk
    have eq : m+2*((7*k+4-m)/2)=7*k+4 := by omega
    apply back_even_distance k m ((7*k+4-m)/2)
    refine ⟨five k k,?_,five_family k (by omega) k le_rfl⟩
    simp [five,Fin.sum_univ_four]; omega

end PebblingThree

#print axioms PebblingThree.losing_through_seven_add_four
