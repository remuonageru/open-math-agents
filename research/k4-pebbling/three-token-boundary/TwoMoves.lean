import TwoRules
import Lift
import Symmetry

namespace ExactTwo
open OMA.S_oeis_a347637
open PebblingLift PebbleDP

def CB (k x a b d : ℕ) : Position := ![2*(k+1)+x,a,b,d]
def SB (k x y a b : ℕ) : Position := ![k+1+x,k+1+y,a,b]
def PB (k u t p q : ℕ) : Position := ![k+1+u,k+t,p,q]
def AB (k u v a b : ℕ) : Position := ![2*k+1+v,u,a,b]

def total (c : Position) : ℕ := c 0+c 1+c 2+c 3

theorem Cchildren (k x a b d : ℕ) (ha : a≤k) (hb : b≤k) (hd : d≤k) :
    nextWins k (CB k x a b d)=true ↔ nextWins k (PB k x a b d)=false ∨ nextWins k (PB k x b a d)=false ∨ nextWins k (PB k x d a b)=false := by
  have e0 : nextWins k (move k (CB k x a b d) 0 1) = nextWins k (PB k x a b d) := by
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 1 = (PB k x a b d) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e1 : nextWins k (move k (CB k x a b d) 0 2) = nextWins k (PB k x b a d) := by
    let f : Fin 4 → Fin 4 := ![0,2,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 2 = (PB k x b a d) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e2 : nextWins k (move k (CB k x a b d) 0 3) = nextWins k (PB k x d a b) := by
    let f : Fin 4 → Fin 4 := ![0,2,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (CB k x a b d) 0 3 = (PB k x d a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  rw [winning_move]
  constructor
  · rintro ⟨i,j,ij,legal,lose⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | skip
    all_goals first | (simp [CB] at legal; omega) | skip
    · change nextWins k (move k (CB k x a b d) 0 1) = false at lose
      rw [e0] at lose
      exact Or.inl lose
    · change nextWins k (move k (CB k x a b d) 0 2) = false at lose
      rw [e1] at lose
      exact Or.inr (Or.inl lose)
    · change nextWins k (move k (CB k x a b d) 0 3) = false at lose
      rw [e2] at lose
      exact Or.inr (Or.inr (lose))
  · intro h
    rcases h with h|h|h
    · exact ⟨0,1,by decide,by simp [CB] <;> omega,e0.trans h⟩
    · exact ⟨0,2,by decide,by simp [CB] <;> omega,e1.trans h⟩
    · exact ⟨0,3,by decide,by simp [CB] <;> omega,e2.trans h⟩
theorem Schildren (k x y a b : ℕ) (ha : a≤k) (hb : b≤k) :
    nextWins k (SB k x y a b)=true ↔ nextWins k (AB k x y a b)=false ∨ nextWins k (PB k y a x b)=false ∨ nextWins k (PB k y b x a)=false ∨ nextWins k (AB k y x a b)=false ∨ nextWins k (PB k x a y b)=false ∨ nextWins k (PB k x b y a)=false := by
  have e0 : nextWins k (move k (SB k x y a b) 0 1) = nextWins k (AB k x y a b) := by
    let f : Fin 4 → Fin 4 := ![1,0,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 1 = (AB k x y a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e1 : nextWins k (move k (SB k x y a b) 0 2) = nextWins k (PB k y a x b) := by
    let f : Fin 4 → Fin 4 := ![2,0,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 2 = (PB k y a x b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e2 : nextWins k (move k (SB k x y a b) 0 3) = nextWins k (PB k y b x a) := by
    let f : Fin 4 → Fin 4 := ![2,0,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 0 3 = (PB k y b x a) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e3 : nextWins k (move k (SB k x y a b) 1 0) = nextWins k (AB k y x a b) := by
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 0 = (AB k y x a b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e4 : nextWins k (move k (SB k x y a b) 1 2) = nextWins k (PB k x a y b) := by
    let f : Fin 4 → Fin 4 := ![0,2,1,3]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 2 = (PB k x a y b) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  have e5 : nextWins k (move k (SB k x y a b) 1 3) = nextWins k (PB k x b y a) := by
    let f : Fin 4 → Fin 4 := ![0,2,3,1]
    let e := Equiv.ofBijective f (by decide)
    have hp : move k (SB k x y a b) 1 3 = (PB k x b y a) ∘ e := by
      funext w; fin_cases w <;> simp [CB,SB,PB,AB,move,e,f] <;> omega
    rw [hp,nextWins_perm]
  rw [winning_move]
  constructor
  · rintro ⟨i,j,ij,legal,lose⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | skip
    all_goals first | (simp [SB] at legal; omega) | skip
    · change nextWins k (move k (SB k x y a b) 0 1) = false at lose
      rw [e0] at lose
      exact Or.inl lose
    · change nextWins k (move k (SB k x y a b) 0 2) = false at lose
      rw [e1] at lose
      exact Or.inr (Or.inl lose)
    · change nextWins k (move k (SB k x y a b) 0 3) = false at lose
      rw [e2] at lose
      exact Or.inr (Or.inr (Or.inl lose))
    · change nextWins k (move k (SB k x y a b) 1 0) = false at lose
      rw [e3] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inl lose)))
    · change nextWins k (move k (SB k x y a b) 1 2) = false at lose
      rw [e4] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl lose))))
    · change nextWins k (move k (SB k x y a b) 1 3) = false at lose
      rw [e5] at lose
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lose)))))
  · intro h
    rcases h with h|h|h|h|h|h
    · exact ⟨0,1,by decide,by simp [SB] <;> omega,e0.trans h⟩
    · exact ⟨0,2,by decide,by simp [SB] <;> omega,e1.trans h⟩
    · exact ⟨0,3,by decide,by simp [SB] <;> omega,e2.trans h⟩
    · exact ⟨1,0,by decide,by simp [SB] <;> omega,e3.trans h⟩
    · exact ⟨1,2,by decide,by simp [SB] <;> omega,e4.trans h⟩
    · exact ⟨1,3,by decide,by simp [SB] <;> omega,e5.trans h⟩
end ExactTwo
