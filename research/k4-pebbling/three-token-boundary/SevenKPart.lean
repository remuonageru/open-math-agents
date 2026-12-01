import Backward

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
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 0 - 1*(k+1)) ≤ d 2
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![1,0,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,2,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
      · by_cases hb2 : (d 0 - 1*(k+1)) ≤ d 3
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨1,2,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![1,0,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
          · refine ⟨1,2,by decide,by dsimp [move]; omega,1,?_⟩
            let f : Fin 4 → Fin 4 := ![0,3,1,2]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FB k _
            simp [FB,move,e,f] <;> omega
        · refine ⟨1,0,by decide,by dsimp [move]; omega,0,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FA k _
          simp [FA,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨1,3,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨1,3,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨1,2,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨1,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨1,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨1,2,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 0 - 1*(k+1)) ≤ d 2
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![1,2,0,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
      · by_cases hb2 : (d 0 - 1*(k+1)) ≤ d 3
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,1,?_⟩
            let f : Fin 4 → Fin 4 := ![1,3,0,2]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FB k _
            simp [FB,move,e,f] <;> omega
        · refine ⟨0,1,by decide,by dsimp [move]; omega,0,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FA k _
          simp [FA,move,e,f] <;> omega
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨0,3,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨0,3,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : d 2 ≤ 0
      · by_cases hb2 : d 3 ≤ d 2
        · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : d 3 ≤ 0
        · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨0,2,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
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
  · refine ⟨3,1,by decide,by dsimp [move]; omega,0,?_⟩
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    refine ⟨e,?_⟩
    change FA k _
    simp [FA,move,e,f] <;> omega
  · refine ⟨3,0,by decide,by dsimp [move]; omega,0,?_⟩
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    refine ⟨e,?_⟩
    change FA k _
    simp [FA,move,e,f] <;> omega
  · exact (ne rfl).elim
  · by_cases hb0 : d 0 ≤ 0+1
    · refine ⟨3,2,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 2 - 1*(k+1)) ≤ 0
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ (d 2 - 1*(k+1))
        · refine ⟨3,2,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨3,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ 0
        · refine ⟨3,2,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨3,2,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
  · refine ⟨2,1,by decide,by dsimp [move]; omega,0,?_⟩
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    refine ⟨e,?_⟩
    change FA k _
    simp [FA,move,e,f] <;> omega
  · refine ⟨2,0,by decide,by dsimp [move]; omega,0,?_⟩
    let f : Fin 4 → Fin 4 := ![0,1,2,3]
    let e := Equiv.ofBijective f (by decide)
    refine ⟨e,?_⟩
    change FA k _
    simp [FA,move,e,f] <;> omega
  · by_cases hb0 : d 0 ≤ 0+1
    · refine ⟨2,3,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 2 - 1*(k+1)) ≤ 0
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ (d 2 - 1*(k+1))
        · refine ⟨2,3,by decide,by dsimp [move]; omega,5,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FT k _
          simp [FT,move,e,f] <;> omega
        · refine ⟨2,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![3,0,1,2]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
      · by_cases hb2 : (d 3 - 1*(k+1)) ≤ 0
        · refine ⟨2,3,by decide,by dsimp [move]; omega,4,?_⟩
          let f : Fin 4 → Fin 4 := ![2,0,1,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FS k _
          simp [FS,move,e,f] <;> omega
        · refine ⟨2,3,by decide,by dsimp [move]; omega,1,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FB k _
          simp [FB,move,e,f] <;> omega
  · exact (ne rfl).elim

private theorem caseC (k : ℕ) (hk : 0 < k) (d : Position) (hh : FC k d)
    (i j : Fin 4) (ne : i≠j) (legal : k+1≤d i) : HasReply k d i j := by
  obtain ⟨h0,h1,h2,h3⟩ := hh
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 2
      · by_cases hb2 : d 1 ≤ 0
        · by_cases hb3 : d 3 ≤ d 1
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![3,0,1,2]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![1,0,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,1,?_⟩
            let f : Fin 4 → Fin 4 := ![0,2,1,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FB k _
            simp [FB,move,e,f] <;> omega
      · by_cases hb2 : d 1 ≤ d 3
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 3
            · by_cases hb5 : d 2 ≤ 0
              · by_cases hb6 : d 1 ≤ d 2
                · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,1,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FT k _
                  simp [FT,move,e,f] <;> omega
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![1,0,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
              · by_cases hb6 : d 1 ≤ 0
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![2,0,1,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · refine ⟨0,2,by decide,by dsimp [move]; omega,1,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,3,1,2]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FB k _
                  simp [FB,move,e,f] <;> omega
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 3 ≤ d 2
                · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![3,0,1,2]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · by_cases hb7 : d 2 ≤ d 1
                  · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
                    let f : Fin 4 → Fin 4 := ![0,1,2,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FT k _
                    simp [FT,move,e,f] <;> omega
                  · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
                    let f : Fin 4 → Fin 4 := ![2,0,1,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FS k _
                    simp [FS,move,e,f] <;> omega
              · refine ⟨1,0,by decide,by dsimp [move]; omega,2,?_⟩
                let f : Fin 4 → Fin 4 := ![0,1,2,3]
                let e := Equiv.ofBijective f (by decide)
                refine ⟨e,?_⟩
                change FC k _
                simp [FC,move,e,f] <;> omega
        · refine ⟨1,0,by decide,by dsimp [move]; omega,2,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FC k _
          simp [FC,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 1
      · by_cases hb2 : d 2 ≤ 0
        · by_cases hb3 : d 3 ≤ d 2
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![3,0,1,2]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![2,0,1,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
          · refine ⟨0,3,by decide,by dsimp [move]; omega,1,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FB k _
            simp [FB,move,e,f] <;> omega
      · by_cases hb2 : d 2 ≤ d 3
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,3,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 3
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 2 ≤ d 1
                · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,1,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FT k _
                  simp [FT,move,e,f] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![2,0,1,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
              · by_cases hb6 : d 2 ≤ 0
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![1,0,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,1,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,3,1,2]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FB k _
                  simp [FB,move,e,f] <;> omega
            · by_cases hb5 : d 2 ≤ 0
              · by_cases hb6 : d 3 ≤ d 1
                · refine ⟨0,3,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![3,0,1,2]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · by_cases hb7 : d 1 ≤ d 2
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
                    let f : Fin 4 → Fin 4 := ![0,1,2,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FT k _
                    simp [FT,move,e,f] <;> omega
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                    let f : Fin 4 → Fin 4 := ![1,0,2,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FS k _
                    simp [FS,move,e,f] <;> omega
              · refine ⟨2,0,by decide,by dsimp [move]; omega,2,?_⟩
                let f : Fin 4 → Fin 4 := ![0,1,2,3]
                let e := Equiv.ofBijective f (by decide)
                refine ⟨e,?_⟩
                change FC k _
                simp [FC,move,e,f] <;> omega
        · refine ⟨2,0,by decide,by dsimp [move]; omega,2,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FC k _
          simp [FC,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 2*(k+1)) ≤ 0
    · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · by_cases hb1 : (d 0 - 2*(k+1)) ≤ d 1
      · by_cases hb2 : d 2 ≤ 0
        · by_cases hb3 : d 3 ≤ d 2
          · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![3,0,1,2]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
        · by_cases hb3 : d 3 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
            let f : Fin 4 → Fin 4 := ![2,0,1,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FS k _
            simp [FS,move,e,f] <;> omega
          · refine ⟨0,2,by decide,by dsimp [move]; omega,1,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FB k _
            simp [FB,move,e,f] <;> omega
      · by_cases hb2 : d 3 ≤ d 2
        · by_cases hb3 : d 2 ≤ 0
          · refine ⟨0,2,by decide,by dsimp [move]; omega,5,?_⟩
            let f : Fin 4 → Fin 4 := ![0,1,2,3]
            let e := Equiv.ofBijective f (by decide)
            refine ⟨e,?_⟩
            change FT k _
            simp [FT,move,e,f] <;> omega
          · by_cases hb4 : (d 0 - 2*(k+1)) ≤ d 2
            · by_cases hb5 : d 1 ≤ 0
              · by_cases hb6 : d 3 ≤ d 1
                · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,1,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FT k _
                  simp [FT,move,e,f] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![3,0,1,2]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
              · by_cases hb6 : d 3 ≤ 0
                · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![1,0,2,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · refine ⟨0,1,by decide,by dsimp [move]; omega,1,?_⟩
                  let f : Fin 4 → Fin 4 := ![0,2,1,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FB k _
                  simp [FB,move,e,f] <;> omega
            · by_cases hb5 : d 3 ≤ 0
              · by_cases hb6 : d 2 ≤ d 1
                · refine ⟨0,2,by decide,by dsimp [move]; omega,4,?_⟩
                  let f : Fin 4 → Fin 4 := ![2,0,1,3]
                  let e := Equiv.ofBijective f (by decide)
                  refine ⟨e,?_⟩
                  change FS k _
                  simp [FS,move,e,f] <;> omega
                · by_cases hb7 : d 1 ≤ d 3
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,5,?_⟩
                    let f : Fin 4 → Fin 4 := ![0,1,2,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FT k _
                    simp [FT,move,e,f] <;> omega
                  · refine ⟨0,1,by decide,by dsimp [move]; omega,4,?_⟩
                    let f : Fin 4 → Fin 4 := ![1,0,2,3]
                    let e := Equiv.ofBijective f (by decide)
                    refine ⟨e,?_⟩
                    change FS k _
                    simp [FS,move,e,f] <;> omega
              · refine ⟨3,0,by decide,by dsimp [move]; omega,2,?_⟩
                let f : Fin 4 → Fin 4 := ![0,1,2,3]
                let e := Equiv.ofBijective f (by decide)
                refine ⟨e,?_⟩
                change FC k _
                simp [FC,move,e,f] <;> omega
        · refine ⟨3,0,by decide,by dsimp [move]; omega,2,?_⟩
          let f : Fin 4 → Fin 4 := ![0,1,2,3]
          let e := Equiv.ofBijective f (by decide)
          refine ⟨e,?_⟩
          change FC k _
          simp [FC,move,e,f] <;> omega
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
    · refine ⟨1,0,by decide,by dsimp [move]; omega,2,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FC k _
      simp [FC,move,e,f] <;> omega
    · refine ⟨1,0,by decide,by dsimp [move]; omega,3,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FD k _
      simp [FD,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 3*(k+1)) ≤ 0
    · refine ⟨2,0,by decide,by dsimp [move]; omega,2,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FC k _
      simp [FC,move,e,f] <;> omega
    · refine ⟨2,0,by decide,by dsimp [move]; omega,3,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FD k _
      simp [FD,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 3*(k+1)) ≤ 0
    · refine ⟨3,0,by decide,by dsimp [move]; omega,2,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FC k _
      simp [FC,move,e,f] <;> omega
    · refine ⟨3,0,by decide,by dsimp [move]; omega,3,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FD k _
      simp [FD,move,e,f] <;> omega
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
    · refine ⟨1,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · refine ⟨1,0,by decide,by dsimp [move]; omega,4,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FS k _
      simp [FS,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨2,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · refine ⟨2,0,by decide,by dsimp [move]; omega,4,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FS k _
      simp [FS,move,e,f] <;> omega
  · by_cases hb0 : (d 0 - 1*(k+1)) ≤ 0
    · refine ⟨3,0,by decide,by dsimp [move]; omega,5,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FT k _
      simp [FT,move,e,f] <;> omega
    · refine ⟨3,0,by decide,by dsimp [move]; omega,4,?_⟩
      let f : Fin 4 → Fin 4 := ![0,1,2,3]
      let e := Equiv.ofBijective f (by decide)
      refine ⟨e,?_⟩
      change FS k _
      simp [FS,move,e,f] <;> omega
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
