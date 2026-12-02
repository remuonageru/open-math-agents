import SevenKPart
import Symmetry

namespace PebblingThree
open PebblingLift OMA.S_oeis_a347637

def tied (k b : ℕ) : Position := ![3*(k+1)+b,b,k,k]

theorem tied_loses (k : ℕ) (hk : 0<k) (b : ℕ) (hb : b≤k) : nextWins k (tied k b)=false := by
  induction b with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,j,ne,legal,lost⟩ := (winning_move k _).mp h
    have i0 : i=0 := by fin_cases i <;> simp_all [tied] <;> omega
    subst i
    fin_cases j
    · exact (ne rfl).elim
    · have good : nextWins k (move k (move k (tied k 0) 0 1) 0 2)=false := by
        apply shapes_lose k hk _
        let e : Fin 4 → Fin 4 := ![1,3,0,2]
        refine ⟨1,Equiv.ofBijective e (by decide),?_⟩
        change FB k _
        simp [FB,tied,move,e] <;> omega
      have win := (winning_move k (move k (tied k 0) 0 1)).mpr ⟨0,2,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all

    · have good : nextWins k (move k (move k (tied k 0) 0 2) 2 0)=false := by
        apply shapes_lose k hk _ ⟨2,Equiv.refl _,?_⟩
        change FC k _
        simp [FC,tied,move] <;> omega
      have win := (winning_move k (move k (tied k 0) 0 2)).mpr ⟨2,0,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all

    · have good : nextWins k (move k (move k (tied k 0) 0 3) 3 0)=false := by
        apply shapes_lose k hk _ ⟨2,Equiv.refl _,?_⟩
        change FC k _
        simp [FC,tied,move] <;> omega
      have win := (winning_move k (move k (tied k 0) 0 3)).mpr ⟨3,0,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all

  | succ b ih =>
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,j,ne,legal,lost⟩ := (winning_move k _).mp h
    have i0 : i=0 := by fin_cases i <;> simp_all [tied] <;> omega
    subst i
    fin_cases j
    · exact (ne rfl).elim
    · have good : nextWins k (move k (move k (tied k (b+1)) 0 1) 1 0)=false := by
        have eq : move k (move k (tied k (b+1)) 0 1) 1 0 = tied k b := by
          funext w; fin_cases w <;> simp [tied,move] <;> omega
        rw [eq]; exact ih (by omega)
      have win := (winning_move k (move k (tied k (b+1)) 0 1)).mpr ⟨1,0,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all

    · have good : nextWins k (move k (move k (tied k (b+1)) 0 2) 2 0)=false := by
        by_cases endpt : b+1=k
        · let f : Fin 4 → Fin 4 := ![0,2,1,3]
          let e := Equiv.ofBijective f (by decide)
          have eq : move k (move k (tied k (b+1)) 0 2) 2 0 = tied k b ∘ e := by
            funext w; fin_cases w <;> simp [tied,move,e,f] <;> omega
          rw [eq,PebbleDP.nextWins_perm]
          exact ih (by omega)
        · apply shapes_lose k hk _ ⟨3,Equiv.refl _,?_⟩
          change FD k _
          simp [FD,tied,move] <;> omega
      have win := (winning_move k (move k (tied k (b+1)) 0 2)).mpr ⟨2,0,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all

    · have good : nextWins k (move k (move k (tied k (b+1)) 0 3) 3 0)=false := by
        by_cases endpt : b+1=k
        · let f : Fin 4 → Fin 4 := ![0,3,2,1]
          let e := Equiv.ofBijective f (by decide)
          have eq : move k (move k (tied k (b+1)) 0 3) 3 0 = tied k b ∘ e := by
            funext w; fin_cases w <;> simp [tied,move,e,f] <;> omega
          rw [eq,PebbleDP.nextWins_perm]
          exact ih (by omega)
        · apply shapes_lose k hk _ ⟨3,Equiv.refl _,?_⟩
          change FD k _
          simp [FD,tied,move] <;> omega
      have win := (winning_move k (move k (tied k (b+1)) 0 3)).mpr ⟨3,0,by decide,by simp [tied,move] <;> omega,good⟩
      simp_all


end PebblingThree
