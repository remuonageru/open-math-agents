import High
import Quotient

namespace PebbleEndpoint
open PebbleQuotient PebbleH4 OMA.S_oeis_a347637

/-- A simultaneous permutation of the quotient and remainder coordinates. -/
def qOrbit (s : State) (q r : Position) : Prop :=
  ∃ e : Equiv.Perm (Fin 4), s.q=q ∘ e ∧ s.r=r ∘ e

private theorem sameDigit {k q r Q R : ℕ} (rbd : r ≤ k) (Rbd : R ≤ k) :
    q*(k+1)+r=Q*(k+1)+R ↔ q=Q ∧ r=R := by
  constructor
  · intro h
    have A := congrArg (fun n => n / (k+1)) h
    have B := congrArg (fun n => n % (k+1)) h
    simp only [Nat.mul_comm q (k+1),Nat.mul_comm Q (k+1),Nat.mul_add_div (Nat.succ_pos k),
      Nat.div_eq_of_lt (show r<k+1 by omega),Nat.div_eq_of_lt (show R<k+1 by omega),
      Nat.add_zero] at A
    rw [Nat.mul_add_mod_of_lt (show r<k+1 by omega),Nat.mul_add_mod_of_lt (show R<k+1 by omega)] at B
    exact ⟨A,B⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem qOrbit_iff_reordered (s : State) (k : ℕ) (hs : s.bounded k) (q r : Position) (hr : ∀ i,r i≤k) :
    qOrbit s q r ↔ Reordered (s.board k) (fun i => q i*(k+1)+r i) := by
  constructor
  · rintro ⟨e,hq,hr⟩
    exact ⟨e,by funext i; simp [State.board,hq,hr]⟩
  · rintro ⟨e,he⟩
    have same (i) : s.q i = q (e i) ∧ s.r i = r (e i) :=
      (sameDigit (hs i) (hr (e i))).mp (congrFun he i)
    exact ⟨e,funext (fun i => (same i).1),funext (fun i => (same i).2)⟩

def pairDigits (s : State) : Prop :=
  PairZ (fun i => (s.q i,s.r i))

theorem pairDigits_iff (s : State) (k : ℕ) (hb : s.bounded k) :
    pairDigits s ↔ PairZ (s.board k) := by
  have eqv (i j : Fin 4) : s.board k i=s.board k j ↔ (s.q i,s.r i)=(s.q j,s.r j) := by
    simpa only [State.board,Prod.mk.injEq] using sameDigit (hb i) (hb j)
  simp only [pairDigits,PairZ,eqv]

/-- Exactly the three exceptional normalized forms, in addition to pairs. -/
def sixDigits (s : State) : Prop :=
  pairDigits s ∨
  qOrbit s ![0,1,1,4] ![0,0,0,0] ∨
  qOrbit s ![0,0,1,5] ![1,1,0,0] ∨
  qOrbit s ![1,1,1,3] ![0,0,0,0]

theorem sixDigits_iff (s : State) (k : ℕ) (hk : 1≤k) (hb : s.bounded k) :
    sixDigits s ↔ Six k (s.board k) := by
  have key (q r : Position) (bd : ∀ i,r i≤k) := qOrbit_iff_reordered s k hb q r bd
  have a := key ![0,1,1,4] ![0,0,0,0] (by intro i;fin_cases i <;> simp)
  have b := key ![0,0,1,5] ![1,1,0,0] (by intro i;fin_cases i <;> simp [hk])
  have c := key ![1,1,1,3] ![0,0,0,0] (by intro i;fin_cases i <;> simp)
  have e1 : (fun i : Fin 4 => ![0,1,1,4] i*(k+1)+![0,0,0,0] i) = ![0,k+1,k+1,4*(k+1)] := by
    funext i;fin_cases i <;> simp
  have e2 : (fun i : Fin 4 => ![0,0,1,5] i*(k+1)+![1,1,0,0] i) = ![1,1,k+1,5*(k+1)] := by
    funext i;fin_cases i <;> simp
  have e3 : (fun i : Fin 4 => ![1,1,1,3] i*(k+1)+![0,0,0,0] i) = ![k+1,k+1,k+1,3*(k+1)] := by
    funext i;fin_cases i <;> simp
  rw [e1] at a
  rw [e2] at b
  rw [e3] at c
  simp only [sixDigits,Six,pairDigits_iff s k hb,a,b,c]
end PebbleEndpoint
#print axioms PebbleEndpoint.sixDigits_iff
