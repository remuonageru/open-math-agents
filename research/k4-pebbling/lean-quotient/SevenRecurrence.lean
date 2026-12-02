import SevenDPTypes
import Lift

namespace PebbleSeven
open PebbleDP
open OMA.S_oeis_a347637
open PebblingLift

def fastSort (s : Four) : Four :=
  let p := min s.a s.b
  let q := max s.a s.b
  let r := min s.c s.d
  let t := max s.c s.d
  let v := max p r
  let w := min q t
  ⟨min p r,min w v,max w v,max q t⟩

theorem fastSort_eq (s : Four) : fastSort s = sort4 s := by
  cases s
  simp only [sort4,cmp01,cmp23,cmp02,cmp13,cmp12,fastSort]

def anyFour (f : Fin 4 → Bool) : Bool := f 0 || f 1 || f 2 || f 3

lemma anyFour_iff (f : Fin 4 → Bool) : anyFour f=true ↔ ∃ i, f i=true := by
  simp only [anyFour,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto

def fastMove (k : ℕ) (s : Four) (i j : Fin 4) : Four :=
  match i.val,j.val with
  | 0,1 => ⟨s.a-(k+1),s.b+k,s.c,s.d⟩
  | 0,2 => ⟨s.a-(k+1),s.b,s.c+k,s.d⟩
  | 0,3 => ⟨s.a-(k+1),s.b,s.c,s.d+k⟩
  | 1,0 => ⟨s.a+k,s.b-(k+1),s.c,s.d⟩
  | 1,2 => ⟨s.a,s.b-(k+1),s.c+k,s.d⟩
  | 1,3 => ⟨s.a,s.b-(k+1),s.c,s.d+k⟩
  | 2,0 => ⟨s.a+k,s.b,s.c-(k+1),s.d⟩
  | 2,1 => ⟨s.a,s.b+k,s.c-(k+1),s.d⟩
  | 2,3 => ⟨s.a,s.b,s.c-(k+1),s.d+k⟩
  | 3,0 => ⟨s.a+k,s.b,s.c,s.d-(k+1)⟩
  | 3,1 => ⟨s.a,s.b+k,s.c,s.d-(k+1)⟩
  | 3,2 => ⟨s.a,s.b,s.c+k,s.d-(k+1)⟩
  | _,_ => s

lemma fastMove_eq (k : ℕ) (s : Four) (i j : Fin 4) (h : i≠j) :
    fastMove k s i j = qmove k s i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

def step (k prev : ℕ) (s : Four) : Bool :=
  anyFour fun i => decide (k+1≤asPos s i) && anyFour fun j =>
    decide (i≠j) && bit prev (fastSort (fastMove k s i j))

lemma step_correct (k m prev : ℕ) (model : Model k m prev) (s : Four)
    (hm : mass s=m+1) : step k prev s=true ↔ nextWins k (asPos s)=true := by
  rw [winning_move]
  simp only [step,anyFour_iff,Bool.and_eq_true,decide_eq_true_eq]
  have follows (i j : Fin 4) (ij : i≠j) (enough : k+1≤asPos s i) :
      bit prev (fastSort (fastMove k s i j))=true ↔ nextWins k (move k (asPos s) i j)=false := by
    rw [fastSort_eq,fastMove_eq k s i j ij]
    have massChild : mass (sort4 (qmove k s i j))=m := by
      have ht := move_total k (asPos s) i j ij enough
      rw [←asPos_total,sort4_total,asPos_qmove]
      rw [asPos_total,hm] at ht
      omega
    exact (model _ (sort4_sorted _) massChild).symm.trans (by rw [sort4_qmove_nextWins])
  constructor
  · rintro ⟨i,hi,j,ij,bitChild⟩
    exact ⟨i,j,ij,hi,(follows i j ij hi).mp bitChild⟩
  · rintro ⟨i,j,ij,hi,lose⟩
    exact ⟨i,hi,j,ij,(follows i j ij hi).mpr lose⟩

def layerOK (k m prev new : ℕ) : Bool :=
  (states (m+1)).all fun s => bit new s == !step k prev s

theorem step_model (k m prev new : ℕ) (model : Model k m prev)
    (passed : layerOK k m prev new=true) : Model k (m+1) new := by
  intro s h hm
  have hx := List.all_eq_true.mp passed s (mem_states s _ h hm)
  simp only [beq_iff_eq] at hx
  have recEq := step_correct k m prev model s hm
  change bit new s = !step k prev s at hx
  rw [hx]
  rw [Bool.eq_iff_iff.mpr recEq]
  cases nextWins k (asPos s) <;> decide

end PebbleSeven
