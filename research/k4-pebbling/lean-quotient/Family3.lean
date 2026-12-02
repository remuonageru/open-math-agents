import FiveFramework
namespace PebbleEndpoint
open PebbleQuotient PebbleH4 OMA.S_oeis_a347637 QRTrees
private theorem idxTwo {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2 = c := rfl
private theorem idxThree {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3 = d := rfl
attribute [local simp] idxTwo idxThree
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
theorem replies_family3 (k x t : ℕ) (hk : 9≤k) (odd : Odd k) (hx : x≤k) (ht : t≤k) : fiveReplies k (withDigits 0 0 0 5 1 1 1 k) := by
  apply forFour <;> apply forFour <;> intro L
  · exact False.elim (L.1 rfl)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim (L.1 rfl)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · exact False.elim (L.1 rfl)
  · exact False.elim ((by decide : ¬(0:ℕ)<0) L.2)
  · refine ⟨3,1,?_,?_⟩
    · simp (config := {decide := true}) [State.legal,State.step,withDigits] <;> first | omega | split_ifs <;> omega
    · have eq : (((withDigits 0 0 0 5 1 1 1 k).step k 3 0).step k 3 1)=(withDigits 1 1 0 3 0 0 1 k) := by
        apply state_eq_four <;> simp (config := {decide := true}) [State.step,withDigits] <;> first | omega | split_ifs <;> omega
      rw [eq]
      have rg : (withDigits 1 1 0 3 0 0 1 k).rank=5 := by norm_num [State.rank,withDigits,Fin.sum_univ_four] <;> rfl
      simp only [classifier,model,rg]
      right;right;right;right;right;skip
      refine ⟨namedPerm 8,?_⟩
      apply for_position_eq
      · change 1*(k+1)+0=k+1
        omega
      · change 1*(k+1)+0=k+1
        omega
      · change 0*(k+1)+1=1
        omega
      · change 3*(k+1)+k=4*(k+1)-1
        omega
  · refine ⟨3,0,?_,?_⟩
    · simp (config := {decide := true}) [State.legal,State.step,withDigits] <;> first | omega | split_ifs <;> omega
    · have eq : (((withDigits 0 0 0 5 1 1 1 k).step k 3 1).step k 3 0)=(withDigits 1 1 0 3 0 0 1 k) := by
        apply state_eq_four <;> simp (config := {decide := true}) [State.step,withDigits] <;> first | omega | split_ifs <;> omega
      rw [eq]
      have rg : (withDigits 1 1 0 3 0 0 1 k).rank=5 := by norm_num [State.rank,withDigits,Fin.sum_univ_four] <;> rfl
      simp only [classifier,model,rg]
      right;right;right;right;right;skip
      refine ⟨namedPerm 8,?_⟩
      apply for_position_eq
      · change 1*(k+1)+0=k+1
        omega
      · change 1*(k+1)+0=k+1
        omega
      · change 0*(k+1)+1=1
        omega
      · change 3*(k+1)+k=4*(k+1)-1
        omega
  · refine ⟨3,0,?_,?_⟩
    · simp (config := {decide := true}) [State.legal,State.step,withDigits] <;> first | omega | split_ifs <;> omega
    · have eq : (((withDigits 0 0 0 5 1 1 1 k).step k 3 2).step k 3 0)=(withDigits 1 0 1 3 0 1 0 k) := by
        apply state_eq_four <;> simp (config := {decide := true}) [State.step,withDigits] <;> first | omega | split_ifs <;> omega
      rw [eq]
      have rg : (withDigits 1 0 1 3 0 1 0 k).rank=5 := by norm_num [State.rank,withDigits,Fin.sum_univ_four] <;> rfl
      simp only [classifier,model,rg]
      right;right;right;right;right;skip
      refine ⟨namedPerm 6,?_⟩
      apply for_position_eq
      · change 1*(k+1)+0=k+1
        omega
      · change 0*(k+1)+1=1
        omega
      · change 1*(k+1)+0=k+1
        omega
      · change 3*(k+1)+k=4*(k+1)-1
        omega
  · exact False.elim (L.1 rfl)
end PebbleEndpoint
#print axioms PebbleEndpoint.replies_family3
