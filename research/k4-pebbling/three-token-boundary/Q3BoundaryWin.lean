import Q3Game
import Q3OrbitShape
import H4Bridge

namespace PebbleThreeCert
open PebbleH4 OMA.S_oeis_a347637 PebblingLift

theorem boundary_proof_strong (k : ℕ) (hk : 9≤k) (odd : Odd k)
    (all : ∀ q, RowClosed q) (small : SmallLoss k) (q : Fin 15) :
    ((q=0 ∨ q=1) ∧ NAllowed k (boundary q k)) ∨ nextWins k (boundary q k)=true := by
  obtain ⟨h,hk2⟩ := odd
  have hodd : (k:ℤ)%2=1 := by omega
  fin_cases q
  · left; refine ⟨by decide,?_⟩; right; right; left; constructor
    · simp [boundary,Fin.sum_univ_four] <;> omega
    · right; right; right; right; right
      refine ⟨k,le_rfl,by omega,Equiv.refl _,?_⟩
      funext i; fin_cases i <;> simp [boundary] <;> omega
  · left; refine ⟨by decide,?_⟩; right; right; left; constructor
    · simp [boundary,Fin.sum_univ_four] <;> omega
    · right; right; right; right; left
      let e : Fin 4 → Fin 4 := ![1,2,0,3]
      refine ⟨0,by decide,Equiv.ofBijective e (by decide),?_⟩
      funext i; fin_cases i <;> simp [boundary,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨3,2,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 18 ((k:ℤ)) (((-3) + (k:ℤ))) ((k:ℤ))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.threeMin (((-3) + (k:ℤ))) ((k:ℤ)) ((k:ℤ)) ((k:ℤ))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.threeMin (((-2) + (k:ℤ))) ((k:ℤ)) ((k:ℤ)) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 17 ((k:ℤ)) (((-2) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨3,0,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 12 (((-1) + (k:ℤ))) (((-1) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,3,1]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.threeMin (((-2) + (k:ℤ))) ((k:ℤ)) (((-1) + (k:ℤ))) ((k:ℤ))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,2,3,0]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 0 (((-1) + (k:ℤ))) (((-1) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![1,0,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 17 ((k:ℤ)) (((-2) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,1,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨1,0,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 21 ((k:ℤ)) (((-2) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![3,0,1,2]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,0,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 10 (((-1) + (k:ℤ))) (((-1) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,1,2,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨2,3,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 0 (((-1) + (k:ℤ))) (((-1) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![0,2,1,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨1,0,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 21 ((k:ℤ)) (((-2) + (k:ℤ))) (((-1) + (k:ℤ)))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,0,1,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega
  · right; apply (winning_move k _).mpr
    refine ⟨1,0,by decide,by simp [boundary] <;> omega,landing_loses k (by omega) hodd all small _ ?_⟩
    apply Landing.row 21 ((k:ℤ)) (((-3) + (k:ℤ))) ((k:ℤ))
    · simp [Domain,delta,rowRule,Bounds] <;> omega
    · let e : Fin 4 → Fin 4 := ![2,0,1,3]
      refine ⟨Equiv.ofBijective e (by decide),?_⟩
      funext w; fin_cases w <;> simp [castBoard,boundary,move,layout,e] <;> omega

theorem boundary_proof (k : ℕ) (hk : 9≤k) (odd : Odd k)
    (all : ∀ q, RowClosed q) (small : SmallLoss k) (q : Fin 15) :
    NAllowed k (boundary q k) ∨ nextWins k (boundary q k)=true :=
  (boundary_proof_strong k hk odd all small q).imp And.right id

end PebbleThreeCert
