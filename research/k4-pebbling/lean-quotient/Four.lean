import KernelRows
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637
def layout (i : Fin 35) : Position :=
  match i.val with
  | 0 => ![0,0,0,4]
  | 1 => ![0,0,1,3]
  | 2 => ![0,0,2,2]
  | 3 => ![0,0,3,1]
  | 4 => ![0,0,4,0]
  | 5 => ![0,1,0,3]
  | 6 => ![0,1,1,2]
  | 7 => ![0,1,2,1]
  | 8 => ![0,1,3,0]
  | 9 => ![0,2,0,2]
  | 10 => ![0,2,1,1]
  | 11 => ![0,2,2,0]
  | 12 => ![0,3,0,1]
  | 13 => ![0,3,1,0]
  | 14 => ![0,4,0,0]
  | 15 => ![1,0,0,3]
  | 16 => ![1,0,1,2]
  | 17 => ![1,0,2,1]
  | 18 => ![1,0,3,0]
  | 19 => ![1,1,0,2]
  | 20 => ![1,1,1,1]
  | 21 => ![1,1,2,0]
  | 22 => ![1,2,0,1]
  | 23 => ![1,2,1,0]
  | 24 => ![1,3,0,0]
  | 25 => ![2,0,0,2]
  | 26 => ![2,0,1,1]
  | 27 => ![2,0,2,0]
  | 28 => ![2,1,0,1]
  | 29 => ![2,1,1,0]
  | 30 => ![2,2,0,0]
  | 31 => ![3,0,0,1]
  | 32 => ![3,0,1,0]
  | 33 => ![3,1,0,0]
  | _ => ![4,0,0,0]
def prediction (i : Fin 35) (k : ℤ) (v : Board ℤ) : Prop :=
  match i.val with
  | 0 => row0 k (v 0) (v 1) (v 2) (v 3)
  | 1 => row1 k (v 0) (v 1) (v 2) (v 3)
  | 2 => row2 k (v 0) (v 1) (v 2) (v 3)
  | 3 => row3 k (v 0) (v 1) (v 2) (v 3)
  | 4 => row4 k (v 0) (v 1) (v 2) (v 3)
  | 5 => row5 k (v 0) (v 1) (v 2) (v 3)
  | 6 => row6 k (v 0) (v 1) (v 2) (v 3)
  | 7 => row7 k (v 0) (v 1) (v 2) (v 3)
  | 8 => row8 k (v 0) (v 1) (v 2) (v 3)
  | 9 => row9 k (v 0) (v 1) (v 2) (v 3)
  | 10 => row10 k (v 0) (v 1) (v 2) (v 3)
  | 11 => row11 k (v 0) (v 1) (v 2) (v 3)
  | 12 => row12 k (v 0) (v 1) (v 2) (v 3)
  | 13 => row13 k (v 0) (v 1) (v 2) (v 3)
  | 14 => row14 k (v 0) (v 1) (v 2) (v 3)
  | 15 => row15 k (v 0) (v 1) (v 2) (v 3)
  | 16 => row16 k (v 0) (v 1) (v 2) (v 3)
  | 17 => row17 k (v 0) (v 1) (v 2) (v 3)
  | 18 => row18 k (v 0) (v 1) (v 2) (v 3)
  | 19 => row19 k (v 0) (v 1) (v 2) (v 3)
  | 20 => row20 k (v 0) (v 1) (v 2) (v 3)
  | 21 => row21 k (v 0) (v 1) (v 2) (v 3)
  | 22 => row22 k (v 0) (v 1) (v 2) (v 3)
  | 23 => row23 k (v 0) (v 1) (v 2) (v 3)
  | 24 => row24 k (v 0) (v 1) (v 2) (v 3)
  | 25 => row25 k (v 0) (v 1) (v 2) (v 3)
  | 26 => row26 k (v 0) (v 1) (v 2) (v 3)
  | 27 => row27 k (v 0) (v 1) (v 2) (v 3)
  | 28 => row28 k (v 0) (v 1) (v 2) (v 3)
  | 29 => row29 k (v 0) (v 1) (v 2) (v 3)
  | 30 => row30 k (v 0) (v 1) (v 2) (v 3)
  | 31 => row31 k (v 0) (v 1) (v 2) (v 3)
  | 32 => row32 k (v 0) (v 1) (v 2) (v 3)
  | 33 => row33 k (v 0) (v 1) (v 2) (v 3)
  | _ => row34 k (v 0) (v 1) (v 2) (v 3)
def ordered (q : Position) (v : Board ℤ) : Prop :=
  (if q 0≤q 1 then v 0≤v 1 else v 0<v 1) ∧
  (if q 1≤q 2 then v 1≤v 2 else v 1<v 2) ∧
  (if q 2≤q 3 then v 2≤v 3 else v 2<v 3)

theorem layout_rank : ∀ i : Fin 35, (∑ j,layout i j)=4 := by decide +kernel

/-- The four-token predicate selects a quotient row after sorting by the pair
(remainder, quotient). Equal pairs can be put in either order. -/
def Four (k : ℕ) (q r : Position) : Prop :=
  ∃ n : Fin 35, ∃ e : Equiv.Perm (Fin 4), q ∘ e=layout n ∧
    let v : Board ℤ := fun i => (r (e i) : ℤ)
    ordered (layout n) v ∧ prediction n k v

private theorem raw0 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 0) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 0 k v) :
    Allowed k (fun j => (layout 0 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint0 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 1),(v 2),(4*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw1 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 1) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 1 k v) :
    Allowed k (fun j => (layout 1 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint1 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 1),(1*(k+1)+v 2),(3*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw2 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 2) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 2 k v) :
    Allowed k (fun j => (layout 2 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint2 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 1),(2*(k+1)+v 2),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw3 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 3) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 3 k v) :
    Allowed k (fun j => (layout 3 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint3 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 1),(1*(k+1)+v 3),(3*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,3,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw4 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 4) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 4 k v) :
    Allowed k (fun j => (layout 4 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint4 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 1),(v 3),(4*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,3,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw5 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 5) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 5 k v) :
    Allowed k (fun j => (layout 5 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint5 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 2),(1*(k+1)+v 1),(3*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,2,1,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw6 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 6) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 6 k v) :
    Allowed k (fun j => (layout 6 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint6 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(1*(k+1)+v 1),(1*(k+1)+v 2),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw7 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 7) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 7 k v) :
    Allowed k (fun j => (layout 7 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint7 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(1*(k+1)+v 1),(1*(k+1)+v 3),(2*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,3,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw8 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 8) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 8 k v) :
    Allowed k (fun j => (layout 8 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint8 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 3),(1*(k+1)+v 1),(3*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,2,3,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw9 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 9) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 9 k v) :
    Allowed k (fun j => (layout 9 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint9 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 2),(2*(k+1)+v 1),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,2,1,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw10 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 10) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 10 k v) :
    Allowed k (fun j => (layout 10 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint10 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(1*(k+1)+v 2),(1*(k+1)+v 3),(2*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,3,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw11 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 11) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 11 k v) :
    Allowed k (fun j => (layout 11 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint11 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 3),(2*(k+1)+v 1),(2*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,2,3,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw12 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 12) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 12 k v) :
    Allowed k (fun j => (layout 12 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint12 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 2),(1*(k+1)+v 3),(3*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,3,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw13 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 13) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 13 k v) :
    Allowed k (fun j => (layout 13 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2<v 3 at z
  have pat := endpoint13 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 3),(1*(k+1)+v 2),(3*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,3,2,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw14 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 14) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 14 k v) :
    Allowed k (fun j => (layout 14 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint14 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 0),(v 2),(v 3),(4*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,3,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw15 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 15) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 15 k v) :
    Allowed k (fun j => (layout 15 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint15 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 2),(1*(k+1)+v 0),(3*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,0,1,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw16 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 16) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 16 k v) :
    Allowed k (fun j => (layout 16 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint16 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(1*(k+1)+v 0),(1*(k+1)+v 2),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,0,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw17 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 17) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 17 k v) :
    Allowed k (fun j => (layout 17 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint17 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(1*(k+1)+v 0),(1*(k+1)+v 3),(2*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,0,3,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw18 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 18) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 18 k v) :
    Allowed k (fun j => (layout 18 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint18 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 3),(1*(k+1)+v 0),(3*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,0,3,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw19 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 19) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 19 k v) :
    Allowed k (fun j => (layout 19 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint19 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(1*(k+1)+v 0),(1*(k+1)+v 1),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,2,0,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw20 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 20) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 20 k v) :
    Allowed k (fun j => (layout 20 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint20 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(1*(k+1)+v 0),(1*(k+1)+v 1),(1*(k+1)+v 2),(1*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![0,1,2,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw21 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 21) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 21 k v) :
    Allowed k (fun j => (layout 21 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint21 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 3),(1*(k+1)+v 0),(1*(k+1)+v 1),(2*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,2,3,0]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw22 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 22) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 22 k v) :
    Allowed k (fun j => (layout 22 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint22 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(1*(k+1)+v 0),(1*(k+1)+v 3),(2*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,3,0,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw23 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 23) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 23 k v) :
    Allowed k (fun j => (layout 23 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2<v 3 at z
  have pat := endpoint23 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 3),(1*(k+1)+v 0),(1*(k+1)+v 2),(2*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![1,3,2,0]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw24 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 24) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 24 k v) :
    Allowed k (fun j => (layout 24 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint24 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(v 3),(1*(k+1)+v 0),(3*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,3,0,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw25 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 25) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 25 k v) :
    Allowed k (fun j => (layout 25 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint25 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 2),(2*(k+1)+v 0),(2*(k+1)+v 3),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,0,1,3]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw26 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 26) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 26 k v) :
    Allowed k (fun j => (layout 26 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint26 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(1*(k+1)+v 2),(1*(k+1)+v 3),(2*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,0,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw27 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 27) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 27 k v) :
    Allowed k (fun j => (layout 27 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint27 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 3),(2*(k+1)+v 0),(2*(k+1)+v 2),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,0,3,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw28 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 28) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 28 k v) :
    Allowed k (fun j => (layout 28 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint28 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(1*(k+1)+v 1),(1*(k+1)+v 3),(2*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,1,0,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw29 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 29) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 29 k v) :
    Allowed k (fun j => (layout 29 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint29 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 3),(1*(k+1)+v 1),(1*(k+1)+v 2),(2*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,1,2,0]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw30 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 30) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 30 k v) :
    Allowed k (fun j => (layout 30 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0≤v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint30 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(v 3),(2*(k+1)+v 0),(2*(k+1)+v 1),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![2,3,0,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw31 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 31) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 31 k v) :
    Allowed k (fun j => (layout 31 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint31 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 2),(1*(k+1)+v 3),(3*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,0,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw32 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 32) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 32 k v) :
    Allowed k (fun j => (layout 32 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2<v 3 at z
  have pat := endpoint32 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 3),(1*(k+1)+v 2),(3*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,0,2,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw33 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 33) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 33 k v) :
    Allowed k (fun j => (layout 33 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1<v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint33 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 2),(v 3),(1*(k+1)+v 1),(3*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,2,0,1]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

private theorem raw34 (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (hlo : 0≤v 0) (hhi : v 3≤k) (ho : ordered (layout 34) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction 34 k v) :
    Allowed k (fun j => (layout 34 j : ℤ)*(k+1)+v j) := by
  rcases ho with ⟨u,w,z⟩
  change v 0<v 1 at u
  change v 1≤v 2 at w
  change v 2≤v 3 at z
  have pat := endpoint34 k (v 0) (v 1) (v 2) (v 3) hk odd hlo hhi u w z sumR pred
  refine ⟨(v 1),(v 2),(v 3),(4*(k+1)+v 0),by omega,by omega,by omega,?_,pattern_sorted (by omega) pat⟩
  let perm : Fin 4 → Fin 4 := ![3,0,1,2]
  refine ⟨Equiv.ofBijective perm (by decide),?_⟩
  funext j
  fin_cases j <;> first | rfl | simp [layout,perm]

theorem raw_four (n : Fin 35) (k : ℤ) (v : Board ℤ) (hk : 9≤k) (odd : k%2=1)
    (lo : 0≤v 0) (hi : v 3≤k) (ord : ordered (layout n) v)
    (sumR : v 0+v 1+v 2+v 3=3*k-3) (pred : prediction n k v) :
    Allowed k (fun j => (layout n j : ℤ)*(k+1)+v j) := by
  fin_cases n
  · exact raw0 k v hk odd lo hi ord sumR pred
  · exact raw1 k v hk odd lo hi ord sumR pred
  · exact raw2 k v hk odd lo hi ord sumR pred
  · exact raw3 k v hk odd lo hi ord sumR pred
  · exact raw4 k v hk odd lo hi ord sumR pred
  · exact raw5 k v hk odd lo hi ord sumR pred
  · exact raw6 k v hk odd lo hi ord sumR pred
  · exact raw7 k v hk odd lo hi ord sumR pred
  · exact raw8 k v hk odd lo hi ord sumR pred
  · exact raw9 k v hk odd lo hi ord sumR pred
  · exact raw10 k v hk odd lo hi ord sumR pred
  · exact raw11 k v hk odd lo hi ord sumR pred
  · exact raw12 k v hk odd lo hi ord sumR pred
  · exact raw13 k v hk odd lo hi ord sumR pred
  · exact raw14 k v hk odd lo hi ord sumR pred
  · exact raw15 k v hk odd lo hi ord sumR pred
  · exact raw16 k v hk odd lo hi ord sumR pred
  · exact raw17 k v hk odd lo hi ord sumR pred
  · exact raw18 k v hk odd lo hi ord sumR pred
  · exact raw19 k v hk odd lo hi ord sumR pred
  · exact raw20 k v hk odd lo hi ord sumR pred
  · exact raw21 k v hk odd lo hi ord sumR pred
  · exact raw22 k v hk odd lo hi ord sumR pred
  · exact raw23 k v hk odd lo hi ord sumR pred
  · exact raw24 k v hk odd lo hi ord sumR pred
  · exact raw25 k v hk odd lo hi ord sumR pred
  · exact raw26 k v hk odd lo hi ord sumR pred
  · exact raw27 k v hk odd lo hi ord sumR pred
  · exact raw28 k v hk odd lo hi ord sumR pred
  · exact raw29 k v hk odd lo hi ord sumR pred
  · exact raw30 k v hk odd lo hi ord sumR pred
  · exact raw31 k v hk odd lo hi ord sumR pred
  · exact raw32 k v hk odd lo hi ord sumR pred
  · exact raw33 k v hk odd lo hi ord sumR pred
  · exact raw34 k v hk odd lo hi ord sumR pred

/-- Every even four-token loss predicted by the checked rule table at 7k+1
has a form admitted by the sparse H3 upper bound. -/
theorem four_allowed (k : ℕ) (q r : Position) (hk : 9≤k) (odd : Odd k)
    (bound : ∀ i,r i ≤ k) (total : (∑ i,(q i*(k+1)+r i))=7*k+1)
    (h : Four k q r) : NAllowed k (fun i => q i*(k+1)+r i) := by
  obtain ⟨n,e,hq,ord,pred⟩ := h
  let v : Board ℤ := fun i => (r (e i) : ℤ)
  have qr : (∑ i,q i)=4 := by
    rw [←Equiv.sum_comp e q]
    change (∑ i,(q ∘ e) i)=4
    rw [hq];exact layout_rank n
  have tr : (∑ i,r (e i))+4*(k+1)=7*k+1 := by
    rw [Equiv.sum_comp e r]
    rw [Finset.sum_add_distrib,←Finset.sum_mul,qr] at total;omega
  rw [Fin.sum_univ_four] at tr
  have trZ : v 0+v 1+v 2+v 3+4*((k:ℤ)+1)=7*k+1 := by dsimp [v];exact_mod_cast tr
  have hodd : (k:ℤ)%2=1 := by obtain ⟨a,ha⟩ := odd; omega
  have raw := raw_four n (k:ℤ) v (by exact_mod_cast hk) hodd (by dsimp [v];omega)
    (by dsimp [v];exact_mod_cast bound (e 3)) ord (by omega) pred
  apply (allowed_cast_iff k hk _).mp
  apply allowed_reordered _ raw
  refine ⟨e.symm,?_⟩
  funext i
  have heq := congrFun hq (e.symm i)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at heq
  simp [Function.comp_apply,v,←heq]

end PebbleEndpoint
#print axioms PebbleEndpoint.four_allowed
