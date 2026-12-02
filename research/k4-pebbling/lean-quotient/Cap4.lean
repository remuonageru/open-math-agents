import Surface
namespace PebbleEndpoint
open PebbleH4 OMA.S_oeis_a347637
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
/-- Three possible pairings by quotient and residue, at arbitrary labels. -/
def qrPaired (q : Position) (r : Board ℤ) : Prop :=
  (q 0=q 1 ∧ q 2=q 3 ∧ r 0=r 1 ∧ r 2=r 3) ∨ (q 0=q 2 ∧ q 1=q 3 ∧ r 0=r 2 ∧ r 1=r 3) ∨ (q 0=q 3 ∧ q 1=q 2 ∧ r 0=r 3 ∧ r 1=r 2)
def capFamily (k : ℤ) (q : Position) (r : Board ℤ) (i j s t : Fin 4) :=
  r s=k ∧ r t=k ∧ (
    (q i=0 ∧ q j=0 ∧ q s=0 ∧ q t=4 ∧ r i=r j ∧ (r i=0 ∨ r i=1)) ∨
    (q i=0 ∧ q j=1 ∧ q s=0 ∧ q t=3 ∧ r i=0 ∧ r j=0) ∨
    (q i=1 ∧ q j=3 ∧ q s=0 ∧ q t=0 ∧ r i≤r j))
def cap4 (k : ℤ) (q : Position) (r : Board ℤ) : Prop :=
  qrPaired q r ∨
   capFamily k q r 0 1 2 3 ∨
   capFamily k q r 0 1 3 2 ∨
   capFamily k q r 0 2 1 3 ∨
   capFamily k q r 0 2 3 1 ∨
   capFamily k q r 0 3 1 2 ∨
   capFamily k q r 0 3 2 1 ∨
   capFamily k q r 1 0 2 3 ∨
   capFamily k q r 1 0 3 2 ∨
   capFamily k q r 1 2 0 3 ∨
   capFamily k q r 1 2 3 0 ∨
   capFamily k q r 1 3 0 2 ∨
   capFamily k q r 1 3 2 0 ∨
   capFamily k q r 2 0 1 3 ∨
   capFamily k q r 2 0 3 1 ∨
   capFamily k q r 2 1 0 3 ∨
   capFamily k q r 2 1 3 0 ∨
   capFamily k q r 2 3 0 1 ∨
   capFamily k q r 2 3 1 0 ∨
   capFamily k q r 3 0 1 2 ∨
   capFamily k q r 3 0 2 1 ∨
   capFamily k q r 3 1 0 2 ∨
   capFamily k q r 3 1 2 0 ∨
   capFamily k q r 3 2 0 1 ∨
   capFamily k q r 3 2 1 0
theorem cap4_iff_twoCaps (row : Fin 35) (k a b : ℤ) :
    cap4 k (layout row) ![a,b,k,k] ↔ twoCaps row k a b := by
  fin_cases row
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap0,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap1,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap2,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap3,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap4,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap5,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap6,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap7,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap8,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap9,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap10,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap11,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap12,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap13,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap14,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap15,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap16,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap17,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap18,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap19,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap20,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap21,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap22,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap23,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap24,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap25,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap26,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap27,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap28,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap29,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap30,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap31,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap32,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap33,or_assoc,and_assoc] <;> tauto
  · simp [cap4,qrPaired,capFamily,layout,twoCaps,twoCap34,or_assoc,and_assoc] <;> tauto
theorem cap4_iff_prediction (row : Fin 35) (k a b : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a)
    (ord : ordered (layout row) ![a,b,k,k]) (parity : (a+b)%2=0) (total : a+b≤k-5) :
    cap4 k (layout row) ![a,b,k,k] ↔ prediction row k ![a,b,k,k] :=
  (cap4_iff_twoCaps row k a b).trans (twoCaps_iff_prediction row k a b hk odd lo ord parity total)
end PebbleEndpoint
#print axioms PebbleEndpoint.cap4_iff_prediction
