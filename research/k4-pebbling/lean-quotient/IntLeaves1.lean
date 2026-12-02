import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0005 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,0,0,5] r ↔ ((((r 3) = 2) ∧ ((((r 0) = 0) ∧ ((r 1) = 1) ∧ ((r 2) = 1)) ∨ (((r 1) = 0) ∧ ((r 2) = 1) ∧ ((r 0) = 1)) ∨ (((r 2) = 0) ∧ ((r 0) = 1) ∧ ((r 1) = 1)))) ∨ (((r 3) = 3) ∧ ((r 0) = 1) ∧ ((r 1) = 1) ∧ ((r 2) = 1)) ∨ (((r 3) = k) ∧ ((r 0) = 1) ∧ ((r 1) = 1) ∧ ((r 2) = 1)) ∨ (((r 1) = 0) ∧ ((r 2) = 0) ∧ (((r 0) = 0) ∨ (((r 0) = 1) ∧ ((r 3) = k)) ∨ (((r 3) ≤ (r 0)) ∧ (¬((r 0) = (2 + (r 3))))))) ∨ (((r 2) = 0) ∧ ((r 0) = 0) ∧ (((r 1) = 0) ∨ (((r 1) = 1) ∧ ((r 3) = k)) ∨ (((r 3) ≤ (r 1)) ∧ (¬((r 1) = (2 + (r 3))))))) ∨ (((r 0) = 0) ∧ ((r 1) = 0) ∧ (((r 2) = 0) ∨ (((r 2) = 1) ∧ ((r 3) = k)) ∨ (((r 3) ≤ (r 2)) ∧ (¬((r 2) = (2 + (r 3)))))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0042 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,4,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0132 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,1,3,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0231 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,2,3,1] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1003 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,0,0,3] r ↔ ((((r 1) = k) ∧ ((r 2) = k) ∧ ((r 0) ≤ (r 3))) ∨ (((r 2) = k) ∧ ((r 1) = k) ∧ ((r 0) ≤ (r 3))) ∨ (((r 2) = k) ∧ ((r 3) = k) ∧ ((r 1) = 0) ∧ ((r 0) = 0)) ∨ (((r 1) = k) ∧ ((r 3) = k) ∧ ((r 2) = 0) ∧ ((r 0) = 0))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1102 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,1,0,2] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1202 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,2,0,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2012 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,0,1,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2202 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,2,0,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
