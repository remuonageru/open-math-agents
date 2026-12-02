import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0013 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,0,1,3] r ↔ ((((r 0) = k) ∧ ((r 1) = k) ∧ ((r 2) ≤ (r 3))) ∨ (((r 1) = k) ∧ ((r 0) = k) ∧ ((r 2) ≤ (r 3))) ∨ (((r 1) = k) ∧ ((r 3) = k) ∧ ((r 0) = 0) ∧ ((r 2) = 0)) ∨ (((r 0) = k) ∧ ((r 3) = k) ∧ ((r 1) = 0) ∧ ((r 2) = 0))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0103 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,1,0,3] r ↔ ((((r 0) = k) ∧ ((r 2) = k) ∧ ((r 1) ≤ (r 3))) ∨ (((r 2) = k) ∧ ((r 0) = k) ∧ ((r 1) ≤ (r 3))) ∨ (((r 2) = k) ∧ ((r 3) = k) ∧ ((r 0) = 0) ∧ ((r 1) = 0)) ∨ (((r 0) = k) ∧ ((r 3) = k) ∧ ((r 2) = 0) ∧ ((r 1) = 0))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0202 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,2,0,2] r ↔ (((r 0) = (r 2)) ∧ ((r 1) = (r 3))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0302 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,3,0,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1005 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,0,0,5] r ↔ (((r 0) = 0) ∧ ((r 1) = 1) ∧ ((r 2) = 1) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1104 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,1,0,4] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1211 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,2,1,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2021 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,0,2,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2220 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,2,2,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
