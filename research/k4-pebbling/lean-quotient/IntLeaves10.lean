import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0032 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,0,3,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0122 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,1,2,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0221 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,2,2,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0402 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,4,0,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1031 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,0,3,1] r ↔ (((r 0) = 0) ∧ ((r 3) = 0) ∧ ((((r 1) = 1) ∧ ((r 2) = k)) ∨ (((r 1) = 0) ∧ (¬((r 2) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1130 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,1,3,0] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((((r 3) = 1) ∧ ((r 2) = k)) ∨ (((r 3) = 0) ∧ (¬((r 2) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1320 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,3,2,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2120 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,1,2,0] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
