import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0023 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,0,2,3] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0113 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,1,1,3] r ↔ (((r 1) = 0) ∧ ((r 2) = 0) ∧ ((((r 0) = 1) ∧ ((r 3) = k)) ∨ (((r 0) = 0) ∧ (¬((r 3) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0212 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,2,1,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0320 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,3,2,0] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1021 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,0,2,1] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1120 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,1,2,0] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1230 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,2,3,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2103 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,1,0,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3102 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,1,0,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
