import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0006 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,0,6] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0051 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,5,1] r ↔ (((r 0) = 1) ∧ ((r 1) = 1) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0141 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,1,4,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0240 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,2,4,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1004 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,0,0,4] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1103 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,1,0,3] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((((r 2) = 1) ∧ ((r 3) = k)) ∨ (((r 2) = 0) ∧ (¬((r 3) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1203 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,2,0,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2013 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,0,1,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2211 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,2,1,1] r ↔ (((r 0) = (r 1)) ∧ ((r 2) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
