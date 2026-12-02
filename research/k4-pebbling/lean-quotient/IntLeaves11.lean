import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0033 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,3,3] r ↔ (((r 0) = (r 1)) ∧ ((r 2) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0123 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,1,2,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0222 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,2,2,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0411 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,4,1,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1032 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,0,3,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1131 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,1,3,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2003 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,0,0,3] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2121 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,1,2,1] r ↔ (((r 0) = (r 2)) ∧ ((r 1) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
