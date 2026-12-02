import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0015 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,1,5] r ↔ (((r 0) = 1) ∧ ((r 1) = 1) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0105 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,1,0,5] r ↔ (((r 0) = 1) ∧ ((r 1) = 0) ∧ ((r 2) = 1) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0204 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,2,0,4] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0311 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,3,1,1] r ↔ (((r 2) = 0) ∧ ((r 3) = 0) ∧ ((((r 0) = 1) ∧ ((r 1) = k)) ∨ (((r 0) = 0) ∧ (¬((r 1) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1013 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,0,1,3] r ↔ (((r 0) = 0) ∧ ((r 2) = 0) ∧ ((((r 1) = 1) ∧ ((r 3) = k)) ∨ (((r 1) = 0) ∧ (¬((r 3) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1112 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,1,1,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1220 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,2,2,0] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2031 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,0,3,1] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3012 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,0,1,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
