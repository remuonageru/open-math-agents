import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0031 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,0,3,1] r ↔ ((((r 0) = k) ∧ ((r 1) = k) ∧ ((r 3) ≤ (r 2))) ∨ (((r 1) = k) ∧ ((r 0) = k) ∧ ((r 3) ≤ (r 2))) ∨ (((r 1) = k) ∧ ((r 2) = k) ∧ ((r 0) = 0) ∧ ((r 3) = 0)) ∨ (((r 0) = k) ∧ ((r 2) = k) ∧ ((r 1) = 0) ∧ ((r 3) = 0))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0121 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,1,2,1] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0220 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,2,2,0] r ↔ (((r 0) = (r 3)) ∧ ((r 1) = (r 2))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0330 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,3,3,0] r ↔ (((r 0) = (r 3)) ∧ ((r 1) = (r 2))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1023 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,0,2,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1122 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,1,2,2] r ↔ (((r 0) = (r 1)) ∧ ((r 2) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1311 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,3,1,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2112 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,1,1,2] r ↔ (((r 0) = (r 3)) ∧ ((r 1) = (r 2))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3120 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,1,2,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
