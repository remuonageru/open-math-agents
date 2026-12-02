import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0004 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,0,0,4] r ↔ ((((r 2) = k) ∧ ((r 3) = k) ∧ ((r 0) = (r 1)) ∧ (((r 0) = 0) ∨ ((r 0) = 1))) ∨ (((r 1) = k) ∧ ((r 3) = k) ∧ ((r 0) = (r 2)) ∧ (((r 0) = 0) ∨ ((r 0) = 1))) ∨ (((r 2) = k) ∧ ((r 3) = k) ∧ ((r 1) = (r 0)) ∧ (((r 1) = 0) ∨ ((r 1) = 1))) ∨ (((r 0) = k) ∧ ((r 3) = k) ∧ ((r 1) = (r 2)) ∧ (((r 1) = 0) ∨ ((r 1) = 1))) ∨ (((r 1) = k) ∧ ((r 3) = k) ∧ ((r 2) = (r 0)) ∧ (((r 2) = 0) ∨ ((r 2) = 1))) ∨ (((r 0) = k) ∧ ((r 3) = k) ∧ ((r 2) = (r 1)) ∧ (((r 2) = 0) ∨ ((r 2) = 1)))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0041 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,0,4,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0131 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,1,3,1] r ↔ (((r 1) = 0) ∧ ((r 3) = 0) ∧ ((((r 0) = 1) ∧ ((r 2) = k)) ∨ (((r 0) = 0) ∧ (¬((r 2) ≤ 0))))) := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0230 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,2,3,0] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0420 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,4,2,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1041 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,0,4,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1140 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,1,4,0] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2004 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,0,0,4] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2130 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,1,3,0] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
