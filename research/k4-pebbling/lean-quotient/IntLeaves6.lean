import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0022 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,0,2,2] r ↔ (((r 0) = (r 1)) ∧ ((r 2) = (r 3))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0112 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,1,1,2] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0211 (k : ℤ) (r : V → ℤ) : terminal k 4 ![0,2,1,1] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf0312 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,3,1,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1014 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,0,1,4] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1113 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,1,1,3] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1221 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,2,2,1] r ↔ (((r 0) = (r 3)) ∧ ((r 1) = (r 2))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2102 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,1,0,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3021 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,0,2,1] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
