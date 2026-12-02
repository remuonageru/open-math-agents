import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0024 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,0,2,4] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0114 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,1,1,4] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0213 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,2,1,3] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0321 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,3,2,1] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1022 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,0,2,2] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1121 (k : ℤ) (r : V → ℤ) : terminal k 5 ![1,1,2,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1302 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,3,0,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2111 (k : ℤ) (r : V → ℤ) : terminal k 5 ![2,1,1,1] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3111 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,1,1,1] r ↔ (((r 0) = 0) ∧ ((r 1) = 0) ∧ ((r 2) = 0) ∧ ((r 3) = 0)) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
