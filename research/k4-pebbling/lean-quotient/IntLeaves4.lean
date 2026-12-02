import RawGame
namespace PebbleEndpoint
namespace IntegerGame
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
open OMA.S_oeis_a347637
theorem leaf0014 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,0,1,4] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0104 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,1,0,4] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0203 (k : ℤ) (r : V → ℤ) : terminal k 5 ![0,2,0,3] r ↔ False := by
  simp [terminal,fiveRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf0303 (k : ℤ) (r : V → ℤ) : terminal k 6 ![0,3,0,3] r ↔ (((r 0) = (r 2)) ∧ ((r 1) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf1012 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,0,1,2] r ↔ False := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1111 (k : ℤ) (r : V → ℤ) : terminal k 4 ![1,1,1,1] r ↔ ((((r 0) = (r 1)) ∧ ((r 2) = (r 3))) ∨ (((r 0) = (r 2)) ∧ ((r 1) = (r 3))) ∨ (((r 0) = (r 3)) ∧ ((r 1) = (r 2)))) := by
  simp [terminal,capRaw,capAtom,pairedRaw,anyRoute] <;> grind (splits := 1000) only
theorem leaf1212 (k : ℤ) (r : V → ℤ) : terminal k 6 ![1,2,1,2] r ↔ (((r 0) = (r 2)) ∧ ((r 1) = (r 3))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf2022 (k : ℤ) (r : V → ℤ) : terminal k 6 ![2,0,2,2] r ↔ False := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
theorem leaf3003 (k : ℤ) (r : V → ℤ) : terminal k 6 ![3,0,0,3] r ↔ (((r 0) = (r 3)) ∧ ((r 1) = (r 2))) := by
  simp [terminal,sixRaw,pairedRaw,orbitTest,anyRoute] <;> grind (splits := 1000) only
end IntegerGame
end PebbleEndpoint
