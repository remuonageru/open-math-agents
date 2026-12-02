import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_2
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y : Prop) : ((¬x) ∨ (¬y)) → x → y → False := by tauto

private theorem gateRule1 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule2 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule3 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule4 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule5 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule6 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule7 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule8 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule9 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule10 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule13 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule14 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule15 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule16 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule17 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule18 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule19 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule20 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule21 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule22 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule23 (x y : Prop) : ¬((¬x) ∧ (y)) → ¬x → y → False := by tauto

private theorem gateRule24 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule25 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule26 (x y z : Prop) : ¬x → ¬z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule27 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule28 (x y : Prop) : ((¬x) ∨ (y)) → x → ¬y → False := by tauto

private theorem gateRule29 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (¬z)) → False := by tauto
private theorem ar2_0_323 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * r1)) ≤ 0) → ¬((r1 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_0_326 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
private theorem ar2_0_327 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_0_328 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_0_329 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_0_334 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
private theorem ar2_0_335 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_0_336 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_0_337 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_0_342 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_0_344 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_0_345 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_0_347 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_0_348 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (2 * r1) + (-1 * r3)) ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_0_349 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_0_350 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (2 * r1) + (-1 * r3)) ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → ((k + (-1 * r2)) ≤ 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_0_351 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ¬(r1 ≤ 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_0_352 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + k + r2 + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_0_353 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_0_354 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_0_355 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → (r0 ≤ 0) → False := by omega
private theorem ar2_0_356 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar2_0_357 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_0_359 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_0_360 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (2 * r1) + (-1 * r3)) ≤ 0) → ((k + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_0_361 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → (r0 ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_0_362 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_0_363 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_0_364 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_0_365 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r2)) ≤ 0) → False := by omega
theorem u2_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r0 ≤ 0) then (¬((((k + (-1 * r1)) ≤ 0) ∧ (if (((k + r1 + r2 + r3) % 2) = 0) then (((k + r1 + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r3)) ≤ 0))) else (if ((k + r1 + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((k + r1 + (-1 * r2)) ≤ -1) ∧ (¬(((3 * k) + (-1 * r3)) ≤ 0))) else ((¬(((3 * k) + (-1 * r3)) ≤ 0)) ∧ (if ((k + r1 + (-1 * r2)) ≤ 2) then (¬((k + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + (-1 * r2)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r1 + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬((r1 + r2) ≥ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -3) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 1) ∨ (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -1)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)))))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r0 ≤ 0)
  let p11 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p12 : Prop := (((k + r1 + r2 + r3) % 2) = 0)
  let p13 : Prop := ((k + r1 + r2 + (-1 * r3)) ≤ -2)
  let p14 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p15 : Prop := (((2 * k) + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((k + r1 + r2 + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((k + r1 + (-1 * r2)) ≤ -1)
  let p18 : Prop := (((3 * k) + (-1 * r3)) ≤ 0)
  let p19 : Prop := ((k + r1 + (-1 * r2)) ≤ 2)
  let p20 : Prop := ((k + (-1 * r2) + r3) ≤ 1)
  let p21 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p22 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p23 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p24 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p25 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p26 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p27 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p29 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p30 : Prop := (((2 * k) + (-1 * r2)) ≤ 2)
  let p31 : Prop := ((r1 + (-1 * r2) + r3) ≤ 1)
  let p32 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p33 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p34 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p35 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p36 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p37 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p38 : Prop := ((r1 + r2) ≥ -1)
  let p39 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p40 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p41 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p42 : Prop := ((r1 + r2) ≥ -3)
  let p43 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p45 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p46 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p47 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p48 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p49 : Prop := (r1 ≤ 0)
  let p50 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p51 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p52 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p53 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p54 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p55 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p56 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p57 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p58 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p59 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p60 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p61 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p62 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p63 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p64 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p65 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p66 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p67 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p68 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 2)
  let p69 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p70 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p71 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -1)
  let p72 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p73 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p74 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p75 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p76 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p77 : Prop := (r0 ≤ 1)
  let p78 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p79 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p80 : Prop := (r2 ≤ 2)
  let p81 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p82 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p83 : Prop := (((2 * k) + (-1 * r2)) ≤ 1)
  let p84 : Prop := (((2 * k) + (-1 * r2)) ≤ 0)
  let p85 : Prop := (r2 ≤ 1)
  let p86 : Prop := (r2 ≤ 0)
  let p87 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p88 : Prop := ((k + r2 + (-1 * r3)) ≤ 0)
  let p89 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let b90 : Prop := ((¬p4) ∨ (¬p5))
  let b91 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b90))
  let b92 : Prop := ((¬p8) ∨ (¬p9))
  let b93 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b92))
  let b94 : Prop := ((p1) ∧ (b91) ∨ ¬(p1) ∧ (b93))
  let b95 : Prop := ((p14) ∧ (¬p15))
  let b96 : Prop := ((p13) ∧ (b95))
  let b97 : Prop := ((p17) ∧ (¬p18))
  let b98 : Prop := ((p14) ∧ (b97))
  let b99 : Prop := ((p19) ∧ (¬p20) ∨ ¬(p19) ∧ (¬p21))
  let b100 : Prop := ((¬p18) ∧ (b99))
  let b101 : Prop := ((p16) ∧ (b98) ∨ ¬(p16) ∧ (b100))
  let b102 : Prop := ((p12) ∧ (b96) ∨ ¬(p12) ∧ (b101))
  let b103 : Prop := ((p11) ∧ (b102))
  let b104 : Prop := ((p14) ∧ (¬p26))
  let b105 : Prop := ((p25) ∧ (b104))
  let b106 : Prop := ((p28) ∧ (¬p29))
  let b107 : Prop := ((p14) ∧ (b106))
  let b108 : Prop := ((p30) ∧ (¬p31) ∨ ¬(p30) ∧ (¬p21))
  let b109 : Prop := ((¬p29) ∧ (b108))
  let b110 : Prop := ((p27) ∧ (b107) ∨ ¬(p27) ∧ (b109))
  let b111 : Prop := ((p24) ∧ (b105) ∨ ¬(p24) ∧ (b110))
  let b112 : Prop := ((p23) ∧ (b111))
  let b113 : Prop := ((p22) ∧ (b112))
  let b114 : Prop := ((¬p37) ∧ (¬p38))
  let b115 : Prop := ((p14) ∧ (b114))
  let b116 : Prop := ((p39) ∧ (¬p40))
  let b117 : Prop := ((p36) ∧ (b115) ∨ ¬(p36) ∧ (b116))
  let b118 : Prop := ((p43) ∧ (¬p44))
  let b119 : Prop := ((p42) ∧ (b118))
  let b120 : Prop := ((p41) ∧ (b119))
  let b121 : Prop := ((p35) ∧ (b117) ∨ ¬(p35) ∧ (b120))
  let b122 : Prop := ((¬p45) ∧ (¬p29))
  let b123 : Prop := ((p34) ∧ (b121) ∨ ¬(p34) ∧ (b122))
  let b124 : Prop := ((p33) ∧ (b123))
  let b125 : Prop := ((p32) ∧ (b124))
  let b126 : Prop := ((¬p48) ∧ (¬p49))
  let b127 : Prop := ((p47) ∧ (b126))
  let b128 : Prop := ((p46) ∧ (b127))
  let b129 : Prop := ((b125) ∨ (b128))
  let b130 : Prop := ((b113) ∨ (b129))
  let b131 : Prop := ((b103) ∨ (b130))
  let b132 : Prop := ((¬p52) ∨ (¬p2))
  let b133 : Prop := ((p5) ∧ (¬p51) ∨ ¬(p5) ∧ (b132))
  let b134 : Prop := ((¬p54) ∨ (p55))
  let b135 : Prop := ((p53) ∧ (b134))
  let b136 : Prop := ((¬p58) ∨ (p59))
  let b137 : Prop := ((p57) ∧ (b136))
  let b138 : Prop := ((p56) ∧ (b137))
  let b139 : Prop := ((p64) ∧ (p65))
  let b140 : Prop := ((p62) ∧ (p63) ∨ ¬(p62) ∧ (b139))
  let b141 : Prop := ((¬p61) ∨ (b140))
  let b142 : Prop := ((p60) ∧ (b141))
  let b143 : Prop := ((¬p69) ∨ (¬p4))
  let b144 : Prop := ((p2) ∧ (¬p68) ∨ ¬(p2) ∧ (b143))
  let b145 : Prop := ((¬p72) ∨ (¬p73))
  let b146 : Prop := ((p70) ∧ (¬p71) ∨ ¬(p70) ∧ (b145))
  let b147 : Prop := ((p67) ∧ (b144) ∨ ¬(p67) ∧ (b146))
  let b148 : Prop := ((p66) ∧ (b147))
  let b149 : Prop := ((¬p75) ∧ (¬p76))
  let b150 : Prop := ((p74) ∧ (b149))
  let b151 : Prop := ((p78) ∧ (b104))
  let b152 : Prop := ((p79) ∧ (¬p29))
  let b153 : Prop := ((p14) ∧ (b152))
  let b154 : Prop := ((p80) ∧ (¬p81) ∨ ¬(p80) ∧ (¬p82))
  let b155 : Prop := ((¬p29) ∧ (b154))
  let b156 : Prop := ((p45) ∧ (b153) ∨ ¬(p45) ∧ (b155))
  let b157 : Prop := ((p34) ∧ (b151) ∨ ¬(p34) ∧ (b156))
  let b158 : Prop := ((p33) ∧ (b157))
  let b159 : Prop := ((p47) ∧ (¬p48))
  let b160 : Prop := ((p46) ∧ (b159))
  let b161 : Prop := ((b158) ∨ (b160))
  let b162 : Prop := ((p77) ∧ (b161))
  let b163 : Prop := ((p83) ∧ (¬p84))
  let b164 : Prop := ((¬p25) ∧ (¬p29))
  let b165 : Prop := ((p24) ∧ (b163) ∨ ¬(p24) ∧ (b164))
  let b166 : Prop := ((p23) ∧ (b165))
  let b167 : Prop := ((p85) ∧ (¬p86))
  let b168 : Prop := ((¬p78) ∧ (¬p29))
  let b169 : Prop := ((p34) ∧ (b167) ∨ ¬(p34) ∧ (b168))
  let b170 : Prop := ((p33) ∧ (b169))
  let b171 : Prop := ((p32) ∧ (b170))
  let b172 : Prop := ((p87) ∧ (¬p88))
  let b173 : Prop := ((¬p89) ∧ (¬p49))
  let b174 : Prop := ((p48) ∧ (b172) ∨ ¬(p48) ∧ (b173))
  let b175 : Prop := ((p46) ∧ (b174))
  let b176 : Prop := ((b171) ∨ (b175))
  let b177 : Prop := ((b166) ∨ (b176))
  let b178 : Prop := ((p77) ∧ (b177))
  let b179 : Prop := ((b162) ∨ (b178))
  let b180 : Prop := ((b150) ∨ (b179))
  let b181 : Prop := ((b148) ∨ (b180))
  let b182 : Prop := ((b142) ∨ (b181))
  let b183 : Prop := ((b138) ∨ (b182))
  let b184 : Prop := ((b135) ∨ (b183))
  let b185 : Prop := ((b133) ∨ (b184))
  let b186 : Prop := ((p50) ∨ (b185))
  let b187 : Prop := ((p10) ∧ (¬b131) ∨ ¬(p10) ∧ (b186))
  let b188 : Prop := ((¬b94) ∨ (b187))
  simp only [ite_prop_iff_or]
  change b188
  apply Classical.byContradiction
  intro bad
  have c3 : b90 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b91 → False := gateRule1 p2 p3 b90
  have c7 : ¬p2 → ¬b90 → b91 → False := gateRule2 p2 p3 b90
  have c10 : b92 → p8 → p9 → False := gateRule0 p8 p9
  have c12 : p6 → p7 → b93 → False := gateRule1 p6 p7 b92
  have c14 : ¬p6 → ¬b92 → b93 → False := gateRule2 p6 p7 b92
  have c16 : p1 → ¬b91 → b94 → False := gateRule3 p1 b91 b93
  have c18 : ¬p1 → ¬b93 → b94 → False := gateRule4 p1 b91 b93
  have c46 : b103 → ¬p11 → False := gateRule5 p11 b102
  have c55 : b106 → ¬p28 → False := gateRule6 p28 p29
  have c59 : b107 → ¬b106 → False := gateRule7 p14 b106
  have c65 : b109 → p29 → False := gateRule8 p29 b108
  have c69 : p27 → ¬b107 → b110 → False := gateRule3 p27 b107 b109
  have c71 : ¬p27 → ¬b109 → b110 → False := gateRule4 p27 b107 b109
  have c75 : ¬p24 → ¬b110 → b111 → False := gateRule4 p24 b105 b110
  have c76 : b112 → ¬p23 → False := gateRule5 p23 b111
  have c77 : b112 → ¬b111 → False := gateRule7 p23 b111
  have c80 : b113 → ¬b112 → False := gateRule7 p22 b112
  have c101 : b120 → ¬p41 → False := gateRule5 p41 b119
  have c107 : ¬p35 → ¬b120 → b121 → False := gateRule4 p35 b117 b120
  have c109 : b122 → p29 → False := gateRule9 p45 p29
  have c112 : p34 → ¬b121 → b123 → False := gateRule3 p34 b121 b122
  have c114 : ¬p34 → ¬b122 → b123 → False := gateRule4 p34 b121 b122
  have c115 : b124 → ¬p33 → False := gateRule5 p33 b123
  have c116 : b124 → ¬b123 → False := gateRule7 p33 b123
  have c119 : b125 → ¬b124 → False := gateRule7 p32 b124
  have c122 : b126 → p49 → False := gateRule9 p48 p49
  have c124 : b127 → ¬p47 → False := gateRule5 p47 b126
  have c125 : b127 → ¬b126 → False := gateRule7 p47 b126
  have c128 : b128 → ¬b127 → False := gateRule7 p46 b127
  have c132 : b129 → ¬b125 → ¬b128 → False := gateRule10 b125 b128
  have c135 : b130 → ¬b113 → ¬b129 → False := gateRule10 b113 b129
  have c138 : b131 → ¬b103 → ¬b130 → False := gateRule10 b103 b130
  have c139 : ¬b132 → ¬p52 → False := gateRule11 p52 p2
  have c140 : ¬b132 → ¬p2 → False := gateRule12 p52 p2
  have c144 : ¬p5 → b132 → ¬b133 → False := gateRule13 p5 p51 b132
  have c146 : ¬b134 → ¬p54 → False := gateRule14 p54 p55
  have c151 : ¬b135 → p53 → b134 → False := gateRule15 p53 b134
  have c152 : ¬b136 → ¬p58 → False := gateRule14 p58 p59
  have c157 : ¬b137 → p57 → b136 → False := gateRule15 p57 b136
  have c160 : ¬b138 → p56 → b137 → False := gateRule15 p56 b137
  have c168 : ¬b141 → ¬p61 → False := gateRule14 p61 b140
  have c173 : ¬b142 → p60 → b141 → False := gateRule15 p60 b141
  have c175 : ¬b143 → ¬p4 → False := gateRule12 p69 p4
  have c179 : ¬p2 → b143 → ¬b144 → False := gateRule13 p2 p68 b143
  have c181 : ¬b145 → ¬p72 → False := gateRule11 p72 p73
  have c186 : ¬p70 → b145 → ¬b146 → False := gateRule13 p70 p71 b145
  have c188 : p67 → b144 → ¬b147 → False := gateRule16 p67 b144 b146
  have c190 : ¬p67 → b146 → ¬b147 → False := gateRule17 p67 b144 b146
  have c194 : ¬b148 → p66 → b147 → False := gateRule15 p66 b147
  have c297 : ¬b181 → b148 → False := gateRule18 b148 b180
  have c300 : ¬b182 → b142 → False := gateRule18 b142 b181
  have c301 : ¬b182 → b181 → False := gateRule19 b142 b181
  have c303 : ¬b183 → b138 → False := gateRule18 b138 b182
  have c304 : ¬b183 → b182 → False := gateRule19 b138 b182
  have c306 : ¬b184 → b135 → False := gateRule18 b135 b183
  have c307 : ¬b184 → b183 → False := gateRule19 b135 b183
  have c309 : ¬b185 → b133 → False := gateRule18 b133 b184
  have c310 : ¬b185 → b184 → False := gateRule19 b133 b184
  have c313 : ¬b186 → b185 → False := gateRule19 p50 b185
  have c315 : p10 → ¬b131 → ¬b187 → False := gateRule20 p10 b131 b186
  have c317 : ¬p10 → b186 → ¬b187 → False := gateRule13 p10 b131 b186
  have c319 : ¬b188 → ¬b94 → False := gateRule14 b94 b187
  have c320 : ¬b188 → b187 → False := gateRule21 b94 b187
  have c322 : b188 → False := bad
  have c323 : ¬p60 → ¬p56 → False := ar2_0_323 k r0 r1 r2 r3 dom
  have c326 : ¬p3 → p52 → False := ar2_0_326 k r0 r1 r2 r3 dom
  have c327 : p72 → ¬p1 → False := ar2_0_327 k r0 r1 r2 r3 dom
  have c328 : ¬p6 → p70 → False := ar2_0_328 k r0 r1 r2 r3 dom
  have c329 : ¬p1 → p67 → False := ar2_0_329 k r0 r1 r2 r3 dom
  have c334 : ¬p7 → p52 → False := ar2_0_334 k r0 r1 r2 r3 dom
  have c335 : p5 → ¬p7 → False := ar2_0_335 k r0 r1 r2 r3 dom
  have c336 : ¬p2 → p1 → ¬p66 → False := ar2_0_336 k r0 r1 r2 r3 dom
  have c337 : ¬p2 → p70 → ¬p67 → False := ar2_0_337 k r0 r1 r2 r3 dom
  have c342 : p72 → ¬p4 → ¬p67 → False := ar2_0_342 k r0 r1 r2 r3 dom
  have c344 : p5 → ¬p3 → False := ar2_0_344 k r0 r1 r2 r3 dom
  have c345 : p10 → p2 → False := ar2_0_345 k r0 r1 r2 r3 dom
  have c347 : p11 → False := ar2_0_347 k r0 r1 r2 r3 dom
  have c348 : ¬p29 → ¬p5 → p10 → p33 → False := ar2_0_348 k r0 r1 r2 r3 dom
  have c349 : p28 → False := ar2_0_349 k r0 r1 r2 r3 dom
  have c350 : ¬p29 → ¬p5 → p23 → p10 → False := ar2_0_350 k r0 r1 r2 r3 dom
  have c351 : ¬p5 → ¬p49 → p10 → False := ar2_0_351 k r0 r1 r2 r3 dom
  have c352 : p24 → p10 → False := ar2_0_352 k r0 r1 r2 r3 dom
  have c353 : p41 → False := ar2_0_353 k r0 r1 r2 r3 dom
  have c354 : p35 → False := ar2_0_354 k r0 r1 r2 r3 dom
  have c355 : ¬p4 → p1 → p10 → False := ar2_0_355 k r0 r1 r2 r3 dom
  have c356 : ¬p8 → p47 → False := ar2_0_356 k r0 r1 r2 r3 dom
  have c357 : ¬p49 → p47 → ¬p9 → False := ar2_0_357 k r0 r1 r2 r3 dom
  have c359 : ¬p1 → p23 → False := ar2_0_359 k r0 r1 r2 r3 dom
  have c360 : ¬p29 → p33 → ¬p9 → False := ar2_0_360 k r0 r1 r2 r3 dom
  have c361 : ¬p8 → p10 → p33 → False := ar2_0_361 k r0 r1 r2 r3 dom
  have c362 : ¬p6 → p61 → ¬p66 → False := ar2_0_362 k r0 r1 r2 r3 dom
  have c363 : ¬p6 → p54 → ¬p66 → False := ar2_0_363 k r0 r1 r2 r3 dom
  have c364 : p58 → ¬p6 → ¬p66 → False := ar2_0_364 k r0 r1 r2 r3 dom
  have c365 : ¬p53 → ¬p57 → False := ar2_0_365 k r0 r1 r2 r3 dom
  have c366 : ¬b94 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c322 hh
    exact c319 w0 h0
  have c367 : b187 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c322 hh
    exact c320 w0 h0
  have c368 : b103 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c347 hh
    exact c46 h0 w0
  have c369 : b106 → False := by
    intro h0
    have w0 : ¬p28 := fun hh => c349 hh
    exact c55 h0 w0
  have c370 : b107 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c369 hh
    exact c59 h0 w0
  have c371 : b120 → False := by
    intro h0
    have w0 : ¬p41 := fun hh => c353 hh
    exact c101 h0 w0
  have c372 : b121 → False := by
    intro h0
    have w0 : ¬p35 := fun hh => c354 hh
    have w1 : ¬b120 := fun hh => c371 hh
    exact c107 w0 w1 h0
  have c373 : p1 → p5 → p10 → False := by
    intro h0 h1 h2
    have w0 : b94 := Classical.byContradiction (fun hh => c366 hh)
    have w1 : ¬p2 := fun hh => c345 h2 hh
    have w2 : b91 := Classical.byContradiction (fun hh => c16 h0 hh w0)
    have w3 : p4 := Classical.byContradiction (fun hh => c355 hh h0 h2)
    have w4 : b90 := Classical.byContradiction (fun hh => c7 w1 hh w2)
    exact c3 w4 w3 h1
  have c375 : p47 → b92 → ¬p49 → False := by
    intro h0 h1 h2
    have w0 : p8 := Classical.byContradiction (fun hh => c356 hh h0)
    have w1 : p9 := Classical.byContradiction (fun hh => c357 h2 h0 hh)
    exact c10 h1 w0 w1
  have c376 : ¬p49 → p10 → False := by
    intro h0 h1
    have w0 : ¬b187 := fun hh => c367 hh
    have w1 : ¬b103 := fun hh => c368 hh
    have w2 : b94 := Classical.byContradiction (fun hh => c366 hh)
    have w3 : ¬b121 := fun hh => c372 hh
    have w4 : b131 := Classical.byContradiction (fun hh => c315 h1 hh w0)
    have w5 : b130 := Classical.byContradiction (fun hh => c138 w4 w1 hh)
    have w6 : p5 := Classical.byContradiction (fun hh => c351 hh h0 h1)
    have w7 : p7 := Classical.byContradiction (fun hh => c335 w6 hh)
    have w8 : ¬p1 := fun hh => c373 hh w6 h1
    have w9 : b93 := Classical.byContradiction (fun hh => c18 w8 hh w2)
    have w10 : ¬p23 := fun hh => c359 w8 hh
    have w11 : ¬p6 := fun hh => c12 hh w7 w9
    have w12 : b92 := Classical.byContradiction (fun hh => c14 w11 hh w9)
    have w13 : ¬b112 := fun hh => c76 hh w10
    have w14 : ¬b113 := fun hh => c80 hh w13
    have w15 : b129 := Classical.byContradiction (fun hh => c135 w5 w14 hh)
    have w16 : ¬p47 := fun hh => c375 hh w12 h0
    have w17 : ¬b127 := fun hh => c124 hh w16
    have w18 : ¬b128 := fun hh => c128 hh w17
    have w19 : b125 := Classical.byContradiction (fun hh => c132 w15 hh w18)
    have w20 : b124 := Classical.byContradiction (fun hh => c119 w19 hh)
    have w21 : p33 := Classical.byContradiction (fun hh => c115 w20 hh)
    have w22 : b123 := Classical.byContradiction (fun hh => c116 w20 hh)
    have w23 : p8 := Classical.byContradiction (fun hh => c361 hh h1 w21)
    have w24 : ¬p34 := fun hh => c112 hh w3 w22
    have w25 : ¬p9 := fun hh => c10 w12 w23 hh
    have w26 : b122 := Classical.byContradiction (fun hh => c114 w24 hh w22)
    have w27 : p29 := Classical.byContradiction (fun hh => c360 hh w21 w25)
    exact c109 w26 w27
  have c377 : b124 → ¬p9 → False := by
    intro h0 h1
    have w0 : ¬b121 := fun hh => c372 hh
    have w1 : p33 := Classical.byContradiction (fun hh => c115 h0 hh)
    have w2 : b123 := Classical.byContradiction (fun hh => c116 h0 hh)
    have w3 : p29 := Classical.byContradiction (fun hh => c360 hh w1 h1)
    have w4 : ¬p34 := fun hh => c112 hh w0 w2
    have w5 : ¬b122 := fun hh => c109 hh w3
    exact c114 w4 w5 w2
  have c378 : b112 → p10 → False := by
    intro h0 h1
    have w0 : ¬b107 := fun hh => c370 hh
    have w1 : ¬p24 := fun hh => c352 hh h1
    have w2 : p23 := Classical.byContradiction (fun hh => c76 h0 hh)
    have w3 : b111 := Classical.byContradiction (fun hh => c77 h0 hh)
    have w4 : p1 := Classical.byContradiction (fun hh => c359 hh w2)
    have w5 : b110 := Classical.byContradiction (fun hh => c75 w1 hh w3)
    have w6 : ¬p5 := fun hh => c373 w4 hh h1
    have w7 : ¬p27 := fun hh => c69 hh w0 w5
    have w8 : p29 := Classical.byContradiction (fun hh => c350 hh w6 w2 h1)
    have w9 : b109 := Classical.byContradiction (fun hh => c71 w7 hh w5)
    exact c65 w9 w8
  have c379 : p10 → False := by
    intro h0
    have w0 : ¬b187 := fun hh => c367 hh
    have w1 : ¬b103 := fun hh => c368 hh
    have w2 : ¬b121 := fun hh => c372 hh
    have w3 : b94 := Classical.byContradiction (fun hh => c366 hh)
    have w4 : b131 := Classical.byContradiction (fun hh => c315 h0 hh w0)
    have w5 : b130 := Classical.byContradiction (fun hh => c138 w4 w1 hh)
    have w6 : p49 := Classical.byContradiction (fun hh => c376 hh h0)
    have w7 : ¬b126 := fun hh => c122 hh w6
    have w8 : ¬b127 := fun hh => c125 hh w7
    have w9 : ¬b128 := fun hh => c128 hh w8
    have w10 : ¬b112 := fun hh => c378 hh h0
    have w11 : ¬b113 := fun hh => c80 hh w10
    have w12 : b129 := Classical.byContradiction (fun hh => c135 w5 w11 hh)
    have w13 : b125 := Classical.byContradiction (fun hh => c132 w12 hh w9)
    have w14 : b124 := Classical.byContradiction (fun hh => c119 w13 hh)
    have w15 : p33 := Classical.byContradiction (fun hh => c115 w14 hh)
    have w16 : b123 := Classical.byContradiction (fun hh => c116 w14 hh)
    have w17 : p9 := Classical.byContradiction (fun hh => c377 w14 hh)
    have w18 : p8 := Classical.byContradiction (fun hh => c361 hh h0 w15)
    have w19 : ¬p34 := fun hh => c112 hh w2 w16
    have w20 : ¬b92 := fun hh => c10 hh w18 w17
    have w21 : b122 := Classical.byContradiction (fun hh => c114 w19 hh w16)
    have w22 : ¬p29 := fun hh => c109 w21 hh
    have w23 : p5 := Classical.byContradiction (fun hh => c348 w22 hh h0 w15)
    have w24 : p7 := Classical.byContradiction (fun hh => c335 w23 hh)
    have w25 : ¬p1 := fun hh => c373 hh w23 h0
    have w26 : b93 := Classical.byContradiction (fun hh => c18 w25 hh w3)
    have w27 : p6 := Classical.byContradiction (fun hh => c14 hh w20 w26)
    exact c12 w27 w24 w26
  have c380 : b186 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c379 hh
    have w1 : ¬b187 := fun hh => c367 hh
    exact c317 w0 h0 w1
  have c382 : b185 → False := by
    intro h0
    have w0 : ¬b186 := fun hh => c380 hh
    exact c313 w0 h0
  have c383 : b133 → False := by
    intro h0
    have w0 : ¬b185 := fun hh => c382 hh
    exact c309 w0 h0
  have c384 : b184 → False := by
    intro h0
    have w0 : ¬b185 := fun hh => c382 hh
    exact c310 w0 h0
  have c385 : b135 → False := by
    intro h0
    have w0 : ¬b184 := fun hh => c384 hh
    exact c306 w0 h0
  have c386 : b183 → False := by
    intro h0
    have w0 : ¬b184 := fun hh => c384 hh
    exact c307 w0 h0
  have c387 : b138 → False := by
    intro h0
    have w0 : ¬b183 := fun hh => c386 hh
    exact c303 w0 h0
  have c388 : b182 → False := by
    intro h0
    have w0 : ¬b183 := fun hh => c386 hh
    exact c304 w0 h0
  have c389 : b142 → False := by
    intro h0
    have w0 : ¬b182 := fun hh => c388 hh
    exact c300 w0 h0
  have c390 : b181 → False := by
    intro h0
    have w0 : ¬b182 := fun hh => c388 hh
    exact c301 w0 h0
  have c391 : b148 → False := by
    intro h0
    have w0 : ¬b181 := fun hh => c390 hh
    exact c297 w0 h0
  have c397 : ¬p66 → ¬p6 → False := by
    intro h0 h1
    have w0 : ¬b138 := fun hh => c387 hh
    have w1 : ¬b135 := fun hh => c385 hh
    have w2 : ¬b142 := fun hh => c389 hh
    have w3 : ¬p61 := fun hh => c362 h1 hh h0
    have w4 : ¬p58 := fun hh => c364 hh h1 h0
    have w5 : ¬p54 := fun hh => c363 h1 hh h0
    have w6 : b141 := Classical.byContradiction (fun hh => c168 hh w3)
    have w7 : b136 := Classical.byContradiction (fun hh => c152 hh w4)
    have w8 : b134 := Classical.byContradiction (fun hh => c146 hh w5)
    have w9 : ¬p60 := fun hh => c173 w2 hh w6
    have w10 : ¬p53 := fun hh => c151 w1 hh w8
    have w11 : p56 := Classical.byContradiction (fun hh => c323 w9 hh)
    have w12 : p57 := Classical.byContradiction (fun hh => c365 w10 hh)
    have w13 : ¬b137 := fun hh => c160 w0 w11 hh
    exact c157 w13 w12 w7
  have c398 : ¬p1 → p7 → False := by
    intro h0 h1
    have w0 : b94 := Classical.byContradiction (fun hh => c366 hh)
    have w1 : ¬b148 := fun hh => c391 hh
    have w2 : b93 := Classical.byContradiction (fun hh => c18 h0 hh w0)
    have w3 : ¬p72 := fun hh => c327 hh h0
    have w4 : ¬p67 := fun hh => c329 h0 hh
    have w5 : ¬p6 := fun hh => c12 hh h1 w2
    have w6 : b145 := Classical.byContradiction (fun hh => c181 hh w3)
    have w7 : ¬p70 := fun hh => c328 w5 hh
    have w8 : b146 := Classical.byContradiction (fun hh => c186 w7 w6 hh)
    have w9 : b147 := Classical.byContradiction (fun hh => c190 w4 w8 hh)
    have w10 : ¬p66 := fun hh => c194 w1 hh w9
    exact c397 w10 w5
  have c399 : p5 → False := by
    intro h0
    have w0 : b94 := Classical.byContradiction (fun hh => c366 hh)
    have w1 : ¬b148 := fun hh => c391 hh
    have w2 : p7 := Classical.byContradiction (fun hh => c335 h0 hh)
    have w3 : p3 := Classical.byContradiction (fun hh => c344 h0 hh)
    have w4 : p1 := Classical.byContradiction (fun hh => c398 hh w2)
    have w5 : b91 := Classical.byContradiction (fun hh => c16 w4 hh w0)
    have w6 : ¬p2 := fun hh => c5 hh w3 w5
    have w7 : p66 := Classical.byContradiction (fun hh => c336 w6 w4 hh)
    have w8 : b90 := Classical.byContradiction (fun hh => c7 w6 hh w5)
    have w9 : ¬b147 := fun hh => c194 w1 w7 hh
    have w10 : ¬p4 := fun hh => c3 w8 hh h0
    have w11 : b143 := Classical.byContradiction (fun hh => c175 hh w10)
    have w12 : b144 := Classical.byContradiction (fun hh => c179 w6 w11 hh)
    have w13 : ¬p67 := fun hh => c188 hh w12 w9
    have w14 : ¬p72 := fun hh => c342 hh w10 w13
    have w15 : ¬p70 := fun hh => c337 w6 hh w13
    have w16 : ¬b146 := fun hh => c190 w13 hh w9
    have w17 : b145 := Classical.byContradiction (fun hh => c181 hh w14)
    exact c186 w15 w17 w16
  have c401 : b132 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c399 hh
    have w1 : ¬b133 := fun hh => c383 hh
    exact c144 w0 h0 w1
  have c402 : ¬p52 → False := by
    intro h0
    have w0 : ¬b132 := fun hh => c401 hh
    exact c139 w0 h0
  have c403 : ¬p2 → False := by
    intro h0
    have w0 : ¬b132 := fun hh => c401 hh
    exact c140 w0 h0
  have c404 : ¬p3 → False := by
    intro h0
    have w0 : p52 := Classical.byContradiction (fun hh => c402 hh)
    exact c326 h0 w0
  have c405 : ¬p7 → False := by
    intro h0
    have w0 : p52 := Classical.byContradiction (fun hh => c402 hh)
    exact c334 h0 w0
  have c408 : b91 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c403 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c404 hh)
    exact c5 w0 w1 h0
  have c409 : ¬p1 → False := by
    intro h0
    have w0 : p7 := Classical.byContradiction (fun hh => c405 hh)
    exact c398 h0 w0
  have c412 : False := by
    have w0 : p1 := Classical.byContradiction (fun hh => c409 hh)
    have w1 : ¬b91 := fun hh => c408 hh
    have w2 : b94 := Classical.byContradiction (fun hh => c366 hh)
    exact c16 w0 w1 w2
  exact c412

private theorem ar2_1_543 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_1_553 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_1_556 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_1_557 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -4) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_1_558 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_1_559 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_1_564 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar2_1_565 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + k + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_1_566 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r2)) ≤ 0) → ¬((k + (2 * r0) + (-1 * r3)) ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar2_1_567 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_1_568 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ¬((k + (2 * r0) + (-1 * r3)) ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar2_1_569 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_1_570 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + k + r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_1_572 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(r1 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
theorem u2_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r1 ≤ 0) then (¬((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then (((r0 + k + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + k + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + k + (-1 * r2)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r0 + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r0)) ≤ 1))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -2)) ∧ (¬((r0 + r2) ≥ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r0 + r2) ≥ -3) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9) then (((2 * r1) + r3 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r2)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 0)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -4)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0) then (¬((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ 2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r3)) ≤ -2) then (¬(((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ -1)) else ((¬((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 2))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1))) else (if ((r1 + k + r2 + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r1 + (-1 * r2) + r3) ≤ 2)) else (¬((k + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 1))) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r0 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + k + r2 + r3) % 2) = 0)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1)))) else (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r1 ≤ 0)
  let p11 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p12 : Prop := (((r0 + k + r2 + r3) % 2) = 0)
  let p13 : Prop := ((r0 + k + r2 + (-1 * r3)) ≤ -2)
  let p14 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p15 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((r0 + k + r2 + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((r0 + k + (-1 * r2)) ≤ -1)
  let p18 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p19 : Prop := (((2 * k) + (-1 * r2)) ≤ 2)
  let p20 : Prop := ((r0 + (-1 * r2) + r3) ≤ 1)
  let p21 : Prop := ((k + (-1 * r0)) ≤ 1)
  let p22 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p23 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p24 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p25 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p26 : Prop := ((r0 + r2 + (-1 * k)) ≤ -2)
  let p27 : Prop := ((r0 + r2) ≥ -1)
  let p28 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p29 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 0)
  let p30 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p31 : Prop := ((r0 + r2) ≥ -3)
  let p32 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p33 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p34 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p35 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p36 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p37 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p38 : Prop := (r0 ≤ 0)
  let p39 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p40 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p41 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p42 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p43 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p44 : Prop := ((r0 + (-1 * r3)) ≤ -1)
  let p45 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p46 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p47 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let p48 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p49 : Prop := ((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)
  let p50 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9)
  let p51 : Prop := (((2 * r1) + r3 + (-1 * r0)) ≤ 3)
  let p52 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 4)
  let p53 : Prop := (((2 * r1) + (-1 * r0)) ≤ 0)
  let p54 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 0)
  let p55 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p56 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -4)
  let p57 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)
  let p58 : Prop := ((r0 + (-1 * r2)) ≤ -1)
  let p59 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p60 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)
  let p61 : Prop := ((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ 2)
  let p62 : Prop := ((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p63 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p64 : Prop := (((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ -1)
  let p65 : Prop := ((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p66 : Prop := ((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p67 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p68 : Prop := ((k + (-1 * r1) + r2 + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p69 : Prop := ((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 2)
  let p70 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p71 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p72 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p73 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 1)
  let p74 : Prop := ((r1 + k + (-1 * r2)) ≤ 0)
  let p75 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p76 : Prop := ((r1 + (-1 * r2) + r3) ≤ 2)
  let p77 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p78 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p79 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p80 : Prop := ((r1 + r2) ≥ 0)
  let p81 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 2)
  let p82 : Prop := ((r1 + r2) ≥ -2)
  let p83 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p84 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p85 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p86 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p87 : Prop := (r1 ≤ 1)
  let p88 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p89 : Prop := (((2 * k) + (-1 * r2)) ≤ 1)
  let p90 : Prop := (((2 * k) + (-1 * r2)) ≤ 0)
  let p91 : Prop := (r2 ≤ 1)
  let p92 : Prop := (r2 ≤ 0)
  let p93 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p94 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p95 : Prop := ((k + r2 + (-1 * r3)) ≤ 0)
  let p96 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p97 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p98 : Prop := (r2 ≤ 2)
  let p99 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p100 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p101 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p102 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p103 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p104 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p105 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p106 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p107 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p108 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p109 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p110 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p111 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p112 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p113 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p114 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p115 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let b116 : Prop := ((¬p4) ∨ (¬p5))
  let b117 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b116))
  let b118 : Prop := ((¬p8) ∨ (¬p9))
  let b119 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b118))
  let b120 : Prop := ((p1) ∧ (b117) ∨ ¬(p1) ∧ (b119))
  let b121 : Prop := ((p14) ∧ (¬p15))
  let b122 : Prop := ((p13) ∧ (b121))
  let b123 : Prop := ((p17) ∧ (¬p18))
  let b124 : Prop := ((p14) ∧ (b123))
  let b125 : Prop := ((p19) ∧ (¬p20) ∨ ¬(p19) ∧ (¬p21))
  let b126 : Prop := ((¬p18) ∧ (b125))
  let b127 : Prop := ((p16) ∧ (b124) ∨ ¬(p16) ∧ (b126))
  let b128 : Prop := ((p12) ∧ (b122) ∨ ¬(p12) ∧ (b127))
  let b129 : Prop := ((p11) ∧ (b128))
  let b130 : Prop := ((¬p26) ∧ (¬p27))
  let b131 : Prop := ((p14) ∧ (b130))
  let b132 : Prop := ((p28) ∧ (¬p29))
  let b133 : Prop := ((p6) ∧ (b131) ∨ ¬(p6) ∧ (b132))
  let b134 : Prop := ((p32) ∧ (¬p33))
  let b135 : Prop := ((p31) ∧ (b134))
  let b136 : Prop := ((p30) ∧ (b135))
  let b137 : Prop := ((p25) ∧ (b133) ∨ ¬(p25) ∧ (b136))
  let b138 : Prop := ((¬p34) ∧ (¬p18))
  let b139 : Prop := ((p24) ∧ (b137) ∨ ¬(p24) ∧ (b138))
  let b140 : Prop := ((p23) ∧ (b139))
  let b141 : Prop := ((p22) ∧ (b140))
  let b142 : Prop := ((¬p37) ∧ (¬p38))
  let b143 : Prop := ((p36) ∧ (b142))
  let b144 : Prop := ((p35) ∧ (b143))
  let b145 : Prop := ((b141) ∨ (b144))
  let b146 : Prop := ((b129) ∨ (b145))
  let b147 : Prop := ((p39) ∧ (p40))
  let b148 : Prop := ((p5) ∧ (b147))
  let b149 : Prop := ((¬p42) ∨ (p43))
  let b150 : Prop := ((p39) ∧ (b149))
  let b151 : Prop := ((p41) ∧ (b150))
  let b152 : Prop := ((¬p46) ∨ (p47))
  let b153 : Prop := ((p45) ∧ (b152))
  let b154 : Prop := ((p44) ∧ (b153))
  let b155 : Prop := ((p41) ∧ (b154))
  let b156 : Prop := ((p52) ∧ (p53))
  let b157 : Prop := ((p50) ∧ (p51) ∨ ¬(p50) ∧ (b156))
  let b158 : Prop := ((¬p49) ∨ (b157))
  let b159 : Prop := ((p48) ∧ (b158))
  let b160 : Prop := ((¬p4) ∨ (¬p55))
  let b161 : Prop := ((p2) ∧ (¬p54) ∨ ¬(p2) ∧ (b160))
  let b162 : Prop := ((¬p8) ∨ (¬p57))
  let b163 : Prop := ((p6) ∧ (¬p56) ∨ ¬(p6) ∧ (b162))
  let b164 : Prop := ((p1) ∧ (b161) ∨ ¬(p1) ∧ (b163))
  let b165 : Prop := ((p5) ∧ (b164))
  let b166 : Prop := ((¬p41) ∨ (¬p62))
  let b167 : Prop := ((p60) ∧ (¬p61) ∨ ¬(p60) ∧ (b166))
  let b168 : Prop := ((¬p65) ∨ (¬p66))
  let b169 : Prop := ((p63) ∧ (¬p64) ∨ ¬(p63) ∧ (b168))
  let b170 : Prop := ((p59) ∧ (b167) ∨ ¬(p59) ∧ (b169))
  let b171 : Prop := ((p58) ∧ (b170))
  let b172 : Prop := ((p41) ∧ (b171))
  let b173 : Prop := ((¬p68) ∧ (¬p69))
  let b174 : Prop := ((p67) ∧ (b173))
  let b175 : Prop := ((p14) ∧ (¬p72))
  let b176 : Prop := ((p71) ∧ (b175))
  let b177 : Prop := ((p74) ∧ (¬p75))
  let b178 : Prop := ((p14) ∧ (b177))
  let b179 : Prop := ((p19) ∧ (¬p76) ∨ ¬(p19) ∧ (¬p77))
  let b180 : Prop := ((¬p75) ∧ (b179))
  let b181 : Prop := ((p73) ∧ (b178) ∨ ¬(p73) ∧ (b180))
  let b182 : Prop := ((p70) ∧ (b176) ∨ ¬(p70) ∧ (b181))
  let b183 : Prop := ((p11) ∧ (b182))
  let b184 : Prop := ((¬p79) ∧ (¬p80))
  let b185 : Prop := ((p14) ∧ (b184))
  let b186 : Prop := ((p28) ∧ (¬p81))
  let b187 : Prop := ((p63) ∧ (b185) ∨ ¬(p63) ∧ (b186))
  let b188 : Prop := ((p83) ∧ (¬p33))
  let b189 : Prop := ((p82) ∧ (b188))
  let b190 : Prop := ((p30) ∧ (b189))
  let b191 : Prop := ((p25) ∧ (b187) ∨ ¬(p25) ∧ (b190))
  let b192 : Prop := ((¬p84) ∧ (¬p75))
  let b193 : Prop := ((p78) ∧ (b191) ∨ ¬(p78) ∧ (b192))
  let b194 : Prop := ((p23) ∧ (b193))
  let b195 : Prop := ((p22) ∧ (b194))
  let b196 : Prop := ((¬p86) ∧ (¬p87))
  let b197 : Prop := ((p85) ∧ (b196))
  let b198 : Prop := ((p35) ∧ (b197))
  let b199 : Prop := ((b195) ∨ (b198))
  let b200 : Prop := ((b183) ∨ (b199))
  let b201 : Prop := ((p41) ∧ (p88))
  let b202 : Prop := ((p38) ∧ (b200) ∨ ¬(p38) ∧ (b201))
  let b203 : Prop := ((p89) ∧ (¬p90))
  let b204 : Prop := ((¬p13) ∧ (¬p18))
  let b205 : Prop := ((p12) ∧ (b203) ∨ ¬(p12) ∧ (b204))
  let b206 : Prop := ((p11) ∧ (b205))
  let b207 : Prop := ((p91) ∧ (¬p92))
  let b208 : Prop := ((¬p93) ∧ (¬p18))
  let b209 : Prop := ((p24) ∧ (b207) ∨ ¬(p24) ∧ (b208))
  let b210 : Prop := ((p23) ∧ (b209))
  let b211 : Prop := ((p22) ∧ (b210))
  let b212 : Prop := ((p94) ∧ (¬p95))
  let b213 : Prop := ((¬p96) ∧ (¬p38))
  let b214 : Prop := ((p37) ∧ (b212) ∨ ¬(p37) ∧ (b213))
  let b215 : Prop := ((p35) ∧ (b214))
  let b216 : Prop := ((b211) ∨ (b215))
  let b217 : Prop := ((b206) ∨ (b216))
  let b218 : Prop := ((p87) ∧ (b217))
  let b219 : Prop := ((p93) ∧ (b121))
  let b220 : Prop := ((p97) ∧ (¬p18))
  let b221 : Prop := ((p14) ∧ (b220))
  let b222 : Prop := ((p98) ∧ (¬p99) ∨ ¬(p98) ∧ (¬p100))
  let b223 : Prop := ((¬p18) ∧ (b222))
  let b224 : Prop := ((p34) ∧ (b221) ∨ ¬(p34) ∧ (b223))
  let b225 : Prop := ((p24) ∧ (b219) ∨ ¬(p24) ∧ (b224))
  let b226 : Prop := ((p23) ∧ (b225))
  let b227 : Prop := ((p36) ∧ (¬p37))
  let b228 : Prop := ((p35) ∧ (b227))
  let b229 : Prop := ((b226) ∨ (b228))
  let b230 : Prop := ((¬p101) ∧ (¬p102))
  let b231 : Prop := ((p55) ∧ (b230))
  let b232 : Prop := ((p87) ∧ (b229) ∨ ¬(p87) ∧ (b231))
  let b233 : Prop := ((¬p75) ∧ (¬p19))
  let b234 : Prop := ((¬p71) ∧ (b233))
  let b235 : Prop := ((¬p70) ∧ (b234))
  let b236 : Prop := ((p11) ∧ (b235))
  let b237 : Prop := ((p86) ∧ (p103) ∨ ¬(p86) ∧ (¬p88))
  let b238 : Prop := ((p35) ∧ (b237))
  let b239 : Prop := ((¬p104) ∧ (¬p72))
  let b240 : Prop := ((¬p78) ∧ (b239))
  let b241 : Prop := ((p23) ∧ (b240))
  let b242 : Prop := ((p22) ∧ (b241))
  let b243 : Prop := ((b238) ∨ (b242))
  let b244 : Prop := ((b236) ∨ (b243))
  let b245 : Prop := ((¬p106) ∨ (¬p2))
  let b246 : Prop := ((p5) ∧ (¬p105) ∨ ¬(p5) ∧ (b245))
  let b247 : Prop := ((p38) ∧ (b244) ∨ ¬(p38) ∧ (b246))
  let b248 : Prop := ((¬p14) ∨ (¬p110))
  let b249 : Prop := ((¬p109) ∨ (b248))
  let b250 : Prop := ((p107) ∧ (p108) ∨ ¬(p107) ∧ (b249))
  let b251 : Prop := ((p71) ∧ (b250))
  let b252 : Prop := ((p111) ∧ (¬p14) ∨ ¬(p111) ∧ (¬p112))
  let b253 : Prop := ((¬p75) ∧ (b252))
  let b254 : Prop := ((p70) ∧ (b251) ∨ ¬(p70) ∧ (b253))
  let b255 : Prop := ((p11) ∧ (b254))
  let b256 : Prop := ((¬p14) ∨ (¬p114))
  let b257 : Prop := ((¬p79) ∨ (b256))
  let b258 : Prop := ((p107) ∧ (p113) ∨ ¬(p107) ∧ (b257))
  let b259 : Prop := ((p104) ∧ (b258))
  let b260 : Prop := ((p83) ∧ (¬p14) ∨ ¬(p83) ∧ (¬p115))
  let b261 : Prop := ((¬p75) ∧ (b260))
  let b262 : Prop := ((p78) ∧ (b259) ∨ ¬(p78) ∧ (b261))
  let b263 : Prop := ((p23) ∧ (b262))
  let b264 : Prop := ((p22) ∧ (b263))
  let b265 : Prop := ((p85) ∧ (¬p86))
  let b266 : Prop := ((p35) ∧ (b265))
  let b267 : Prop := ((b264) ∨ (b266))
  let b268 : Prop := ((b255) ∨ (b267))
  let b269 : Prop := ((p38) ∧ (b268))
  let b270 : Prop := ((b247) ∨ (b269))
  let b271 : Prop := ((b232) ∨ (b270))
  let b272 : Prop := ((b218) ∨ (b271))
  let b273 : Prop := ((b202) ∨ (b272))
  let b274 : Prop := ((b174) ∨ (b273))
  let b275 : Prop := ((b172) ∨ (b274))
  let b276 : Prop := ((b165) ∨ (b275))
  let b277 : Prop := ((b159) ∨ (b276))
  let b278 : Prop := ((b155) ∨ (b277))
  let b279 : Prop := ((b151) ∨ (b278))
  let b280 : Prop := ((b148) ∨ (b279))
  let b281 : Prop := ((p10) ∧ (¬b146) ∨ ¬(p10) ∧ (b280))
  let b282 : Prop := ((¬b120) ∨ (b281))
  simp only [ite_prop_iff_or]
  change b282
  apply Classical.byContradiction
  intro bad
  have c3 : b116 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b117 → False := gateRule1 p2 p3 b116
  have c7 : ¬p2 → ¬b116 → b117 → False := gateRule2 p2 p3 b116
  have c10 : b118 → p8 → p9 → False := gateRule0 p8 p9
  have c12 : p6 → p7 → b119 → False := gateRule1 p6 p7 b118
  have c14 : ¬p6 → ¬b118 → b119 → False := gateRule2 p6 p7 b118
  have c16 : p1 → ¬b117 → b120 → False := gateRule3 p1 b117 b119
  have c18 : ¬p1 → ¬b119 → b120 → False := gateRule4 p1 b117 b119
  have c22 : b122 → ¬p13 → False := gateRule5 p13 b121
  have c35 : b126 → p18 → False := gateRule8 p18 b125
  have c41 : ¬p16 → ¬b126 → b127 → False := gateRule4 p16 b124 b126
  have c43 : p12 → ¬b122 → b128 → False := gateRule3 p12 b122 b127
  have c45 : ¬p12 → ¬b127 → b128 → False := gateRule4 p12 b122 b127
  have c46 : b129 → ¬p11 → False := gateRule5 p11 b128
  have c47 : b129 → ¬b128 → False := gateRule7 p11 b128
  have c68 : b136 → ¬p30 → False := gateRule5 p30 b135
  have c74 : ¬p25 → ¬b136 → b137 → False := gateRule4 p25 b133 b136
  have c76 : b138 → p18 → False := gateRule9 p34 p18
  have c79 : p24 → ¬b137 → b139 → False := gateRule3 p24 b137 b138
  have c81 : ¬p24 → ¬b138 → b139 → False := gateRule4 p24 b137 b138
  have c82 : b140 → ¬p23 → False := gateRule5 p23 b139
  have c83 : b140 → ¬b139 → False := gateRule7 p23 b139
  have c86 : b141 → ¬b140 → False := gateRule7 p22 b140
  have c89 : b142 → p38 → False := gateRule9 p37 p38
  have c92 : b143 → ¬b142 → False := gateRule7 p36 b142
  have c95 : b144 → ¬b143 → False := gateRule7 p35 b143
  have c99 : b145 → ¬b141 → ¬b144 → False := gateRule10 b141 b144
  have c102 : b146 → ¬b129 → ¬b145 → False := gateRule10 b129 b145
  have c143 : ¬b160 → ¬p4 → False := gateRule11 p4 p55
  have c148 : ¬p2 → b160 → ¬b161 → False := gateRule13 p2 p54 b160
  have c150 : ¬b162 → ¬p8 → False := gateRule11 p8 p57
  have c151 : ¬b162 → ¬p57 → False := gateRule12 p8 p57
  have c153 : p6 → ¬p56 → ¬b163 → False := gateRule20 p6 p56 b162
  have c155 : ¬p6 → b162 → ¬b163 → False := gateRule13 p6 p56 b162
  have c157 : p1 → b161 → ¬b164 → False := gateRule16 p1 b161 b163
  have c159 : ¬p1 → b163 → ¬b164 → False := gateRule17 p1 b161 b163
  have c163 : ¬b165 → p5 → b164 → False := gateRule15 p5 b164
  have c419 : ¬b245 → ¬p106 → False := gateRule11 p106 p2
  have c420 : ¬b245 → ¬p2 → False := gateRule12 p106 p2
  have c424 : ¬p5 → b245 → ¬b246 → False := gateRule13 p5 p105 b245
  have c428 : ¬p38 → b246 → ¬b247 → False := gateRule17 p38 b244 b246
  have c502 : ¬b270 → b247 → False := gateRule18 b247 b269
  have c506 : ¬b271 → b270 → False := gateRule19 b232 b270
  have c509 : ¬b272 → b271 → False := gateRule19 b218 b271
  have c512 : ¬b273 → b272 → False := gateRule19 b202 b272
  have c515 : ¬b274 → b273 → False := gateRule19 b174 b273
  have c518 : ¬b275 → b274 → False := gateRule19 b172 b274
  have c520 : ¬b276 → b165 → False := gateRule18 b165 b275
  have c521 : ¬b276 → b275 → False := gateRule19 b165 b275
  have c524 : ¬b277 → b276 → False := gateRule19 b159 b276
  have c527 : ¬b278 → b277 → False := gateRule19 b155 b277
  have c530 : ¬b279 → b278 → False := gateRule19 b151 b278
  have c533 : ¬b280 → b279 → False := gateRule19 b148 b279
  have c535 : p10 → ¬b146 → ¬b281 → False := gateRule20 p10 b146 b280
  have c537 : ¬p10 → b280 → ¬b281 → False := gateRule13 p10 b146 b280
  have c539 : ¬b282 → ¬b120 → False := gateRule14 b120 b281
  have c540 : ¬b282 → b281 → False := gateRule21 b120 b281
  have c542 : b282 → False := bad
  have c543 : p106 → ¬p3 → False := ar2_1_543 k r0 r1 r2 r3 dom
  have c553 : p2 → ¬p6 → False := ar2_1_553 k r0 r1 r2 r3 dom
  have c556 : p106 → ¬p7 → False := ar2_1_556 k r0 r1 r2 r3 dom
  have c557 : p56 → ¬p7 → False := ar2_1_557 k r0 r1 r2 r3 dom
  have c558 : p5 → ¬p3 → False := ar2_1_558 k r0 r1 r2 r3 dom
  have c559 : p57 → ¬p9 → False := ar2_1_559 k r0 r1 r2 r3 dom
  have c564 : ¬p38 → p10 → False := ar2_1_564 k r0 r1 r2 r3 dom
  have c565 : p16 → False := ar2_1_565 k r0 r1 r2 r3 dom
  have c566 : p11 → ¬p18 → p10 → False := ar2_1_566 k r0 r1 r2 r3 dom
  have c567 : p30 → False := ar2_1_567 k r0 r1 r2 r3 dom
  have c568 : p23 → ¬p18 → p10 → False := ar2_1_568 k r0 r1 r2 r3 dom
  have c569 : p25 → False := ar2_1_569 k r0 r1 r2 r3 dom
  have c570 : p13 → False := ar2_1_570 k r0 r1 r2 r3 dom
  have c572 : p38 → ¬p10 → ¬p5 → False := ar2_1_572 k r0 r1 r2 r3 dom
  have c573 : ¬b120 → False := by
    intro h0
    have w0 : ¬b282 := fun hh => c542 hh
    exact c539 w0 h0
  have c574 : b281 → False := by
    intro h0
    have w0 : ¬b282 := fun hh => c542 hh
    exact c540 w0 h0
  have c577 : b136 → False := by
    intro h0
    have w0 : ¬p30 := fun hh => c567 hh
    exact c68 h0 w0
  have c579 : b137 → False := by
    intro h0
    have w0 : ¬p25 := fun hh => c569 hh
    have w1 : ¬b136 := fun hh => c577 hh
    exact c74 w0 w1 h0
  have c581 : b122 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c570 hh
    exact c22 h0 w0
  have c585 : b128 → ¬b127 → False := by
    intro h0 h1
    have w0 : ¬b122 := fun hh => c581 hh
    have w1 : ¬p12 := fun hh => c43 hh w0 h0
    exact c45 w1 h1 h0
  have c586 : p18 → p10 → False := by
    intro h0 h1
    have w0 : ¬b281 := fun hh => c574 hh
    have w1 : ¬p16 := fun hh => c565 hh
    have w2 : ¬b137 := fun hh => c579 hh
    have w3 : p38 := Classical.byContradiction (fun hh => c564 hh h1)
    have w4 : ¬b142 := fun hh => c89 hh w3
    have w5 : ¬b143 := fun hh => c92 hh w4
    have w6 : ¬b144 := fun hh => c95 hh w5
    have w7 : b146 := Classical.byContradiction (fun hh => c535 h1 hh w0)
    have w8 : ¬b126 := fun hh => c35 hh h0
    have w9 : ¬b138 := fun hh => c76 hh h0
    have w10 : ¬b127 := fun hh => c41 w1 w8 hh
    have w11 : ¬b128 := fun hh => c585 hh w10
    have w12 : ¬b129 := fun hh => c47 hh w11
    have w13 : b145 := Classical.byContradiction (fun hh => c102 w7 w12 hh)
    have w14 : b141 := Classical.byContradiction (fun hh => c99 w13 hh w6)
    have w15 : b140 := Classical.byContradiction (fun hh => c86 w14 hh)
    have w16 : b139 := Classical.byContradiction (fun hh => c83 w15 hh)
    have w17 : ¬p24 := fun hh => c79 hh w2 w16
    exact c81 w17 w9 w16
  have c587 : p10 → False := by
    intro h0
    have w0 : ¬b281 := fun hh => c574 hh
    have w1 : b146 := Classical.byContradiction (fun hh => c535 h0 hh w0)
    have w2 : p38 := Classical.byContradiction (fun hh => c564 hh h0)
    have w3 : ¬b142 := fun hh => c89 hh w2
    have w4 : ¬b143 := fun hh => c92 hh w3
    have w5 : ¬b144 := fun hh => c95 hh w4
    have w6 : ¬p18 := fun hh => c586 hh h0
    have w7 : ¬p11 := fun hh => c566 hh w6 h0
    have w8 : ¬p23 := fun hh => c568 hh w6 h0
    have w9 : ¬b129 := fun hh => c46 hh w7
    have w10 : ¬b140 := fun hh => c82 hh w8
    have w11 : b145 := Classical.byContradiction (fun hh => c102 w1 w9 hh)
    have w12 : ¬b141 := fun hh => c86 hh w10
    exact c99 w11 w12 w5
  have c588 : b280 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c587 hh
    have w1 : ¬b281 := fun hh => c574 hh
    exact c537 w0 h0 w1
  have c590 : b279 → False := by
    intro h0
    have w0 : ¬b280 := fun hh => c588 hh
    exact c533 w0 h0
  have c592 : b278 → False := by
    intro h0
    have w0 : ¬b279 := fun hh => c590 hh
    exact c530 w0 h0
  have c594 : b277 → False := by
    intro h0
    have w0 : ¬b278 := fun hh => c592 hh
    exact c527 w0 h0
  have c596 : b276 → False := by
    intro h0
    have w0 : ¬b277 := fun hh => c594 hh
    exact c524 w0 h0
  have c597 : b165 → False := by
    intro h0
    have w0 : ¬b276 := fun hh => c596 hh
    exact c520 w0 h0
  have c598 : b275 → False := by
    intro h0
    have w0 : ¬b276 := fun hh => c596 hh
    exact c521 w0 h0
  have c600 : b274 → False := by
    intro h0
    have w0 : ¬b275 := fun hh => c598 hh
    exact c518 w0 h0
  have c602 : b273 → False := by
    intro h0
    have w0 : ¬b274 := fun hh => c600 hh
    exact c515 w0 h0
  have c604 : b272 → False := by
    intro h0
    have w0 : ¬b273 := fun hh => c602 hh
    exact c512 w0 h0
  have c606 : b271 → False := by
    intro h0
    have w0 : ¬b272 := fun hh => c604 hh
    exact c509 w0 h0
  have c608 : b270 → False := by
    intro h0
    have w0 : ¬b271 := fun hh => c606 hh
    exact c506 w0 h0
  have c609 : b247 → False := by
    intro h0
    have w0 : ¬b270 := fun hh => c608 hh
    exact c502 w0 h0
  have c611 : p1 → b160 → p5 → False := by
    intro h0 h1 h2
    have w0 : ¬b165 := fun hh => c597 hh
    have w1 : b120 := Classical.byContradiction (fun hh => c573 hh)
    have w2 : p3 := Classical.byContradiction (fun hh => c558 h2 hh)
    have w3 : ¬b164 := fun hh => c163 w0 h2 hh
    have w4 : b117 := Classical.byContradiction (fun hh => c16 h0 hh w1)
    have w5 : ¬b161 := fun hh => c157 h0 hh w3
    have w6 : ¬p2 := fun hh => c5 hh w2 w4
    exact c148 w6 h1 w5
  have c612 : ¬p6 → ¬b163 → b119 → False := by
    intro h0 h1 h2
    have w0 : ¬b162 := fun hh => c155 h0 hh h1
    have w1 : b118 := Classical.byContradiction (fun hh => c14 h0 hh h2)
    have w2 : p8 := Classical.byContradiction (fun hh => c150 w0 hh)
    have w3 : p57 := Classical.byContradiction (fun hh => c151 w0 hh)
    have w4 : ¬p9 := fun hh => c10 w1 w2 hh
    exact c559 w3 w4
  have c613 : ¬b163 → b119 → False := by
    intro h0 h1
    have w0 : p6 := Classical.byContradiction (fun hh => c612 hh h0 h1)
    have w1 : p56 := Classical.byContradiction (fun hh => c153 w0 hh h0)
    have w2 : ¬p7 := fun hh => c12 w0 hh h1
    exact c557 w1 w2
  have c614 : ¬p1 → ¬b164 → False := by
    intro h0 h1
    have w0 : b120 := Classical.byContradiction (fun hh => c573 hh)
    have w1 : b119 := Classical.byContradiction (fun hh => c18 h0 hh w0)
    have w2 : ¬b163 := fun hh => c159 h0 hh h1
    exact c613 w2 w1
  have c615 : p5 → False := by
    intro h0
    have w0 : ¬b165 := fun hh => c597 hh
    have w1 : b120 := Classical.byContradiction (fun hh => c573 hh)
    have w2 : ¬b164 := fun hh => c163 w0 h0 hh
    have w3 : p3 := Classical.byContradiction (fun hh => c558 h0 hh)
    have w4 : p1 := Classical.byContradiction (fun hh => c614 hh w2)
    have w5 : b117 := Classical.byContradiction (fun hh => c16 w4 hh w1)
    have w6 : ¬b160 := fun hh => c611 w4 hh h0
    have w7 : ¬p2 := fun hh => c5 hh w3 w5
    have w8 : b116 := Classical.byContradiction (fun hh => c7 w7 hh w5)
    have w9 : p4 := Classical.byContradiction (fun hh => c143 w6 hh)
    exact c3 w8 w9 h0
  have c617 : ¬b245 → False := by
    intro h0
    have w0 : b120 := Classical.byContradiction (fun hh => c573 hh)
    have w1 : p106 := Classical.byContradiction (fun hh => c419 h0 hh)
    have w2 : p2 := Classical.byContradiction (fun hh => c420 h0 hh)
    have w3 : p3 := Classical.byContradiction (fun hh => c543 w1 hh)
    have w4 : p7 := Classical.byContradiction (fun hh => c556 w1 hh)
    have w5 : p6 := Classical.byContradiction (fun hh => c553 w2 hh)
    have w6 : ¬b117 := fun hh => c5 w2 w3 hh
    have w7 : ¬b119 := fun hh => c12 w5 w4 hh
    have w8 : ¬p1 := fun hh => c16 hh w6 w0
    exact c18 w8 w7 w0
  have c618 : p38 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c615 hh
    have w1 : ¬p10 := fun hh => c587 hh
    exact c572 h0 w1 w0
  have c619 : ¬b246 → False := by
    intro h0
    have w0 : b245 := Classical.byContradiction (fun hh => c617 hh)
    have w1 : ¬p5 := fun hh => c615 hh
    exact c424 w1 w0 h0
  have c620 : False := by
    have w0 : ¬p38 := fun hh => c618 hh
    have w1 : b246 := Classical.byContradiction (fun hh => c619 hh)
    have w2 : ¬b247 := fun hh => c609 hh
    exact c428 w0 w1 w2
  exact c620

private theorem ar2_2_482 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_2_483 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_2_486 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r3)) ≤ -1) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_489 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_491 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_2_492 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_2_494 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬(r3 ≤ 0) → (r2 ≤ 0) → False := by omega
private theorem ar2_2_495 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r3 ≤ 0) → False := by omega
private theorem ar2_2_496 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r1 + (-1 * r2)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_2_498 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_2_500 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * r0)) ≤ 0) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_502 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_503 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_506 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_2_510 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_512 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * k)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_515 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_516 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ¬((r3 + (-1 * r0)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_517 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_2_519 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_525 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_2_526 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_2_528 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_530 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → (r2 ≤ 0) → False := by omega
private theorem ar2_2_531 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_2_536 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_2_537 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → (r2 ≤ 0) → False := by omega
private theorem ar2_2_538 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬(r0 ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_2_539 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_2_541 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_2_543 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
theorem u2_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r3 ≤ 0) then (¬(if (((r0 + r1 + r2 + k) % 2) = 0) then (((r0 + r1 + r2 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r1 + r2 + (-1 * k)) ≤ 0) then (((r0 + r1 + (-1 * r2)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r1 + (-1 * r2)) ≤ 2) then (¬((r0 + (-1 * r2) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) else ((if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∧ (¬((r0 + (-1 * r3)) ≥ -2)) ∧ (¬(r0 ≤ 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 0))) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (if (r2 ≤ 0) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r1 + r3 + k) % 2) = 0))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1) then (((3 * r0) + r2 + (-1 * r1)) ≤ -2) else (((r0 + (-1 * r2) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + (-1 * r3)) ≤ -1)) ∧ ((¬((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)) ∨ (¬((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)))))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r2)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0) then (¬(((2 * r3) + r1 + (-3 * r2)) ≤ -1)) else (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1))))))) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 ≤ 0) ∨ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r0 + (-1 * r3)) ≥ -1)))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9) then (((2 * r1) + r3 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r2)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∧ (¬((r1 + (-1 * r3)) ≥ -2)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0)))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r3 ≤ 0)
  let p11 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p12 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p13 : Prop := (r0 ≤ 0)
  let p14 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ 0)
  let p15 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -1)
  let p16 : Prop := ((k + r1 + (-1 * r2)) ≤ 2)
  let p17 : Prop := ((r0 + (-1 * r2) + k) ≤ 1)
  let p18 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p19 : Prop := (r1 ≤ 0)
  let p20 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p21 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p22 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p23 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p24 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p25 : Prop := (((1 + r0 + r3 + k + r2) % 2) = 0)
  let p26 : Prop := ((r0 + (-1 * r3)) ≥ -2)
  let p27 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p28 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p29 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p30 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p31 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 0)
  let p32 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p33 : Prop := (r2 ≤ 1)
  let p34 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p35 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p36 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p37 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p38 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p39 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p40 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p41 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p42 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p43 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p44 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p45 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p46 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p47 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p48 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p49 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p50 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p51 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p52 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p53 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p54 : Prop := (r2 ≤ 0)
  let p55 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -2)
  let p56 : Prop := (((1 + r0 + r1 + r3 + k) % 2) = 0)
  let p57 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p58 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p59 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p60 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p61 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)
  let p62 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p63 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p64 : Prop := ((r0 + (-1 * r2)) ≤ -1)
  let p65 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p66 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p67 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p68 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0)
  let p69 : Prop := ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1)
  let p70 : Prop := (((3 * r0) + r2 + (-1 * r1)) ≤ -2)
  let p71 : Prop := ((r0 + (-1 * r2) + r3) ≤ 1)
  let p72 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2)
  let p73 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)
  let p74 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p75 : Prop := ((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)
  let p76 : Prop := ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)
  let p77 : Prop := (r3 ≤ 1)
  let p78 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p79 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ -1)
  let p80 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p81 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p82 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0)
  let p83 : Prop := (((2 * r2) + (-1 * k)) ≤ 1)
  let p84 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p85 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -2)
  let p86 : Prop := (((2 * r1) + r2) ≤ 1)
  let p87 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p88 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p89 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p90 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p91 : Prop := (((2 * r3) + r1 + (-3 * r2)) ≤ -1)
  let p92 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let p93 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p94 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p95 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p96 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p97 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p98 : Prop := ((r0 + (-1 * r3)) ≥ -1)
  let p99 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p100 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p101 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p102 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p103 : Prop := ((r0 + (-1 * r3)) ≤ -1)
  let p104 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p105 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let p106 : Prop := ((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)
  let p107 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9)
  let p108 : Prop := (((2 * r1) + r3 + (-1 * r0)) ≤ 3)
  let p109 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 4)
  let p110 : Prop := (((2 * r1) + (-1 * r0)) ≤ 0)
  let p111 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p112 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p113 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p114 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let b115 : Prop := ((¬p4) ∨ (¬p5))
  let b116 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b115))
  let b117 : Prop := ((¬p8) ∨ (¬p9))
  let b118 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b117))
  let b119 : Prop := ((p1) ∧ (b116) ∨ ¬(p1) ∧ (b118))
  let b120 : Prop := ((p12) ∧ (¬p13))
  let b121 : Prop := ((p15) ∧ (¬p13))
  let b122 : Prop := ((p16) ∧ (¬p17) ∨ ¬(p16) ∧ (¬p18))
  let b123 : Prop := ((¬p13) ∧ (b122))
  let b124 : Prop := ((p14) ∧ (b121) ∨ ¬(p14) ∧ (b123))
  let b125 : Prop := ((p11) ∧ (b120) ∨ ¬(p11) ∧ (b124))
  let b126 : Prop := ((¬p22) ∧ (¬p13))
  let b127 : Prop := ((p21) ∧ (b126))
  let b128 : Prop := ((p20) ∧ (b127))
  let b129 : Prop := ((¬p26) ∧ (¬p13))
  let b130 : Prop := ((¬p25) ∧ (b129))
  let b131 : Prop := ((p24) ∧ (b130))
  let b132 : Prop := ((p23) ∧ (b131))
  let b133 : Prop := ((¬p30) ∧ (¬p13))
  let b134 : Prop := ((p29) ∧ (b133))
  let b135 : Prop := ((p28) ∧ (b134))
  let b136 : Prop := ((p27) ∧ (b135))
  let b137 : Prop := ((b132) ∨ (b136))
  let b138 : Prop := ((b128) ∨ (b137))
  let b139 : Prop := ((p20) ∧ (p31))
  let b140 : Prop := ((p5) ∧ (b139))
  let b141 : Prop := ((p19) ∧ (b138) ∨ ¬(p19) ∧ (b140))
  let b142 : Prop := ((¬p34) ∨ (¬p35))
  let b143 : Prop := ((p33) ∨ (b142))
  let b144 : Prop := ((p20) ∧ (b143))
  let b145 : Prop := ((¬p39) ∨ (¬p40))
  let b146 : Prop := ((p38) ∨ (b145))
  let b147 : Prop := ((p37) ∨ (b146))
  let b148 : Prop := ((p28) ∧ (b147))
  let b149 : Prop := ((p27) ∧ (b148))
  let b150 : Prop := ((p36) ∧ (b149))
  let b151 : Prop := ((p41) ∧ (p28))
  let b152 : Prop := ((¬p43) ∨ (p44))
  let b153 : Prop := ((¬p42) ∨ (b152))
  let b154 : Prop := ((p19) ∨ (b153))
  let b155 : Prop := ((p23) ∧ (b154))
  let b156 : Prop := ((p36) ∧ (b155))
  let b157 : Prop := ((b151) ∨ (b156))
  let b158 : Prop := ((b150) ∨ (b157))
  let b159 : Prop := ((b144) ∨ (b158))
  let b160 : Prop := ((p32) ∨ (b159))
  let b161 : Prop := ((¬p45) ∨ (p46))
  let b162 : Prop := ((p20) ∧ (b161))
  let b163 : Prop := ((¬p47) ∨ (p48))
  let b164 : Prop := ((p27) ∧ (b163))
  let b165 : Prop := ((p36) ∧ (b164))
  let b166 : Prop := ((p52) ∧ (p53))
  let b167 : Prop := ((p50) ∧ (p51) ∨ ¬(p50) ∧ (b166))
  let b168 : Prop := ((¬p49) ∨ (b167))
  let b169 : Prop := ((p41) ∧ (b168))
  let b170 : Prop := ((b165) ∨ (b169))
  let b171 : Prop := ((b162) ∨ (b170))
  let b172 : Prop := ((p13) ∧ (b160) ∨ ¬(p13) ∧ (b171))
  let b173 : Prop := ((p55) ∧ (¬p56))
  let b174 : Prop := ((¬p59) ∨ (¬p5))
  let b175 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b174))
  let b176 : Prop := ((¬p62) ∨ (¬p63))
  let b177 : Prop := ((p60) ∧ (¬p61) ∨ ¬(p60) ∧ (b176))
  let b178 : Prop := ((p58) ∧ (b175) ∨ ¬(p58) ∧ (b177))
  let b179 : Prop := ((p57) ∧ (b178))
  let b180 : Prop := ((¬p66) ∧ (¬p67))
  let b181 : Prop := ((p36) ∧ (b180))
  let b182 : Prop := ((p65) ∧ (b181))
  let b183 : Prop := ((p64) ∧ (b182))
  let b184 : Prop := ((p71) ∧ (p72))
  let b185 : Prop := ((p69) ∧ (p70) ∨ ¬(p69) ∧ (b184))
  let b186 : Prop := ((p68) ∧ (b185) ∨ ¬(p68) ∧ (¬p73))
  let b187 : Prop := ((p41) ∧ (b186))
  let b188 : Prop := ((p64) ∧ (b187))
  let b189 : Prop := ((¬p75) ∨ (¬p76))
  let b190 : Prop := ((¬p20) ∧ (b189))
  let b191 : Prop := ((p74) ∧ (b190))
  let b192 : Prop := ((b188) ∨ (b191))
  let b193 : Prop := ((b183) ∨ (b192))
  let b194 : Prop := ((b179) ∨ (b193))
  let b195 : Prop := ((p54) ∧ (b173) ∨ ¬(p54) ∧ (b194))
  let b196 : Prop := ((¬p80) ∧ (¬p81))
  let b197 : Prop := ((¬p79) ∧ (b196))
  let b198 : Prop := ((¬p79) ∧ (¬p12))
  let b199 : Prop := ((p14) ∧ (b198))
  let b200 : Prop := ((p83) ∧ (b199))
  let b201 : Prop := ((p82) ∨ (b200))
  let b202 : Prop := ((p78) ∧ (b197) ∨ ¬(p78) ∧ (b201))
  let b203 : Prop := ((¬p14) ∧ (¬p13))
  let b204 : Prop := ((p11) ∧ (b202) ∨ ¬(p11) ∧ (b203))
  let b205 : Prop := ((p87) ∧ (¬p88))
  let b206 : Prop := ((p85) ∧ (¬p86) ∨ ¬(p85) ∧ (b205))
  let b207 : Prop := ((p84) ∧ (b206))
  let b208 : Prop := ((p74) ∧ (¬p92))
  let b209 : Prop := ((p90) ∧ (¬p91) ∨ ¬(p90) ∧ (b208))
  let b210 : Prop := ((p89) ∧ (b209))
  let b211 : Prop := ((b207) ∨ (b210))
  let b212 : Prop := ((p77) ∧ (b204) ∨ ¬(p77) ∧ (b211))
  let b213 : Prop := ((¬p22) ∨ (¬p93))
  let b214 : Prop := ((p33) ∨ (b213))
  let b215 : Prop := ((p20) ∧ (b214))
  let b216 : Prop := ((¬p30) ∨ (¬p96))
  let b217 : Prop := ((p95) ∨ (b216))
  let b218 : Prop := ((p94) ∨ (b217))
  let b219 : Prop := ((p28) ∧ (b218))
  let b220 : Prop := ((p27) ∧ (b219))
  let b221 : Prop := ((¬p97) ∨ (p98))
  let b222 : Prop := ((¬p25) ∨ (b221))
  let b223 : Prop := ((p13) ∨ (b222))
  let b224 : Prop := ((p23) ∧ (b223))
  let b225 : Prop := ((b220) ∨ (b224))
  let b226 : Prop := ((b215) ∨ (b225))
  let b227 : Prop := ((p20) ∧ (p99))
  let b228 : Prop := ((p5) ∧ (b227))
  let b229 : Prop := ((¬p101) ∨ (p102))
  let b230 : Prop := ((p20) ∧ (b229))
  let b231 : Prop := ((p100) ∧ (b230))
  let b232 : Prop := ((¬p104) ∨ (p105))
  let b233 : Prop := ((p27) ∧ (b232))
  let b234 : Prop := ((p103) ∧ (b233))
  let b235 : Prop := ((p100) ∧ (b234))
  let b236 : Prop := ((p109) ∧ (p110))
  let b237 : Prop := ((p107) ∧ (p108) ∨ ¬(p107) ∧ (b236))
  let b238 : Prop := ((¬p106) ∨ (b237))
  let b239 : Prop := ((p74) ∧ (b238))
  let b240 : Prop := ((b235) ∨ (b239))
  let b241 : Prop := ((b231) ∨ (b240))
  let b242 : Prop := ((b228) ∨ (b241))
  let b243 : Prop := ((p19) ∧ (b226) ∨ ¬(p19) ∧ (b242))
  let b244 : Prop := ((¬p34) ∧ (¬p19))
  let b245 : Prop := ((p111) ∧ (b244))
  let b246 : Prop := ((p20) ∧ (b245))
  let b247 : Prop := ((¬p113) ∧ (¬p19))
  let b248 : Prop := ((¬p42) ∧ (b247))
  let b249 : Prop := ((p112) ∧ (b248))
  let b250 : Prop := ((p23) ∧ (b249))
  let b251 : Prop := ((p36) ∧ (b250))
  let b252 : Prop := ((¬p39) ∧ (¬p19))
  let b253 : Prop := ((p114) ∧ (b252))
  let b254 : Prop := ((p28) ∧ (b253))
  let b255 : Prop := ((p27) ∧ (b254))
  let b256 : Prop := ((p36) ∧ (b255))
  let b257 : Prop := ((b251) ∨ (b256))
  let b258 : Prop := ((b246) ∨ (b257))
  let b259 : Prop := ((p13) ∧ (b258))
  let b260 : Prop := ((b243) ∨ (b259))
  let b261 : Prop := ((b212) ∨ (b260))
  let b262 : Prop := ((b195) ∨ (b261))
  let b263 : Prop := ((b172) ∨ (b262))
  let b264 : Prop := ((b141) ∨ (b263))
  let b265 : Prop := ((p10) ∧ (¬b125) ∨ ¬(p10) ∧ (b264))
  let b266 : Prop := ((¬b119) ∨ (b265))
  simp only [ite_prop_iff_or]
  change b266
  apply Classical.byContradiction
  intro bad
  have c3 : b115 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b116 → False := gateRule1 p2 p3 b115
  have c7 : ¬p2 → ¬b115 → b116 → False := gateRule2 p2 p3 b115
  have c12 : p6 → p7 → b118 → False := gateRule1 p6 p7 b117
  have c16 : p1 → ¬b116 → b119 → False := gateRule3 p1 b116 b118
  have c18 : ¬p1 → ¬b118 → b119 → False := gateRule4 p1 b116 b118
  have c20 : b120 → p13 → False := gateRule22 p12 p13
  have c23 : b121 → p13 → False := gateRule22 p15 p13
  have c29 : b123 → p13 → False := gateRule8 p13 b122
  have c33 : p14 → ¬b121 → b124 → False := gateRule3 p14 b121 b123
  have c35 : ¬p14 → ¬b123 → b124 → False := gateRule4 p14 b121 b123
  have c37 : p11 → ¬b120 → b125 → False := gateRule3 p11 b120 b124
  have c39 : ¬p11 → ¬b124 → b125 → False := gateRule4 p11 b120 b124
  have c90 : ¬b142 → ¬p35 → False := gateRule12 p34 p35
  have c92 : ¬b143 → p33 → False := gateRule18 p33 b142
  have c93 : ¬b143 → b142 → False := gateRule19 p33 b142
  have c97 : ¬b144 → p20 → b143 → False := gateRule15 p20 b143
  have c99 : ¬b145 → ¬p40 → False := gateRule12 p39 p40
  have c102 : ¬b146 → b145 → False := gateRule19 p38 b145
  have c105 : ¬b147 → b146 → False := gateRule19 p37 b146
  have c109 : ¬b148 → p28 → b147 → False := gateRule15 p28 b147
  have c112 : ¬b149 → p27 → b148 → False := gateRule15 p27 b148
  have c115 : ¬b150 → p36 → b149 → False := gateRule15 p36 b149
  have c118 : ¬b151 → p41 → p28 → False := gateRule15 p41 p28
  have c134 : ¬b157 → b151 → False := gateRule18 b151 b156
  have c137 : ¬b158 → b150 → False := gateRule18 b150 b157
  have c138 : ¬b158 → b157 → False := gateRule19 b150 b157
  have c140 : ¬b159 → b144 → False := gateRule18 b144 b158
  have c141 : ¬b159 → b158 → False := gateRule19 b144 b158
  have c144 : ¬b160 → b159 → False := gateRule19 p32 b159
  have c146 : ¬b161 → ¬p45 → False := gateRule14 p45 p46
  have c151 : ¬b162 → p20 → b161 → False := gateRule15 p20 b161
  have c152 : ¬b163 → ¬p47 → False := gateRule14 p47 p48
  have c157 : ¬b164 → p27 → b163 → False := gateRule15 p27 b163
  have c160 : ¬b165 → p36 → b164 → False := gateRule15 p36 b164
  have c168 : ¬b168 → ¬p49 → False := gateRule14 p49 b167
  have c173 : ¬b169 → p41 → b168 → False := gateRule15 p41 b168
  have c174 : ¬b170 → b165 → False := gateRule18 b165 b169
  have c175 : ¬b170 → b169 → False := gateRule19 b165 b169
  have c177 : ¬b171 → b162 → False := gateRule18 b162 b170
  have c178 : ¬b171 → b170 → False := gateRule19 b162 b170
  have c180 : p13 → b160 → ¬b172 → False := gateRule16 p13 b160 b171
  have c182 : ¬p13 → b171 → ¬b172 → False := gateRule17 p13 b160 b171
  have c187 : ¬b174 → ¬p59 → False := gateRule11 p59 p5
  have c188 : ¬b174 → ¬p5 → False := gateRule12 p59 p5
  have c190 : p2 → ¬p3 → ¬b175 → False := gateRule20 p2 p3 b174
  have c192 : ¬p2 → b174 → ¬b175 → False := gateRule13 p2 p3 b174
  have c194 : ¬b176 → ¬p62 → False := gateRule11 p62 p63
  have c195 : ¬b176 → ¬p63 → False := gateRule12 p62 p63
  have c197 : p60 → ¬p61 → ¬b177 → False := gateRule20 p60 p61 b176
  have c199 : ¬p60 → b176 → ¬b177 → False := gateRule13 p60 p61 b176
  have c201 : p58 → b175 → ¬b178 → False := gateRule16 p58 b175 b177
  have c203 : ¬p58 → b177 → ¬b178 → False := gateRule17 p58 b175 b177
  have c207 : ¬b179 → p57 → b178 → False := gateRule15 p57 b178
  have c238 : ¬b189 → ¬p76 → False := gateRule12 p75 p76
  have c242 : ¬b190 → ¬p20 → b189 → False := gateRule23 p20 b189
  have c245 : ¬b191 → p74 → b190 → False := gateRule15 p74 b190
  have c247 : ¬b192 → b191 → False := gateRule19 b188 b191
  have c250 : ¬b193 → b192 → False := gateRule19 b183 b192
  have c252 : ¬b194 → b179 → False := gateRule18 b179 b193
  have c253 : ¬b194 → b193 → False := gateRule19 b179 b193
  have c257 : ¬p54 → b194 → ¬b195 → False := gateRule17 p54 b173 b194
  have c464 : ¬b262 → b195 → False := gateRule18 b195 b261
  have c467 : ¬b263 → b172 → False := gateRule18 b172 b262
  have c468 : ¬b263 → b262 → False := gateRule19 b172 b262
  have c471 : ¬b264 → b263 → False := gateRule19 b141 b263
  have c473 : p10 → ¬b125 → ¬b265 → False := gateRule20 p10 b125 b264
  have c475 : ¬p10 → b264 → ¬b265 → False := gateRule13 p10 b125 b264
  have c477 : ¬b266 → ¬b119 → False := gateRule14 b119 b265
  have c478 : ¬b266 → b265 → False := gateRule21 b119 b265
  have c480 : b266 → False := bad
  have c482 : ¬p36 → ¬p41 → False := ar2_2_482 k r0 r1 r2 r3 dom
  have c483 : ¬p20 → ¬p27 → False := ar2_2_483 k r0 r1 r2 r3 dom
  have c486 : p20 → ¬p7 → False := ar2_2_486 k r0 r1 r2 r3 dom
  have c489 : p62 → ¬p1 → False := ar2_2_489 k r0 r1 r2 r3 dom
  have c491 : ¬p4 → p62 → ¬p58 → False := ar2_2_491 k r0 r1 r2 r3 dom
  have c492 : p60 → ¬p58 → ¬p2 → False := ar2_2_492 k r0 r1 r2 r3 dom
  have c494 : ¬p20 → ¬p10 → p54 → False := ar2_2_494 k r0 r1 r2 r3 dom
  have c495 : ¬p13 → p10 → False := ar2_2_495 k r0 r1 r2 r3 dom
  have c496 : p1 → ¬p57 → ¬p2 → False := ar2_2_496 k r0 r1 r2 r3 dom
  have c498 : ¬p20 → p76 → ¬p5 → False := ar2_2_498 k r0 r1 r2 r3 dom
  have c500 : ¬p74 → ¬p7 → False := ar2_2_500 k r0 r1 r2 r3 dom
  have c502 : p49 → ¬p6 → ¬p57 → False := ar2_2_502 k r0 r1 r2 r3 dom
  have c503 : p47 → ¬p6 → ¬p57 → False := ar2_2_503 k r0 r1 r2 r3 dom
  have c506 : p19 → ¬p13 → False := ar2_2_506 k r0 r1 r2 r3 dom
  have c510 : p76 → ¬p7 → False := ar2_2_510 k r0 r1 r2 r3 dom
  have c512 : ¬p28 → ¬p57 → False := ar2_2_512 k r0 r1 r2 r3 dom
  have c515 : p40 → ¬p57 → False := ar2_2_515 k r0 r1 r2 r3 dom
  have c516 : ¬p3 → ¬p74 → ¬p57 → False := ar2_2_516 k r0 r1 r2 r3 dom
  have c517 : p76 → ¬p3 → False := ar2_2_517 k r0 r1 r2 r3 dom
  have c519 : p35 → ¬p57 → False := ar2_2_519 k r0 r1 r2 r3 dom
  have c525 : ¬p6 → p45 → ¬p57 → False := ar2_2_525 k r0 r1 r2 r3 dom
  have c526 : ¬p3 → p20 → False := ar2_2_526 k r0 r1 r2 r3 dom
  have c528 : p58 → ¬p1 → False := ar2_2_528 k r0 r1 r2 r3 dom
  have c530 : ¬p33 → p54 → False := ar2_2_530 k r0 r1 r2 r3 dom
  have c531 : p59 → ¬p4 → False := ar2_2_531 k r0 r1 r2 r3 dom
  have c536 : p13 → ¬p58 → p63 → ¬p5 → False := ar2_2_536 k r0 r1 r2 r3 dom
  have c537 : ¬p19 → p54 → False := ar2_2_537 k r0 r1 r2 r3 dom
  have c538 : p62 → ¬p13 → ¬p58 → False := ar2_2_538 k r0 r1 r2 r3 dom
  have c539 : ¬p6 → p60 → False := ar2_2_539 k r0 r1 r2 r3 dom
  have c541 : ¬p3 → p61 → p60 → ¬p58 → False := ar2_2_541 k r0 r1 r2 r3 dom
  have c543 : p13 → p2 → False := ar2_2_543 k r0 r1 r2 r3 dom
  have c544 : ¬b119 → False := by
    intro h0
    have w0 : ¬b266 := fun hh => c480 hh
    exact c477 w0 h0
  have c545 : b265 → False := by
    intro h0
    have w0 : ¬b266 := fun hh => c480 hh
    exact c478 w0 h0
  have c546 : p10 → False := by
    intro h0
    have w0 : ¬b265 := fun hh => c545 hh
    have w1 : b125 := Classical.byContradiction (fun hh => c473 h0 hh w0)
    have w2 : p13 := Classical.byContradiction (fun hh => c495 hh h0)
    have w3 : ¬b120 := fun hh => c20 hh w2
    have w4 : ¬b121 := fun hh => c23 hh w2
    have w5 : ¬b123 := fun hh => c29 hh w2
    have w6 : ¬p11 := fun hh => c37 hh w3 w1
    have w7 : b124 := Classical.byContradiction (fun hh => c39 w6 hh w1)
    have w8 : ¬p14 := fun hh => c33 hh w4 w7
    exact c35 w8 w5 w7
  have c547 : b264 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c546 hh
    have w1 : ¬b265 := fun hh => c545 hh
    exact c475 w0 h0 w1
  have c549 : b263 → False := by
    intro h0
    have w0 : ¬b264 := fun hh => c547 hh
    exact c471 w0 h0
  have c550 : b172 → False := by
    intro h0
    have w0 : ¬b263 := fun hh => c549 hh
    exact c467 w0 h0
  have c551 : b262 → False := by
    intro h0
    have w0 : ¬b263 := fun hh => c549 hh
    exact c468 w0 h0
  have c552 : b195 → False := by
    intro h0
    have w0 : ¬b262 := fun hh => c551 hh
    exact c464 w0 h0
  have c558 : p1 → p5 → p3 → ¬p13 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w2 : ¬p19 := fun hh => c506 hh h3
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w0
    have w5 : ¬b179 := fun hh => c252 w4 hh
    have w6 : b116 := Classical.byContradiction (fun hh => c16 h0 hh w1)
    have w7 : ¬p2 := fun hh => c5 hh h2 w6
    have w8 : b115 := Classical.byContradiction (fun hh => c7 w7 hh w6)
    have w9 : p57 := Classical.byContradiction (fun hh => c496 h0 hh w7)
    have w10 : ¬p4 := fun hh => c3 w8 hh h1
    have w11 : ¬b178 := fun hh => c207 w5 w9 hh
    have w12 : ¬p59 := fun hh => c531 hh w10
    have w13 : b174 := Classical.byContradiction (fun hh => c187 hh w12)
    have w14 : b175 := Classical.byContradiction (fun hh => c192 w7 w13 hh)
    have w15 : ¬p58 := fun hh => c201 hh w14 w11
    have w16 : ¬p62 := fun hh => c538 hh h3 w15
    have w17 : ¬b177 := fun hh => c203 w15 hh w11
    have w18 : ¬p60 := fun hh => c492 hh w15 w7
    have w19 : b176 := Classical.byContradiction (fun hh => c194 hh w16)
    exact c199 w18 w19 w17
  have c559 : ¬p1 → p7 → p47 → ¬b179 → False := by
    intro h0 h1 h2 h3
    have w0 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w1 : b118 := Classical.byContradiction (fun hh => c18 h0 hh w0)
    have w2 : ¬p62 := fun hh => c489 hh h0
    have w3 : ¬p58 := fun hh => c528 hh h0
    have w4 : ¬p6 := fun hh => c12 hh h1 w1
    have w5 : b176 := Classical.byContradiction (fun hh => c194 hh w2)
    have w6 : ¬p60 := fun hh => c539 w4 hh
    have w7 : p57 := Classical.byContradiction (fun hh => c503 h2 w4 hh)
    have w8 : b177 := Classical.byContradiction (fun hh => c199 w6 w5 hh)
    have w9 : ¬b178 := fun hh => c207 h3 w7 hh
    exact c203 w3 w8 w9
  have c560 : p20 → p47 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w2 : ¬p19 := fun hh => c506 hh h2
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w0
    have w5 : ¬b179 := fun hh => c252 w4 hh
    have w6 : p7 := Classical.byContradiction (fun hh => c486 h0 hh)
    have w7 : p3 := Classical.byContradiction (fun hh => c526 hh h0)
    have w8 : p1 := Classical.byContradiction (fun hh => c559 hh w6 h1 w5)
    have w9 : b116 := Classical.byContradiction (fun hh => c16 w8 hh w1)
    have w10 : ¬p5 := fun hh => c558 w8 hh w7 h2
    have w11 : ¬p2 := fun hh => c5 hh w7 w9
    have w12 : b174 := Classical.byContradiction (fun hh => c188 hh w10)
    have w13 : p57 := Classical.byContradiction (fun hh => c496 w8 hh w11)
    have w14 : b175 := Classical.byContradiction (fun hh => c192 w11 w12 hh)
    have w15 : ¬b178 := fun hh => c207 w5 w13 hh
    have w16 : ¬p58 := fun hh => c201 hh w14 w15
    have w17 : ¬b177 := fun hh => c203 w16 hh w15
    have w18 : ¬p62 := fun hh => c538 hh h2 w16
    have w19 : ¬p60 := fun hh => c492 hh w16 w11
    have w20 : b176 := Classical.byContradiction (fun hh => c194 hh w18)
    exact c199 w19 w20 w17
  have c561 : ¬p7 → ¬p20 → ¬b191 → False := by
    intro h0 h1 h2
    have w0 : p74 := Classical.byContradiction (fun hh => c500 hh h0)
    have w1 : ¬p76 := fun hh => c510 hh h0
    have w2 : ¬b190 := fun hh => c245 h2 w0 hh
    have w3 : b189 := Classical.byContradiction (fun hh => c238 hh w1)
    exact c242 w2 h1 w3
  have c562 : p76 → p47 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : ¬p19 := fun hh => c506 hh h2
    have w2 : ¬p54 := fun hh => c537 w1 hh
    have w3 : ¬b194 := fun hh => c257 w2 hh w0
    have w4 : ¬b179 := fun hh => c252 w3 hh
    have w5 : ¬b193 := fun hh => c253 w3 hh
    have w6 : ¬b192 := fun hh => c250 w5 hh
    have w7 : ¬b191 := fun hh => c247 w6 hh
    have w8 : ¬p20 := fun hh => c560 hh h1 h2
    have w9 : p7 := Classical.byContradiction (fun hh => c561 hh w8 w7)
    have w10 : p1 := Classical.byContradiction (fun hh => c559 hh w9 h1 w4)
    have w11 : p3 := Classical.byContradiction (fun hh => c517 h0 hh)
    have w12 : p5 := Classical.byContradiction (fun hh => c498 w8 h0 hh)
    exact c558 w10 w12 w11 h2
  have c563 : ¬b175 → ¬p3 → p5 → b116 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬p2 := fun hh => c190 hh h1 h0
    have w1 : ¬b174 := fun hh => c192 w0 hh h0
    have w2 : b115 := Classical.byContradiction (fun hh => c7 w0 hh h3)
    have w3 : p59 := Classical.byContradiction (fun hh => c187 w1 hh)
    have w4 : ¬p4 := fun hh => c3 w2 hh h2
    exact c531 w3 w4
  have c564 : ¬b177 → b176 → ¬p58 → ¬p3 → False := by
    intro h0 h1 h2 h3
    have w0 : p60 := Classical.byContradiction (fun hh => c199 hh h1 h0)
    have w1 : p61 := Classical.byContradiction (fun hh => c197 w0 hh h0)
    exact c541 h3 w1 w0 h2
  have c565 : p5 → p47 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w1 : ¬b195 := fun hh => c552 hh
    have w2 : ¬p19 := fun hh => c506 hh h2
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w1
    have w5 : ¬b193 := fun hh => c253 w4 hh
    have w6 : ¬b192 := fun hh => c250 w5 hh
    have w7 : ¬b191 := fun hh => c247 w6 hh
    have w8 : ¬p20 := fun hh => c560 hh h1 h2
    have w9 : ¬p76 := fun hh => c562 hh h1 h2
    have w10 : b189 := Classical.byContradiction (fun hh => c238 hh w9)
    have w11 : b190 := Classical.byContradiction (fun hh => c242 hh w8 w10)
    have w12 : ¬p74 := fun hh => c245 w7 hh w11
    have w13 : ¬b179 := fun hh => c252 w4 hh
    have w14 : p7 := Classical.byContradiction (fun hh => c561 hh w8 w7)
    have w15 : p1 := Classical.byContradiction (fun hh => c559 hh w14 h1 w13)
    have w16 : b116 := Classical.byContradiction (fun hh => c16 w15 hh w0)
    have w17 : ¬p3 := fun hh => c558 w15 h0 hh h2
    have w18 : p57 := Classical.byContradiction (fun hh => c516 w17 w12 hh)
    have w19 : ¬b178 := fun hh => c207 w13 w18 hh
    have w20 : b175 := Classical.byContradiction (fun hh => c563 hh w17 h0 w16)
    have w21 : ¬p58 := fun hh => c201 hh w20 w19
    have w22 : ¬p62 := fun hh => c538 hh h2 w21
    have w23 : b176 := Classical.byContradiction (fun hh => c194 hh w22)
    have w24 : b177 := Classical.byContradiction (fun hh => c564 hh w23 w21 w17)
    exact c203 w21 w24 w19
  have c566 : ¬p58 → ¬b178 → ¬p3 → ¬p13 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬p62 := fun hh => c538 hh h3 h0
    have w1 : ¬b177 := fun hh => c203 h0 hh h1
    have w2 : b176 := Classical.byContradiction (fun hh => c194 hh w0)
    exact c564 w1 w2 h0 h2
  have c567 : ¬p3 → p47 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : ¬p5 := fun hh => c565 hh h1 h2
    have w2 : b174 := Classical.byContradiction (fun hh => c188 hh w1)
    have w3 : ¬p19 := fun hh => c506 hh h2
    have w4 : ¬p54 := fun hh => c537 w3 hh
    have w5 : ¬b194 := fun hh => c257 w4 hh w0
    have w6 : ¬b193 := fun hh => c253 w5 hh
    have w7 : ¬b192 := fun hh => c250 w6 hh
    have w8 : ¬b191 := fun hh => c247 w7 hh
    have w9 : ¬p20 := fun hh => c560 hh h1 h2
    have w10 : ¬p76 := fun hh => c562 hh h1 h2
    have w11 : b189 := Classical.byContradiction (fun hh => c238 hh w10)
    have w12 : b190 := Classical.byContradiction (fun hh => c242 hh w9 w11)
    have w13 : ¬p74 := fun hh => c245 w8 hh w12
    have w14 : ¬b179 := fun hh => c252 w5 hh
    have w15 : p57 := Classical.byContradiction (fun hh => c516 h0 w13 hh)
    have w16 : ¬b178 := fun hh => c207 w14 w15 hh
    have w17 : p58 := Classical.byContradiction (fun hh => c566 hh w16 h0 h2)
    have w18 : ¬b175 := fun hh => c201 w17 hh w16
    have w19 : ¬p2 := fun hh => c190 hh h0 w18
    exact c192 w19 w2 w18
  have c568 : p47 → ¬p13 → False := by
    intro h0 h1
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w2 : ¬p19 := fun hh => c506 hh h1
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w0
    have w5 : ¬b193 := fun hh => c253 w4 hh
    have w6 : ¬b192 := fun hh => c250 w5 hh
    have w7 : ¬b191 := fun hh => c247 w6 hh
    have w8 : ¬b179 := fun hh => c252 w4 hh
    have w9 : ¬p20 := fun hh => c560 hh h0 h1
    have w10 : p7 := Classical.byContradiction (fun hh => c561 hh w9 w7)
    have w11 : p1 := Classical.byContradiction (fun hh => c559 hh w10 h0 w8)
    have w12 : b116 := Classical.byContradiction (fun hh => c16 w11 hh w1)
    have w13 : ¬p5 := fun hh => c565 hh h0 h1
    have w14 : b174 := Classical.byContradiction (fun hh => c188 hh w13)
    have w15 : p3 := Classical.byContradiction (fun hh => c567 hh h0 h1)
    have w16 : ¬p2 := fun hh => c5 hh w15 w12
    have w17 : p57 := Classical.byContradiction (fun hh => c496 w11 hh w16)
    have w18 : b175 := Classical.byContradiction (fun hh => c192 w16 w14 hh)
    have w19 : ¬b178 := fun hh => c207 w8 w17 hh
    have w20 : ¬p58 := fun hh => c201 hh w18 w19
    have w21 : ¬p62 := fun hh => c538 hh h1 w20
    have w22 : ¬b177 := fun hh => c203 w20 hh w19
    have w23 : ¬p60 := fun hh => c492 hh w20 w16
    have w24 : b176 := Classical.byContradiction (fun hh => c194 hh w21)
    exact c199 w23 w24 w22
  have c569 : ¬p7 → ¬b191 → False := by
    intro h0 h1
    have w0 : ¬p20 := fun hh => c486 hh h0
    exact c561 h0 w0 h1
  have c571 : ¬p58 → ¬p60 → ¬b178 → ¬p13 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬p62 := fun hh => c538 hh h3 h0
    have w1 : ¬b177 := fun hh => c203 h0 hh h2
    have w2 : b176 := Classical.byContradiction (fun hh => c194 hh w0)
    exact c199 h1 w2 w1
  have c572 : p58 → ¬b178 → p3 → ¬p13 → False := by
    intro h0 h1 h2 h3
    have w0 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w1 : ¬b175 := fun hh => c201 h0 hh h1
    have w2 : p1 := Classical.byContradiction (fun hh => c528 h0 hh)
    have w3 : b116 := Classical.byContradiction (fun hh => c16 w2 hh w0)
    have w4 : ¬p5 := fun hh => c558 w2 hh h2 h3
    have w5 : ¬p2 := fun hh => c5 hh h2 w3
    have w6 : b174 := Classical.byContradiction (fun hh => c188 hh w4)
    exact c192 w5 w6 w1
  have c573 : ¬b178 → p3 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w2 : ¬p19 := fun hh => c506 hh h2
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w0
    have w5 : ¬b193 := fun hh => c253 w4 hh
    have w6 : ¬b192 := fun hh => c250 w5 hh
    have w7 : ¬b191 := fun hh => c247 w6 hh
    have w8 : p7 := Classical.byContradiction (fun hh => c569 hh w7)
    have w9 : ¬p58 := fun hh => c572 hh h0 h1 h2
    have w10 : p60 := Classical.byContradiction (fun hh => c571 w9 hh h0 h2)
    have w11 : p6 := Classical.byContradiction (fun hh => c539 hh w10)
    have w12 : p2 := Classical.byContradiction (fun hh => c492 w10 w9 hh)
    have w13 : ¬b118 := fun hh => c12 w11 w8 hh
    have w14 : ¬b116 := fun hh => c5 w12 h1 hh
    have w15 : p1 := Classical.byContradiction (fun hh => c18 hh w13 w1)
    exact c16 w15 w14 w1
  have c574 : p3 → p45 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w2 : ¬p19 := fun hh => c506 hh h2
    have w3 : ¬p54 := fun hh => c537 w2 hh
    have w4 : ¬b194 := fun hh => c257 w3 hh w0
    have w5 : ¬b193 := fun hh => c253 w4 hh
    have w6 : ¬b192 := fun hh => c250 w5 hh
    have w7 : ¬b191 := fun hh => c247 w6 hh
    have w8 : p7 := Classical.byContradiction (fun hh => c569 hh w7)
    have w9 : ¬b179 := fun hh => c252 w4 hh
    have w10 : b178 := Classical.byContradiction (fun hh => c573 hh h0 h2)
    have w11 : ¬p57 := fun hh => c207 w9 hh w10
    have w12 : p6 := Classical.byContradiction (fun hh => c525 hh h1 w11)
    have w13 : ¬b118 := fun hh => c12 w12 w8 hh
    have w14 : p1 := Classical.byContradiction (fun hh => c18 hh w13 w1)
    have w15 : b116 := Classical.byContradiction (fun hh => c16 w14 hh w1)
    have w16 : p2 := Classical.byContradiction (fun hh => c496 w14 w11 hh)
    exact c5 w16 h0 w15
  have c575 : p20 → ¬p13 → False := by
    intro h0 h1
    have w0 : ¬b172 := fun hh => c550 hh
    have w1 : ¬b171 := fun hh => c182 h1 hh w0
    have w2 : ¬b162 := fun hh => c177 w1 hh
    have w3 : ¬b161 := fun hh => c151 w2 h0 hh
    have w4 : p45 := Classical.byContradiction (fun hh => c146 w3 hh)
    have w5 : ¬p3 := fun hh => c574 hh w4 h1
    exact c526 w5 h0
  have c581 : ¬b178 → ¬p3 → ¬p13 → False := by
    intro h0 h1 h2
    have w0 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w1 : p58 := Classical.byContradiction (fun hh => c566 hh h0 h1 h2)
    have w2 : ¬b175 := fun hh => c201 w1 hh h0
    have w3 : p1 := Classical.byContradiction (fun hh => c528 w1 hh)
    have w4 : ¬p2 := fun hh => c190 hh h1 w2
    have w5 : b116 := Classical.byContradiction (fun hh => c16 w3 hh w0)
    have w6 : ¬b174 := fun hh => c192 w4 hh w2
    have w7 : ¬p5 := fun hh => c563 w2 h1 hh w5
    exact c188 w6 w7
  have c582 : ¬p3 → ¬p13 → False := by
    intro h0 h1
    have w0 : ¬b195 := fun hh => c552 hh
    have w1 : ¬p19 := fun hh => c506 hh h1
    have w2 : ¬p54 := fun hh => c537 w1 hh
    have w3 : ¬b194 := fun hh => c257 w2 hh w0
    have w4 : ¬b193 := fun hh => c253 w3 hh
    have w5 : ¬b192 := fun hh => c250 w4 hh
    have w6 : ¬b191 := fun hh => c247 w5 hh
    have w7 : ¬b179 := fun hh => c252 w3 hh
    have w8 : ¬p20 := fun hh => c575 hh h1
    have w9 : ¬p76 := fun hh => c517 hh h0
    have w10 : b189 := Classical.byContradiction (fun hh => c238 hh w9)
    have w11 : b190 := Classical.byContradiction (fun hh => c242 hh w8 w10)
    have w12 : ¬p74 := fun hh => c245 w6 hh w11
    have w13 : p57 := Classical.byContradiction (fun hh => c516 h0 w12 hh)
    have w14 : ¬b178 := fun hh => c207 w7 w13 hh
    exact c581 w14 h0 h1
  have c583 : ¬p13 → False := by
    intro h0
    have w0 : ¬b172 := fun hh => c550 hh
    have w1 : ¬b195 := fun hh => c552 hh
    have w2 : b119 := Classical.byContradiction (fun hh => c544 hh)
    have w3 : ¬p19 := fun hh => c506 hh h0
    have w4 : ¬b171 := fun hh => c182 h0 hh w0
    have w5 : ¬p47 := fun hh => c568 hh h0
    have w6 : ¬p20 := fun hh => c575 hh h0
    have w7 : ¬p54 := fun hh => c537 w3 hh
    have w8 : ¬b170 := fun hh => c178 w4 hh
    have w9 : b163 := Classical.byContradiction (fun hh => c152 hh w5)
    have w10 : p27 := Classical.byContradiction (fun hh => c483 w6 hh)
    have w11 : ¬b194 := fun hh => c257 w7 hh w1
    have w12 : ¬b165 := fun hh => c174 w8 hh
    have w13 : ¬b169 := fun hh => c175 w8 hh
    have w14 : b164 := Classical.byContradiction (fun hh => c157 hh w10 w9)
    have w15 : ¬b179 := fun hh => c252 w11 hh
    have w16 : ¬b193 := fun hh => c253 w11 hh
    have w17 : ¬p36 := fun hh => c160 w12 hh w14
    have w18 : ¬b192 := fun hh => c250 w16 hh
    have w19 : p41 := Classical.byContradiction (fun hh => c482 w17 hh)
    have w20 : ¬b191 := fun hh => c247 w18 hh
    have w21 : ¬b168 := fun hh => c173 w13 w19 hh
    have w22 : p7 := Classical.byContradiction (fun hh => c569 hh w20)
    have w23 : p49 := Classical.byContradiction (fun hh => c168 w21 hh)
    have w24 : p3 := Classical.byContradiction (fun hh => c582 hh h0)
    have w25 : b178 := Classical.byContradiction (fun hh => c573 hh w24 h0)
    have w26 : ¬p57 := fun hh => c207 w15 hh w25
    have w27 : p6 := Classical.byContradiction (fun hh => c502 w23 hh w26)
    have w28 : ¬b118 := fun hh => c12 w27 w22 hh
    have w29 : p1 := Classical.byContradiction (fun hh => c18 hh w28 w2)
    have w30 : b116 := Classical.byContradiction (fun hh => c16 w29 hh w2)
    have w31 : p2 := Classical.byContradiction (fun hh => c496 w29 w26 hh)
    exact c5 w31 w24 w30
  have c593 : p2 → False := by
    intro h0
    have w0 : p13 := Classical.byContradiction (fun hh => c583 hh)
    exact c543 w0 h0
  have c594 : b160 → False := by
    intro h0
    have w0 : p13 := Classical.byContradiction (fun hh => c583 hh)
    have w1 : ¬b172 := fun hh => c550 hh
    exact c180 w0 h0 w1
  have c599 : b159 → False := by
    intro h0
    have w0 : ¬b160 := fun hh => c594 hh
    exact c144 w0 h0
  have c603 : b144 → False := by
    intro h0
    have w0 : ¬b159 := fun hh => c599 hh
    exact c140 w0 h0
  have c604 : b158 → False := by
    intro h0
    have w0 : ¬b159 := fun hh => c599 hh
    exact c141 w0 h0
  have c607 : b150 → False := by
    intro h0
    have w0 : ¬b158 := fun hh => c604 hh
    exact c137 w0 h0
  have c608 : b157 → False := by
    intro h0
    have w0 : ¬b158 := fun hh => c604 hh
    exact c138 w0 h0
  have c610 : b151 → False := by
    intro h0
    have w0 : ¬b157 := fun hh => c608 hh
    exact c134 w0 h0
  have c613 : ¬p20 → b178 → False := by
    intro h0 h1
    have w0 : ¬p10 := fun hh => c546 hh
    have w1 : ¬b195 := fun hh => c552 hh
    have w2 : ¬b151 := fun hh => c610 hh
    have w3 : ¬b150 := fun hh => c607 hh
    have w4 : p27 := Classical.byContradiction (fun hh => c483 h0 hh)
    have w5 : ¬p54 := fun hh => c494 h0 w0 hh
    have w6 : ¬b194 := fun hh => c257 w5 hh w1
    have w7 : ¬b179 := fun hh => c252 w6 hh
    have w8 : ¬p57 := fun hh => c207 w7 hh h1
    have w9 : p28 := Classical.byContradiction (fun hh => c512 hh w8)
    have w10 : ¬p40 := fun hh => c515 hh w8
    have w11 : ¬p41 := fun hh => c118 w2 hh w9
    have w12 : b145 := Classical.byContradiction (fun hh => c99 hh w10)
    have w13 : p36 := Classical.byContradiction (fun hh => c482 hh w11)
    have w14 : b146 := Classical.byContradiction (fun hh => c102 hh w12)
    have w15 : ¬b149 := fun hh => c115 w3 w13 hh
    have w16 : b147 := Classical.byContradiction (fun hh => c105 hh w14)
    have w17 : ¬b148 := fun hh => c112 w15 w4 hh
    exact c109 w17 w9 w16
  have c614 : b178 → False := by
    intro h0
    have w0 : ¬b144 := fun hh => c603 hh
    have w1 : ¬b195 := fun hh => c552 hh
    have w2 : p20 := Classical.byContradiction (fun hh => c613 hh h0)
    have w3 : ¬b143 := fun hh => c97 w0 w2 hh
    have w4 : ¬p33 := fun hh => c92 w3 hh
    have w5 : ¬b142 := fun hh => c93 w3 hh
    have w6 : ¬p54 := fun hh => c530 w4 hh
    have w7 : p35 := Classical.byContradiction (fun hh => c90 w5 hh)
    have w8 : ¬b194 := fun hh => c257 w6 hh w1
    have w9 : p57 := Classical.byContradiction (fun hh => c519 w7 hh)
    have w10 : ¬b179 := fun hh => c252 w8 hh
    exact c207 w10 w9 h0
  have c616 : ¬p1 → False := by
    intro h0
    have w0 : ¬b178 := fun hh => c614 hh
    have w1 : ¬p2 := fun hh => c593 hh
    have w2 : ¬p62 := fun hh => c489 hh h0
    have w3 : ¬p58 := fun hh => c528 hh h0
    have w4 : b176 := Classical.byContradiction (fun hh => c194 hh w2)
    have w5 : ¬b177 := fun hh => c203 w3 hh w0
    have w6 : ¬p60 := fun hh => c492 hh w3 w1
    exact c199 w6 w4 w5
  have c617 : ¬b116 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c616 hh)
    have w1 : b119 := Classical.byContradiction (fun hh => c544 hh)
    exact c16 w0 h0 w1
  have c619 : ¬b115 → False := by
    intro h0
    have w0 : b116 := Classical.byContradiction (fun hh => c617 hh)
    have w1 : ¬p2 := fun hh => c593 hh
    exact c7 w1 h0 w0
  have c620 : ¬p58 → ¬p4 → False := by
    intro h0 h1
    have w0 : ¬p2 := fun hh => c593 hh
    have w1 : ¬b178 := fun hh => c614 hh
    have w2 : ¬p62 := fun hh => c491 h1 hh h0
    have w3 : ¬b177 := fun hh => c203 h0 hh w1
    have w4 : ¬p60 := fun hh => c492 hh h0 w0
    have w5 : b176 := Classical.byContradiction (fun hh => c194 hh w2)
    exact c199 w4 w5 w3
  have c621 : ¬p4 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c593 hh
    have w1 : ¬b178 := fun hh => c614 hh
    have w2 : ¬p59 := fun hh => c531 hh h0
    have w3 : b174 := Classical.byContradiction (fun hh => c187 hh w2)
    have w4 : b175 := Classical.byContradiction (fun hh => c192 w0 w3 hh)
    have w5 : ¬p58 := fun hh => c201 hh w4 w1
    exact c620 w5 h0
  have c622 : p5 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c621 hh)
    have w1 : b115 := Classical.byContradiction (fun hh => c619 hh)
    exact c3 w1 w0 h0
  have c624 : ¬b174 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c622 hh
    exact c188 h0 w0
  have c628 : ¬b175 → False := by
    intro h0
    have w0 : b174 := Classical.byContradiction (fun hh => c624 hh)
    have w1 : ¬p2 := fun hh => c593 hh
    exact c192 w1 w0 h0
  have c633 : p58 → False := by
    intro h0
    have w0 : b175 := Classical.byContradiction (fun hh => c628 hh)
    have w1 : ¬b178 := fun hh => c614 hh
    exact c201 h0 w0 w1
  have c638 : b177 → False := by
    intro h0
    have w0 : ¬p58 := fun hh => c633 hh
    have w1 : ¬b178 := fun hh => c614 hh
    exact c203 w0 h0 w1
  have c639 : p60 → False := by
    intro h0
    have w0 : ¬p58 := fun hh => c633 hh
    have w1 : ¬p2 := fun hh => c593 hh
    exact c492 h0 w0 w1
  have c641 : p63 → False := by
    intro h0
    have w0 : ¬p58 := fun hh => c633 hh
    have w1 : p13 := Classical.byContradiction (fun hh => c583 hh)
    have w2 : ¬p5 := fun hh => c622 hh
    exact c536 w1 w0 h0 w2
  have c644 : b176 → False := by
    intro h0
    have w0 : ¬b177 := fun hh => c638 hh
    have w1 : ¬p60 := fun hh => c639 hh
    exact c199 w1 h0 w0
  have c646 : False := by
    have w0 : ¬b176 := fun hh => c644 hh
    have w1 : ¬p63 := fun hh => c641 hh
    exact c195 w0 w1
  exact c646

private theorem ar2_3_356 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_357 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_3_361 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_3_362 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ((r3 + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_364 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_3_365 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_3_366 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_368 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_3_369 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_3_370 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -1) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_372 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -3) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_3_376 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar2_3_381 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_382 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_383 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_386 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_388 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_391 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) → ¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → False := by omega
private theorem ar2_3_392 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_3_393 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_395 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_3_396 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2)) ≤ -2) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4) → False := by omega
private theorem ar2_3_397 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r3 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar2_3_398 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_3_400 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_401 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(r1 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_3_402 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r3)) ≤ 0) → ((r3 + (-1 * r2)) ≤ 0) → ¬((k + (2 * r1) + (-1 * r2)) ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_3_403 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_3_405 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_406 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬(r1 ≤ 0) → False := by omega
private theorem ar2_3_407 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_3_408 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ¬(r1 ≤ 0) → False := by omega
private theorem ar2_3_409 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → False := by omega
private theorem ar2_3_410 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬(r1 ≤ 0) → ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → False := by omega
private theorem ar2_3_412 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≥ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_415 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar2_3_416 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≤ 0) → ¬((r1 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_3_417 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r1 + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_418 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_3_419 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_3_420 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
theorem u2_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r0 ≤ 0) then (¬((((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ -1)) ∧ (¬(r1 ≤ 0))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((k + r1 + r3 + r2) % 2) = 0) then (((k + r1 + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else (if ((k + r1 + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((k + r1 + (-1 * r3)) ≤ -1) ∧ (¬(((3 * k) + (-1 * r2)) ≤ 0))) else ((¬(((3 * k) + (-1 * r2)) ≤ 0)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((k + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 0))) else (if ((r1 + k + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) else ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((k + (2 * r3) + (-1 * r2)) ≤ 1)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) then (((2 * r0) + r2 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -3) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0))))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + r3 + k + r2) % 2) = 0) then (((r1 + r3 + k + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 0))) else (if ((r1 + r3 + k + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + r3 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 0)) ∧ (if (r3 ≤ 2) then (¬((r1 + (-1 * k) + r2) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r3 + r2 + k) % 2) = 0))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r2)) ≤ -2) then (¬(((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -1)) else ((¬((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -5))))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r0 ≤ 0)
  let p11 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p12 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p13 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p14 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p15 : Prop := ((r1 + (-1 * r2)) ≥ -1)
  let p16 : Prop := (r1 ≤ 0)
  let p17 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p18 : Prop := (((k + r1 + r3 + r2) % 2) = 0)
  let p19 : Prop := ((k + r1 + r3 + (-1 * r2)) ≤ -2)
  let p20 : Prop := ((k + (-1 * r2)) ≤ 1)
  let p21 : Prop := (((2 * k) + (-1 * r2)) ≤ 0)
  let p22 : Prop := ((k + r1 + r3 + (-1 * r2)) ≤ 0)
  let p23 : Prop := ((k + r1 + (-1 * r3)) ≤ -1)
  let p24 : Prop := (((3 * k) + (-1 * r2)) ≤ 0)
  let p25 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p26 : Prop := ((k + (-1 * r3) + r2) ≤ 1)
  let p27 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p28 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p29 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p30 : Prop := (((r1 + r3 + r2 + k) % 2) = 0)
  let p31 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p32 : Prop := (((r1 + k + r3 + r2) % 2) = 0)
  let p33 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ -2)
  let p34 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p35 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ 0)
  let p36 : Prop := ((r1 + k + (-1 * r3)) ≤ -1)
  let p37 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p38 : Prop := (((2 * k) + (-1 * r3)) ≤ 2)
  let p39 : Prop := ((r1 + (-1 * r3) + r2) ≤ 1)
  let p40 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p41 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p42 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p43 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p44 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p45 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p46 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 1)
  let p47 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p48 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p49 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9)
  let p50 : Prop := (((2 * r0) + r2 + (-1 * r1)) ≤ 3)
  let p51 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p52 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p53 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p54 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p55 : Prop := (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4)
  let p56 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p57 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p58 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p59 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -3)
  let p60 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ 0)
  let p61 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p62 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p63 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p64 : Prop := ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p65 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 2)
  let p66 : Prop := (r0 ≤ 1)
  let p67 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p68 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p69 : Prop := (((2 * k) + (-1 * r2)) ≤ 1)
  let p70 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p71 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p72 : Prop := (r2 ≤ 1)
  let p73 : Prop := (r2 ≤ 0)
  let p74 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p75 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p76 : Prop := ((k + r2 + (-1 * r3)) ≤ 0)
  let p77 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p78 : Prop := (((r1 + r3 + k + r2) % 2) = 0)
  let p79 : Prop := ((r1 + r3 + k + (-1 * r2)) ≤ -2)
  let p80 : Prop := ((r1 + r3 + k + (-1 * r2)) ≤ 0)
  let p81 : Prop := ((r1 + r3 + (-1 * k)) ≤ -1)
  let p82 : Prop := (r3 ≤ 2)
  let p83 : Prop := ((r1 + (-1 * k) + r2) ≤ 1)
  let p84 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1)
  let p85 : Prop := ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p86 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p87 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4)
  let p88 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0)
  let p89 : Prop := ((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 2)
  let p90 : Prop := ((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p91 : Prop := ((k + (-1 * r0) + (-1 * r2)) ≤ -2)
  let p92 : Prop := (((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -1)
  let p93 : Prop := ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p94 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -5)
  let b95 : Prop := ((¬p4) ∨ (¬p5))
  let b96 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b95))
  let b97 : Prop := ((¬p8) ∨ (¬p9))
  let b98 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b97))
  let b99 : Prop := ((p1) ∧ (b96) ∨ ¬(p1) ∧ (b98))
  let b100 : Prop := ((¬p15) ∧ (¬p16))
  let b101 : Prop := ((¬p14) ∧ (b100))
  let b102 : Prop := ((p13) ∧ (b101))
  let b103 : Prop := ((p12) ∧ (b102))
  let b104 : Prop := ((p11) ∧ (b103))
  let b105 : Prop := ((p20) ∧ (¬p21))
  let b106 : Prop := ((p19) ∧ (b105))
  let b107 : Prop := ((p23) ∧ (¬p24))
  let b108 : Prop := ((p20) ∧ (b107))
  let b109 : Prop := ((p25) ∧ (¬p26) ∨ ¬(p25) ∧ (¬p27))
  let b110 : Prop := ((¬p24) ∧ (b109))
  let b111 : Prop := ((p22) ∧ (b108) ∨ ¬(p22) ∧ (b110))
  let b112 : Prop := ((p18) ∧ (b106) ∨ ¬(p18) ∧ (b111))
  let b113 : Prop := ((p17) ∧ (b112))
  let b114 : Prop := ((¬p30) ∧ (¬p16))
  let b115 : Prop := ((p29) ∧ (b114))
  let b116 : Prop := ((p11) ∧ (b115))
  let b117 : Prop := ((p28) ∧ (b116))
  let b118 : Prop := ((p20) ∧ (¬p34))
  let b119 : Prop := ((p33) ∧ (b118))
  let b120 : Prop := ((p36) ∧ (¬p37))
  let b121 : Prop := ((p20) ∧ (b120))
  let b122 : Prop := ((p38) ∧ (¬p39) ∨ ¬(p38) ∧ (¬p27))
  let b123 : Prop := ((¬p37) ∧ (b122))
  let b124 : Prop := ((p35) ∧ (b121) ∨ ¬(p35) ∧ (b123))
  let b125 : Prop := ((p32) ∧ (b119) ∨ ¬(p32) ∧ (b124))
  let b126 : Prop := ((p28) ∧ (b125))
  let b127 : Prop := ((p12) ∧ (b126))
  let b128 : Prop := ((p31) ∧ (b127))
  let b129 : Prop := ((¬p43) ∧ (¬p16))
  let b130 : Prop := ((p42) ∧ (b129))
  let b131 : Prop := ((p41) ∧ (b130))
  let b132 : Prop := ((p40) ∧ (b131))
  let b133 : Prop := ((b128) ∨ (b132))
  let b134 : Prop := ((b117) ∨ (b133))
  let b135 : Prop := ((b113) ∨ (b134))
  let b136 : Prop := ((b104) ∨ (b135))
  let b137 : Prop := ((¬p45) ∨ (¬p2))
  let b138 : Prop := ((p5) ∧ (¬p44) ∨ ¬(p5) ∧ (b137))
  let b139 : Prop := ((p28) ∧ (p46))
  let b140 : Prop := ((p51) ∧ (p52))
  let b141 : Prop := ((p49) ∧ (p50) ∨ ¬(p49) ∧ (b140))
  let b142 : Prop := ((¬p48) ∨ (b141))
  let b143 : Prop := ((p47) ∧ (b142))
  let b144 : Prop := ((¬p54) ∨ (p55))
  let b145 : Prop := ((p53) ∧ (b144))
  let b146 : Prop := ((¬p58) ∨ (¬p4))
  let b147 : Prop := ((p57) ∧ (¬p45) ∨ ¬(p57) ∧ (b146))
  let b148 : Prop := ((¬p61) ∨ (¬p62))
  let b149 : Prop := ((p59) ∧ (¬p60) ∨ ¬(p59) ∧ (b148))
  let b150 : Prop := ((p56) ∧ (b147) ∨ ¬(p56) ∧ (b149))
  let b151 : Prop := ((p40) ∧ (b150))
  let b152 : Prop := ((¬p64) ∧ (¬p65))
  let b153 : Prop := ((p63) ∧ (b152))
  let b154 : Prop := ((p69) ∧ (¬p21))
  let b155 : Prop := ((¬p70) ∧ (¬p71))
  let b156 : Prop := ((p68) ∧ (b154) ∨ ¬(p68) ∧ (b155))
  let b157 : Prop := ((p67) ∧ (b156))
  let b158 : Prop := ((p72) ∧ (¬p73))
  let b159 : Prop := ((¬p74) ∧ (¬p71))
  let b160 : Prop := ((p14) ∧ (b158) ∨ ¬(p14) ∧ (b159))
  let b161 : Prop := ((p12) ∧ (b160))
  let b162 : Prop := ((p11) ∧ (b161))
  let b163 : Prop := ((p75) ∧ (¬p76))
  let b164 : Prop := ((¬p77) ∧ (¬p16))
  let b165 : Prop := ((p43) ∧ (b163) ∨ ¬(p43) ∧ (b164))
  let b166 : Prop := ((p41) ∧ (b165))
  let b167 : Prop := ((b162) ∨ (b166))
  let b168 : Prop := ((b157) ∨ (b167))
  let b169 : Prop := ((p66) ∧ (b168))
  let b170 : Prop := ((p79) ∧ (b118))
  let b171 : Prop := ((p81) ∧ (¬p37))
  let b172 : Prop := ((p20) ∧ (b171))
  let b173 : Prop := ((p82) ∧ (¬p83) ∨ ¬(p82) ∧ (¬p84))
  let b174 : Prop := ((¬p37) ∧ (b173))
  let b175 : Prop := ((p80) ∧ (b172) ∨ ¬(p80) ∧ (b174))
  let b176 : Prop := ((p78) ∧ (b170) ∨ ¬(p78) ∧ (b175))
  let b177 : Prop := ((p67) ∧ (b176))
  let b178 : Prop := ((p29) ∧ (¬p30))
  let b179 : Prop := ((p11) ∧ (b178))
  let b180 : Prop := ((p28) ∧ (b179))
  let b181 : Prop := ((¬p85) ∧ (¬p71))
  let b182 : Prop := ((¬p43) ∧ (b181))
  let b183 : Prop := ((p42) ∧ (b182))
  let b184 : Prop := ((p40) ∧ (b183))
  let b185 : Prop := ((b180) ∨ (b184))
  let b186 : Prop := ((b177) ∨ (b185))
  let b187 : Prop := ((p66) ∧ (b186))
  let b188 : Prop := ((¬p58) ∨ (¬p90))
  let b189 : Prop := ((p88) ∧ (¬p89) ∨ ¬(p88) ∧ (b188))
  let b190 : Prop := ((¬p93) ∨ (¬p94))
  let b191 : Prop := ((p91) ∧ (¬p92) ∨ ¬(p91) ∧ (b190))
  let b192 : Prop := ((p87) ∧ (b189) ∨ ¬(p87) ∧ (b191))
  let b193 : Prop := ((p28) ∧ (b192))
  let b194 : Prop := ((p86) ∧ (b193))
  let b195 : Prop := ((b187) ∨ (b194))
  let b196 : Prop := ((b169) ∨ (b195))
  let b197 : Prop := ((b153) ∨ (b196))
  let b198 : Prop := ((b151) ∨ (b197))
  let b199 : Prop := ((b145) ∨ (b198))
  let b200 : Prop := ((b143) ∨ (b199))
  let b201 : Prop := ((b139) ∨ (b200))
  let b202 : Prop := ((b138) ∨ (b201))
  let b203 : Prop := ((p10) ∧ (¬b136) ∨ ¬(p10) ∧ (b202))
  let b204 : Prop := ((¬b99) ∨ (b203))
  simp only [ite_prop_iff_or]
  change b204
  apply Classical.byContradiction
  intro bad
  have c3 : b95 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b96 → False := gateRule1 p2 p3 b95
  have c7 : ¬p2 → ¬b95 → b96 → False := gateRule2 p2 p3 b95
  have c10 : b97 → p8 → p9 → False := gateRule0 p8 p9
  have c12 : p6 → p7 → b98 → False := gateRule1 p6 p7 b97
  have c14 : ¬p6 → ¬b97 → b98 → False := gateRule2 p6 p7 b97
  have c16 : p1 → ¬b96 → b99 → False := gateRule3 p1 b96 b98
  have c18 : ¬p1 → ¬b98 → b99 → False := gateRule4 p1 b96 b98
  have c19 : b100 → p15 → False := gateRule24 p15 p16
  have c20 : b100 → p16 → False := gateRule9 p15 p16
  have c23 : b101 → ¬b100 → False := gateRule25 p14 b100
  have c26 : b102 → ¬b101 → False := gateRule7 p13 b101
  have c28 : b103 → ¬p12 → False := gateRule5 p12 b102
  have c29 : b103 → ¬b102 → False := gateRule7 p12 b102
  have c32 : b104 → ¬b103 → False := gateRule7 p11 b103
  have c61 : b113 → ¬p17 → False := gateRule5 p17 b112
  have c65 : b114 → p16 → False := gateRule9 p30 p16
  have c67 : b115 → ¬p29 → False := gateRule5 p29 b114
  have c68 : b115 → ¬b114 → False := gateRule7 p29 b114
  have c71 : b116 → ¬b115 → False := gateRule7 p11 b115
  have c73 : b117 → ¬p28 → False := gateRule5 p28 b116
  have c74 : b117 → ¬b116 → False := gateRule7 p28 b116
  have c79 : b119 → ¬p33 → False := gateRule5 p33 b118
  have c92 : b123 → p37 → False := gateRule8 p37 b122
  have c98 : ¬p35 → ¬b123 → b124 → False := gateRule4 p35 b121 b123
  have c100 : p32 → ¬b119 → b125 → False := gateRule3 p32 b119 b124
  have c102 : ¬p32 → ¬b124 → b125 → False := gateRule4 p32 b119 b124
  have c103 : b126 → ¬p28 → False := gateRule5 p28 b125
  have c104 : b126 → ¬b125 → False := gateRule7 p28 b125
  have c106 : b127 → ¬p12 → False := gateRule5 p12 b126
  have c107 : b127 → ¬b126 → False := gateRule7 p12 b126
  have c110 : b128 → ¬b127 → False := gateRule7 p31 b127
  have c113 : b129 → p16 → False := gateRule9 p43 p16
  have c115 : b130 → ¬p42 → False := gateRule5 p42 b129
  have c116 : b130 → ¬b129 → False := gateRule7 p42 b129
  have c119 : b131 → ¬b130 → False := gateRule7 p41 b130
  have c122 : b132 → ¬b131 → False := gateRule7 p40 b131
  have c126 : b133 → ¬b128 → ¬b132 → False := gateRule10 b128 b132
  have c129 : b134 → ¬b117 → ¬b133 → False := gateRule10 b117 b133
  have c132 : b135 → ¬b113 → ¬b134 → False := gateRule10 b113 b134
  have c135 : b136 → ¬b104 → ¬b135 → False := gateRule10 b104 b135
  have c136 : ¬b137 → ¬p45 → False := gateRule11 p45 p2
  have c137 : ¬b137 → ¬p2 → False := gateRule12 p45 p2
  have c141 : ¬p5 → b137 → ¬b138 → False := gateRule13 p5 p44 b137
  have c153 : ¬b142 → ¬p48 → False := gateRule14 p48 b141
  have c158 : ¬b143 → p47 → b142 → False := gateRule15 p47 b142
  have c159 : ¬b144 → ¬p54 → False := gateRule14 p54 p55
  have c164 : ¬b145 → p53 → b144 → False := gateRule15 p53 b144
  have c166 : ¬b146 → ¬p4 → False := gateRule12 p58 p4
  have c170 : ¬p57 → b146 → ¬b147 → False := gateRule13 p57 p45 b146
  have c172 : ¬b148 → ¬p61 → False := gateRule11 p61 p62
  have c177 : ¬p59 → b148 → ¬b149 → False := gateRule13 p59 p60 b148
  have c179 : p56 → b147 → ¬b150 → False := gateRule16 p56 b147 b149
  have c181 : ¬p56 → b149 → ¬b150 → False := gateRule17 p56 b147 b149
  have c185 : ¬b151 → p40 → b150 → False := gateRule15 p40 b150
  have c301 : ¬b188 → ¬p90 → False := gateRule12 p58 p90
  have c305 : ¬p88 → b188 → ¬b189 → False := gateRule13 p88 p89 b188
  have c307 : ¬b190 → ¬p93 → False := gateRule11 p93 p94
  have c312 : ¬p91 → b190 → ¬b191 → False := gateRule13 p91 p92 b190
  have c314 : p87 → b189 → ¬b192 → False := gateRule16 p87 b189 b191
  have c316 : ¬p87 → b191 → ¬b192 → False := gateRule17 p87 b189 b191
  have c320 : ¬b193 → p28 → b192 → False := gateRule15 p28 b192
  have c323 : ¬b194 → p86 → b193 → False := gateRule15 p86 b193
  have c325 : ¬b195 → b194 → False := gateRule19 b187 b194
  have c328 : ¬b196 → b195 → False := gateRule19 b169 b195
  have c331 : ¬b197 → b196 → False := gateRule19 b153 b196
  have c333 : ¬b198 → b151 → False := gateRule18 b151 b197
  have c334 : ¬b198 → b197 → False := gateRule19 b151 b197
  have c336 : ¬b199 → b145 → False := gateRule18 b145 b198
  have c337 : ¬b199 → b198 → False := gateRule19 b145 b198
  have c339 : ¬b200 → b143 → False := gateRule18 b143 b199
  have c340 : ¬b200 → b199 → False := gateRule19 b143 b199
  have c343 : ¬b201 → b200 → False := gateRule19 b139 b200
  have c345 : ¬b202 → b138 → False := gateRule18 b138 b201
  have c346 : ¬b202 → b201 → False := gateRule19 b138 b201
  have c348 : p10 → ¬b136 → ¬b203 → False := gateRule20 p10 b136 b202
  have c350 : ¬p10 → b202 → ¬b203 → False := gateRule13 p10 b136 b202
  have c352 : ¬b204 → ¬b99 → False := gateRule14 b99 b203
  have c353 : ¬b204 → b203 → False := gateRule21 b99 b203
  have c355 : b204 → False := bad
  have c356 : ¬p3 → p45 → False := ar2_3_356 k r0 r1 r2 r3 dom
  have c357 : ¬p40 → ¬p28 → False := ar2_3_357 k r0 r1 r2 r3 dom
  have c361 : p54 → ¬p9 → ¬p10 → False := ar2_3_361 k r0 r1 r2 r3 dom
  have c362 : p12 → p28 → ¬p1 → False := ar2_3_362 k r0 r1 r2 r3 dom
  have c364 : p17 → False := ar2_3_364 k r0 r1 r2 r3 dom
  have c365 : p61 → ¬p8 → False := ar2_3_365 k r0 r1 r2 r3 dom
  have c366 : p56 → ¬p1 → False := ar2_3_366 k r0 r1 r2 r3 dom
  have c368 : ¬p6 → p59 → False := ar2_3_368 k r0 r1 r2 r3 dom
  have c369 : ¬p3 → p5 → False := ar2_3_369 k r0 r1 r2 r3 dom
  have c370 : ¬p53 → p61 → False := ar2_3_370 k r0 r1 r2 r3 dom
  have c372 : p59 → ¬p2 → ¬p56 → False := ar2_3_372 k r0 r1 r2 r3 dom
  have c376 : p61 → ¬p42 → False := ar2_3_376 k r0 r1 r2 r3 dom
  have c381 : p61 → ¬p56 → ¬p4 → False := ar2_3_381 k r0 r1 r2 r3 dom
  have c382 : ¬p2 → p57 → False := ar2_3_382 k r0 r1 r2 r3 dom
  have c383 : p10 → p1 → ¬p4 → False := ar2_3_383 k r0 r1 r2 r3 dom
  have c386 : ¬p86 → ¬p2 → p1 → False := ar2_3_386 k r0 r1 r2 r3 dom
  have c388 : p90 → ¬p4 → False := ar2_3_388 k r0 r1 r2 r3 dom
  have c391 : p93 → ¬p29 → False := ar2_3_391 k r0 r1 r2 r3 dom
  have c392 : p16 → p5 → False := ar2_3_392 k r0 r1 r2 r3 dom
  have c393 : p93 → ¬p87 → ¬p4 → False := ar2_3_393 k r0 r1 r2 r3 dom
  have c395 : ¬p2 → p88 → False := ar2_3_395 k r0 r1 r2 r3 dom
  have c396 : p91 → ¬p2 → ¬p87 → False := ar2_3_396 k r0 r1 r2 r3 dom
  have c397 : p33 → False := ar2_3_397 k r0 r1 r2 r3 dom
  have c398 : p35 → False := ar2_3_398 k r0 r1 r2 r3 dom
  have c400 : p10 → p2 → False := ar2_3_400 k r0 r1 r2 r3 dom
  have c401 : p10 → ¬p16 → ¬p5 → False := ar2_3_401 k r0 r1 r2 r3 dom
  have c402 : p10 → p12 → p28 → ¬p37 → ¬p5 → False := ar2_3_402 k r0 r1 r2 r3 dom
  have c403 : ¬p40 → p45 → ¬p5 → False := ar2_3_403 k r0 r1 r2 r3 dom
  have c405 : ¬p7 → p45 → False := ar2_3_405 k r0 r1 r2 r3 dom
  have c406 : p42 → ¬p9 → ¬p16 → False := ar2_3_406 k r0 r1 r2 r3 dom
  have c407 : p42 → ¬p8 → False := ar2_3_407 k r0 r1 r2 r3 dom
  have c408 : p10 → ¬p7 → ¬p16 → False := ar2_3_408 k r0 r1 r2 r3 dom
  have c409 : ¬p8 → p29 → False := ar2_3_409 k r0 r1 r2 r3 dom
  have c410 : ¬p9 → ¬p16 → p29 → False := ar2_3_410 k r0 r1 r2 r3 dom
  have c412 : p12 → ¬p15 → ¬p1 → False := ar2_3_412 k r0 r1 r2 r3 dom
  have c415 : ¬p6 → p91 → False := ar2_3_415 k r0 r1 r2 r3 dom
  have c416 : ¬p47 → ¬p86 → False := ar2_3_416 k r0 r1 r2 r3 dom
  have c417 : ¬p6 → ¬p86 → p54 → False := ar2_3_417 k r0 r1 r2 r3 dom
  have c418 : p87 → ¬p1 → False := ar2_3_418 k r0 r1 r2 r3 dom
  have c419 : ¬p53 → ¬p6 → p48 → False := ar2_3_419 k r0 r1 r2 r3 dom
  have c420 : ¬p7 → p5 → False := ar2_3_420 k r0 r1 r2 r3 dom
  have c421 : ¬b99 → False := by
    intro h0
    have w0 : ¬b204 := fun hh => c355 hh
    exact c352 w0 h0
  have c422 : b203 → False := by
    intro h0
    have w0 : ¬b204 := fun hh => c355 hh
    exact c353 w0 h0
  have c423 : b113 → False := by
    intro h0
    have w0 : ¬p17 := fun hh => c364 hh
    exact c61 h0 w0
  have c424 : b119 → False := by
    intro h0
    have w0 : ¬p33 := fun hh => c397 hh
    exact c79 h0 w0
  have c425 : p1 → p5 → p10 → False := by
    intro h0 h1 h2
    have w0 : b99 := Classical.byContradiction (fun hh => c421 hh)
    have w1 : ¬p2 := fun hh => c400 h2 hh
    have w2 : b96 := Classical.byContradiction (fun hh => c16 h0 hh w0)
    have w3 : p4 := Classical.byContradiction (fun hh => c383 h2 h0 hh)
    have w4 : b95 := Classical.byContradiction (fun hh => c7 w1 hh w2)
    exact c3 w4 w3 h1
  have c426 : ¬p16 → ¬b97 → p10 → False := by
    intro h0 h1 h2
    have w0 : b99 := Classical.byContradiction (fun hh => c421 hh)
    have w1 : p5 := Classical.byContradiction (fun hh => c401 h2 h0 hh)
    have w2 : p7 := Classical.byContradiction (fun hh => c408 h2 hh h0)
    have w3 : ¬p1 := fun hh => c425 hh w1 h2
    have w4 : b98 := Classical.byContradiction (fun hh => c18 w3 hh w0)
    have w5 : ¬p6 := fun hh => c12 hh w2 w4
    exact c14 w5 h1 w4
  have c427 : p16 → ¬p37 → p28 → p10 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬b203 := fun hh => c422 hh
    have w1 : ¬b113 := fun hh => c423 hh
    have w2 : b136 := Classical.byContradiction (fun hh => c348 h3 hh w0)
    have w3 : ¬b114 := fun hh => c65 hh h0
    have w4 : ¬b129 := fun hh => c113 hh h0
    have w5 : ¬p5 := fun hh => c392 h0 hh
    have w6 : ¬b115 := fun hh => c68 hh w3
    have w7 : ¬b130 := fun hh => c116 hh w4
    have w8 : ¬p12 := fun hh => c402 h3 hh h2 h1 w5
    have w9 : ¬b116 := fun hh => c71 hh w6
    have w10 : ¬b131 := fun hh => c119 hh w7
    have w11 : ¬b103 := fun hh => c28 hh w8
    have w12 : ¬b127 := fun hh => c106 hh w8
    have w13 : ¬b117 := fun hh => c74 hh w9
    have w14 : ¬b132 := fun hh => c122 hh w10
    have w15 : ¬b104 := fun hh => c32 hh w11
    have w16 : ¬b128 := fun hh => c110 hh w12
    have w17 : b135 := Classical.byContradiction (fun hh => c135 w2 w15 hh)
    have w18 : ¬b133 := fun hh => c126 hh w16 w14
    have w19 : b134 := Classical.byContradiction (fun hh => c132 w17 w1 hh)
    exact c129 w19 w13 w18
  have c428 : ¬p16 → p29 → p8 → p10 → False := by
    intro h0 h1 h2 h3
    have w0 : p9 := Classical.byContradiction (fun hh => c410 hh h0 h1)
    have w1 : b97 := Classical.byContradiction (fun hh => c426 h0 hh h3)
    exact c10 w1 h2 w0
  have c430 : p16 → p28 → p10 → False := by
    intro h0 h1 h2
    have w0 : ¬b203 := fun hh => c422 hh
    have w1 : ¬p35 := fun hh => c398 hh
    have w2 : ¬b113 := fun hh => c423 hh
    have w3 : ¬b119 := fun hh => c424 hh
    have w4 : b136 := Classical.byContradiction (fun hh => c348 h2 hh w0)
    have w5 : ¬b100 := fun hh => c20 hh h0
    have w6 : ¬b114 := fun hh => c65 hh h0
    have w7 : ¬b129 := fun hh => c113 hh h0
    have w8 : p37 := Classical.byContradiction (fun hh => c427 h0 hh h1 h2)
    have w9 : ¬b101 := fun hh => c23 hh w5
    have w10 : ¬b115 := fun hh => c68 hh w6
    have w11 : ¬b130 := fun hh => c116 hh w7
    have w12 : ¬b123 := fun hh => c92 hh w8
    have w13 : ¬b102 := fun hh => c26 hh w9
    have w14 : ¬b116 := fun hh => c71 hh w10
    have w15 : ¬b131 := fun hh => c119 hh w11
    have w16 : ¬b124 := fun hh => c98 w1 w12 hh
    have w17 : ¬b103 := fun hh => c29 hh w13
    have w18 : ¬b117 := fun hh => c74 hh w14
    have w19 : ¬b132 := fun hh => c122 hh w15
    have w20 : ¬b104 := fun hh => c32 hh w17
    have w21 : b135 := Classical.byContradiction (fun hh => c135 w4 w20 hh)
    have w22 : b134 := Classical.byContradiction (fun hh => c132 w21 w2 hh)
    have w23 : b133 := Classical.byContradiction (fun hh => c129 w22 w18 hh)
    have w24 : b128 := Classical.byContradiction (fun hh => c126 w23 hh w19)
    have w25 : b127 := Classical.byContradiction (fun hh => c110 w24 hh)
    have w26 : b126 := Classical.byContradiction (fun hh => c107 w25 hh)
    have w27 : b125 := Classical.byContradiction (fun hh => c104 w26 hh)
    have w28 : ¬p32 := fun hh => c100 hh w3 w27
    exact c102 w28 w16 w27
  have c431 : p42 → b97 → ¬p16 → False := by
    intro h0 h1 h2
    have w0 : p8 := Classical.byContradiction (fun hh => c407 h0 hh)
    have w1 : p9 := Classical.byContradiction (fun hh => c406 h0 hh h2)
    exact c10 h1 w0 w1
  have c432 : p29 → ¬p16 → p10 → False := by
    intro h0 h1 h2
    have w0 : p8 := Classical.byContradiction (fun hh => c409 hh h0)
    exact c428 h1 h0 w0 h2
  have c433 : p28 → p10 → False := by
    intro h0 h1
    have w0 : ¬b203 := fun hh => c422 hh
    have w1 : ¬b113 := fun hh => c423 hh
    have w2 : b136 := Classical.byContradiction (fun hh => c348 h1 hh w0)
    have w3 : ¬p16 := fun hh => c430 hh h0 h1
    have w4 : p5 := Classical.byContradiction (fun hh => c401 h1 w3 hh)
    have w5 : b97 := Classical.byContradiction (fun hh => c426 w3 hh h1)
    have w6 : ¬p1 := fun hh => c425 hh w4 h1
    have w7 : ¬p42 := fun hh => c431 hh w5 w3
    have w8 : ¬p12 := fun hh => c362 hh h0 w6
    have w9 : ¬b130 := fun hh => c115 hh w7
    have w10 : ¬b103 := fun hh => c28 hh w8
    have w11 : ¬b127 := fun hh => c106 hh w8
    have w12 : ¬b131 := fun hh => c119 hh w9
    have w13 : ¬b104 := fun hh => c32 hh w10
    have w14 : ¬b128 := fun hh => c110 hh w11
    have w15 : ¬b132 := fun hh => c122 hh w12
    have w16 : b135 := Classical.byContradiction (fun hh => c135 w2 w13 hh)
    have w17 : ¬b133 := fun hh => c126 hh w14 w15
    have w18 : b134 := Classical.byContradiction (fun hh => c132 w16 w1 hh)
    have w19 : b117 := Classical.byContradiction (fun hh => c129 w18 hh w17)
    have w20 : b116 := Classical.byContradiction (fun hh => c74 w19 hh)
    have w21 : ¬p29 := fun hh => c432 hh w3 h1
    have w22 : b115 := Classical.byContradiction (fun hh => c71 w20 hh)
    exact c67 w22 w21
  have c434 : ¬p16 → p10 → False := by
    intro h0 h1
    have w0 : ¬b203 := fun hh => c422 hh
    have w1 : ¬b113 := fun hh => c423 hh
    have w2 : ¬p28 := fun hh => c433 hh h1
    have w3 : ¬b126 := fun hh => c103 hh w2
    have w4 : ¬b127 := fun hh => c107 hh w3
    have w5 : ¬b128 := fun hh => c110 hh w4
    have w6 : ¬b117 := fun hh => c73 hh w2
    have w7 : b136 := Classical.byContradiction (fun hh => c348 h1 hh w0)
    have w8 : p5 := Classical.byContradiction (fun hh => c401 h1 h0 hh)
    have w9 : b97 := Classical.byContradiction (fun hh => c426 h0 hh h1)
    have w10 : ¬p1 := fun hh => c425 hh w8 h1
    have w11 : ¬p42 := fun hh => c431 hh w9 h0
    have w12 : ¬b130 := fun hh => c115 hh w11
    have w13 : ¬b131 := fun hh => c119 hh w12
    have w14 : ¬b132 := fun hh => c122 hh w13
    have w15 : ¬b133 := fun hh => c126 hh w5 w14
    have w16 : ¬b134 := fun hh => c129 hh w6 w15
    have w17 : ¬b135 := fun hh => c132 hh w1 w16
    have w18 : b104 := Classical.byContradiction (fun hh => c135 w7 hh w17)
    have w19 : b103 := Classical.byContradiction (fun hh => c32 w18 hh)
    have w20 : p12 := Classical.byContradiction (fun hh => c28 w19 hh)
    have w21 : b102 := Classical.byContradiction (fun hh => c29 w19 hh)
    have w22 : p15 := Classical.byContradiction (fun hh => c412 w20 hh w10)
    have w23 : b101 := Classical.byContradiction (fun hh => c26 w21 hh)
    have w24 : ¬b100 := fun hh => c19 hh w22
    exact c23 w23 w24
  have c435 : p10 → False := by
    intro h0
    have w0 : ¬b203 := fun hh => c422 hh
    have w1 : ¬b113 := fun hh => c423 hh
    have w2 : b136 := Classical.byContradiction (fun hh => c348 h0 hh w0)
    have w3 : ¬p28 := fun hh => c433 hh h0
    have w4 : ¬b117 := fun hh => c73 hh w3
    have w5 : ¬b126 := fun hh => c103 hh w3
    have w6 : ¬b127 := fun hh => c107 hh w5
    have w7 : ¬b128 := fun hh => c110 hh w6
    have w8 : p16 := Classical.byContradiction (fun hh => c434 hh h0)
    have w9 : ¬b100 := fun hh => c20 hh w8
    have w10 : ¬b129 := fun hh => c113 hh w8
    have w11 : ¬b101 := fun hh => c23 hh w9
    have w12 : ¬b130 := fun hh => c116 hh w10
    have w13 : ¬b102 := fun hh => c26 hh w11
    have w14 : ¬b131 := fun hh => c119 hh w12
    have w15 : ¬b103 := fun hh => c29 hh w13
    have w16 : ¬b132 := fun hh => c122 hh w14
    have w17 : ¬b104 := fun hh => c32 hh w15
    have w18 : ¬b133 := fun hh => c126 hh w7 w16
    have w19 : b135 := Classical.byContradiction (fun hh => c135 w2 w17 hh)
    have w20 : ¬b134 := fun hh => c129 hh w4 w18
    exact c132 w19 w1 w20
  have c436 : b202 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c435 hh
    have w1 : ¬b203 := fun hh => c422 hh
    exact c350 w0 h0 w1
  have c437 : b138 → False := by
    intro h0
    have w0 : ¬b202 := fun hh => c436 hh
    exact c345 w0 h0
  have c438 : b201 → False := by
    intro h0
    have w0 : ¬b202 := fun hh => c436 hh
    exact c346 w0 h0
  have c440 : b200 → False := by
    intro h0
    have w0 : ¬b201 := fun hh => c438 hh
    exact c343 w0 h0
  have c441 : b143 → False := by
    intro h0
    have w0 : ¬b200 := fun hh => c440 hh
    exact c339 w0 h0
  have c442 : b199 → False := by
    intro h0
    have w0 : ¬b200 := fun hh => c440 hh
    exact c340 w0 h0
  have c443 : b145 → False := by
    intro h0
    have w0 : ¬b199 := fun hh => c442 hh
    exact c336 w0 h0
  have c444 : b198 → False := by
    intro h0
    have w0 : ¬b199 := fun hh => c442 hh
    exact c337 w0 h0
  have c445 : b151 → False := by
    intro h0
    have w0 : ¬b198 := fun hh => c444 hh
    exact c333 w0 h0
  have c446 : b197 → False := by
    intro h0
    have w0 : ¬b198 := fun hh => c444 hh
    exact c334 w0 h0
  have c448 : b196 → False := by
    intro h0
    have w0 : ¬b197 := fun hh => c446 hh
    exact c331 w0 h0
  have c450 : b195 → False := by
    intro h0
    have w0 : ¬b196 := fun hh => c448 hh
    exact c328 w0 h0
  have c452 : b194 → False := by
    intro h0
    have w0 : ¬b195 := fun hh => c450 hh
    exact c325 w0 h0
  have c453 : ¬p5 → False := by
    intro h0
    have w0 : ¬b138 := fun hh => c437 hh
    have w1 : ¬b151 := fun hh => c445 hh
    have w2 : b99 := Classical.byContradiction (fun hh => c421 hh)
    have w3 : ¬b145 := fun hh => c443 hh
    have w4 : ¬p10 := fun hh => c435 hh
    have w5 : ¬b137 := fun hh => c141 h0 hh w0
    have w6 : p45 := Classical.byContradiction (fun hh => c136 w5 hh)
    have w7 : p2 := Classical.byContradiction (fun hh => c137 w5 hh)
    have w8 : p3 := Classical.byContradiction (fun hh => c356 hh w6)
    have w9 : p40 := Classical.byContradiction (fun hh => c403 hh w6 h0)
    have w10 : p7 := Classical.byContradiction (fun hh => c405 hh w6)
    have w11 : ¬b96 := fun hh => c5 w7 w8 hh
    have w12 : ¬b150 := fun hh => c185 w1 w9 hh
    have w13 : ¬p1 := fun hh => c16 hh w11 w2
    have w14 : b98 := Classical.byContradiction (fun hh => c18 w13 hh w2)
    have w15 : ¬p56 := fun hh => c366 hh w13
    have w16 : ¬p6 := fun hh => c12 hh w10 w14
    have w17 : ¬b149 := fun hh => c181 w15 hh w12
    have w18 : b97 := Classical.byContradiction (fun hh => c14 w16 hh w14)
    have w19 : ¬p59 := fun hh => c368 w16 hh
    have w20 : ¬b148 := fun hh => c177 w19 hh w17
    have w21 : p61 := Classical.byContradiction (fun hh => c172 w20 hh)
    have w22 : p8 := Classical.byContradiction (fun hh => c365 w21 hh)
    have w23 : p53 := Classical.byContradiction (fun hh => c370 hh w21)
    have w24 : ¬p9 := fun hh => c10 w18 w22 hh
    have w25 : ¬b144 := fun hh => c164 w3 w23 hh
    have w26 : ¬p54 := fun hh => c361 hh w24 w4
    exact c159 w25 w26
  have c454 : ¬p3 → False := by
    intro h0
    have w0 : p5 := Classical.byContradiction (fun hh => c453 hh)
    exact c369 h0 w0
  have c455 : p16 → False := by
    intro h0
    have w0 : p5 := Classical.byContradiction (fun hh => c453 hh)
    exact c392 h0 w0
  have c456 : ¬p7 → False := by
    intro h0
    have w0 : p5 := Classical.byContradiction (fun hh => c453 hh)
    exact c420 h0 w0
  have c458 : p29 → b97 → False := by
    intro h0 h1
    have w0 : ¬p16 := fun hh => c455 hh
    have w1 : p8 := Classical.byContradiction (fun hh => c409 hh h0)
    have w2 : p9 := Classical.byContradiction (fun hh => c410 hh w0 h0)
    exact c10 h1 w1 w2
  have c461 : ¬b192 → b96 → b190 → False := by
    intro h0 h1 h2
    have w0 : p5 := Classical.byContradiction (fun hh => c453 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c454 hh)
    have w2 : ¬p2 := fun hh => c5 hh w1 h1
    have w3 : ¬p88 := fun hh => c395 w2 hh
    have w4 : b95 := Classical.byContradiction (fun hh => c7 w2 hh h1)
    have w5 : ¬p4 := fun hh => c3 w4 hh w0
    have w6 : ¬p90 := fun hh => c388 hh w5
    have w7 : b188 := Classical.byContradiction (fun hh => c301 hh w6)
    have w8 : b189 := Classical.byContradiction (fun hh => c305 w3 w7 hh)
    have w9 : ¬p87 := fun hh => c314 hh w8 h0
    have w10 : ¬p91 := fun hh => c396 hh w2 w9
    have w11 : ¬b191 := fun hh => c316 w9 hh h0
    exact c312 w10 h2 w11
  have c462 : p1 → b97 → False := by
    intro h0 h1
    have w0 : ¬p16 := fun hh => c455 hh
    have w1 : b99 := Classical.byContradiction (fun hh => c421 hh)
    have w2 : p3 := Classical.byContradiction (fun hh => c454 hh)
    have w3 : ¬b194 := fun hh => c452 hh
    have w4 : p5 := Classical.byContradiction (fun hh => c453 hh)
    have w5 : ¬b151 := fun hh => c445 hh
    have w6 : ¬p29 := fun hh => c458 hh h1
    have w7 : ¬p93 := fun hh => c391 hh w6
    have w8 : b190 := Classical.byContradiction (fun hh => c307 hh w7)
    have w9 : ¬p42 := fun hh => c431 hh h1 w0
    have w10 : ¬p61 := fun hh => c376 hh w9
    have w11 : b148 := Classical.byContradiction (fun hh => c172 hh w10)
    have w12 : b96 := Classical.byContradiction (fun hh => c16 h0 hh w1)
    have w13 : ¬p2 := fun hh => c5 hh w2 w12
    have w14 : ¬p57 := fun hh => c382 w13 hh
    have w15 : p86 := Classical.byContradiction (fun hh => c386 hh w13 h0)
    have w16 : b95 := Classical.byContradiction (fun hh => c7 w13 hh w12)
    have w17 : ¬b193 := fun hh => c323 w3 w15 hh
    have w18 : ¬p4 := fun hh => c3 w16 hh w4
    have w19 : b146 := Classical.byContradiction (fun hh => c166 hh w18)
    have w20 : b147 := Classical.byContradiction (fun hh => c170 w14 w19 hh)
    have w21 : b192 := Classical.byContradiction (fun hh => c461 hh w12 w8)
    have w22 : ¬p28 := fun hh => c320 w17 hh w21
    have w23 : p40 := Classical.byContradiction (fun hh => c357 hh w22)
    have w24 : ¬b150 := fun hh => c185 w5 w23 hh
    have w25 : ¬p56 := fun hh => c179 hh w20 w24
    have w26 : ¬p59 := fun hh => c372 hh w13 w25
    have w27 : ¬b149 := fun hh => c181 w25 hh w24
    exact c177 w26 w11 w27
  have c463 : b97 → False := by
    intro h0
    have w0 : ¬p16 := fun hh => c455 hh
    have w1 : b99 := Classical.byContradiction (fun hh => c421 hh)
    have w2 : p7 := Classical.byContradiction (fun hh => c456 hh)
    have w3 : ¬b151 := fun hh => c445 hh
    have w4 : ¬b194 := fun hh => c452 hh
    have w5 : ¬b143 := fun hh => c441 hh
    have w6 : ¬b145 := fun hh => c443 hh
    have w7 : ¬p42 := fun hh => c431 hh h0 w0
    have w8 : ¬p61 := fun hh => c376 hh w7
    have w9 : b148 := Classical.byContradiction (fun hh => c172 hh w8)
    have w10 : ¬p29 := fun hh => c458 hh h0
    have w11 : ¬p93 := fun hh => c391 hh w10
    have w12 : b190 := Classical.byContradiction (fun hh => c307 hh w11)
    have w13 : ¬p1 := fun hh => c462 hh h0
    have w14 : b98 := Classical.byContradiction (fun hh => c18 w13 hh w1)
    have w15 : ¬p56 := fun hh => c366 hh w13
    have w16 : ¬p87 := fun hh => c418 hh w13
    have w17 : ¬p6 := fun hh => c12 hh w2 w14
    have w18 : ¬p59 := fun hh => c368 w17 hh
    have w19 : ¬p91 := fun hh => c415 w17 hh
    have w20 : b149 := Classical.byContradiction (fun hh => c177 w18 w9 hh)
    have w21 : b191 := Classical.byContradiction (fun hh => c312 w19 w12 hh)
    have w22 : b150 := Classical.byContradiction (fun hh => c181 w15 w20 hh)
    have w23 : b192 := Classical.byContradiction (fun hh => c316 w16 w21 hh)
    have w24 : ¬p40 := fun hh => c185 w3 hh w22
    have w25 : p28 := Classical.byContradiction (fun hh => c357 w24 hh)
    have w26 : b193 := Classical.byContradiction (fun hh => c320 hh w25 w23)
    have w27 : ¬p86 := fun hh => c323 w4 hh w26
    have w28 : p47 := Classical.byContradiction (fun hh => c416 hh w27)
    have w29 : ¬p54 := fun hh => c417 w17 w27 hh
    have w30 : ¬b142 := fun hh => c158 w5 w28 hh
    have w31 : b144 := Classical.byContradiction (fun hh => c159 hh w29)
    have w32 : p48 := Classical.byContradiction (fun hh => c153 w30 hh)
    have w33 : ¬p53 := fun hh => c164 w6 hh w31
    exact c419 w33 w17 w32
  have c466 : b98 → False := by
    intro h0
    have w0 : p7 := Classical.byContradiction (fun hh => c456 hh)
    have w1 : ¬b97 := fun hh => c463 hh
    have w2 : ¬p6 := fun hh => c12 hh w0 h0
    exact c14 w2 w1 h0
  have c467 : ¬p1 → False := by
    intro h0
    have w0 : ¬b98 := fun hh => c466 hh
    have w1 : b99 := Classical.byContradiction (fun hh => c421 hh)
    exact c18 h0 w0 w1
  have c468 : ¬b96 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c467 hh)
    have w1 : b99 := Classical.byContradiction (fun hh => c421 hh)
    exact c16 w0 h0 w1
  have c470 : p2 → False := by
    intro h0
    have w0 : b96 := Classical.byContradiction (fun hh => c468 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c454 hh)
    exact c5 h0 w1 w0
  have c473 : p57 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c470 hh
    exact c382 w0 h0
  have c474 : p88 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c470 hh
    exact c395 w0 h0
  have c476 : ¬p86 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c470 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c467 hh)
    exact c386 h0 w0 w1
  have c477 : ¬b95 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c470 hh
    have w1 : b96 := Classical.byContradiction (fun hh => c468 hh)
    exact c7 w0 h0 w1
  have c479 : b193 → False := by
    intro h0
    have w0 : p86 := Classical.byContradiction (fun hh => c476 hh)
    have w1 : ¬b194 := fun hh => c452 hh
    exact c323 w1 w0 h0
  have c480 : p4 → False := by
    intro h0
    have w0 : b95 := Classical.byContradiction (fun hh => c477 hh)
    have w1 : p5 := Classical.byContradiction (fun hh => c453 hh)
    exact c3 w0 h0 w1
  have c483 : ¬b146 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c480 hh
    exact c166 h0 w0
  have c484 : p90 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c480 hh
    exact c388 h0 w0
  have c487 : ¬b147 → False := by
    intro h0
    have w0 : b146 := Classical.byContradiction (fun hh => c483 hh)
    have w1 : ¬p57 := fun hh => c473 hh
    exact c170 w1 w0 h0
  have c488 : ¬b188 → False := by
    intro h0
    have w0 : ¬p90 := fun hh => c484 hh
    exact c301 h0 w0
  have c489 : ¬b189 → False := by
    intro h0
    have w0 : b188 := Classical.byContradiction (fun hh => c488 hh)
    have w1 : ¬p88 := fun hh => c474 hh
    exact c305 w1 w0 h0
  have c490 : ¬b192 → False := by
    intro h0
    have w0 : b189 := Classical.byContradiction (fun hh => c489 hh)
    have w1 : b96 := Classical.byContradiction (fun hh => c468 hh)
    have w2 : ¬p4 := fun hh => c480 hh
    have w3 : ¬p87 := fun hh => c314 hh w0 h0
    have w4 : ¬b190 := fun hh => c461 h0 w1 hh
    have w5 : ¬p93 := fun hh => c393 hh w3 w2
    exact c307 w4 w5
  have c491 : p28 → False := by
    intro h0
    have w0 : b192 := Classical.byContradiction (fun hh => c490 hh)
    have w1 : ¬b193 := fun hh => c479 hh
    exact c320 w1 h0 w0
  have c495 : ¬p40 → False := by
    intro h0
    have w0 : ¬p28 := fun hh => c491 hh
    exact c357 h0 w0
  have c497 : b150 → False := by
    intro h0
    have w0 : p40 := Classical.byContradiction (fun hh => c495 hh)
    have w1 : ¬b151 := fun hh => c445 hh
    exact c185 w1 w0 h0
  have c499 : p56 → False := by
    intro h0
    have w0 : ¬b150 := fun hh => c497 hh
    have w1 : b147 := Classical.byContradiction (fun hh => c487 hh)
    exact c179 h0 w1 w0
  have c500 : b149 → False := by
    intro h0
    have w0 : ¬b150 := fun hh => c497 hh
    have w1 : ¬p56 := fun hh => c499 hh
    exact c181 w1 h0 w0
  have c501 : p59 → False := by
    intro h0
    have w0 : ¬p56 := fun hh => c499 hh
    have w1 : ¬p2 := fun hh => c470 hh
    exact c372 h0 w1 w0
  have c502 : p61 → False := by
    intro h0
    have w0 : ¬p56 := fun hh => c499 hh
    have w1 : ¬p4 := fun hh => c480 hh
    exact c381 h0 w0 w1
  have c503 : b148 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c501 hh
    have w1 : ¬b149 := fun hh => c500 hh
    exact c177 w0 h0 w1
  have c504 : False := by
    have w0 : ¬b148 := fun hh => c503 hh
    have w1 : ¬p61 := fun hh => c502 hh
    exact c172 w0 w1
  exact c504

private theorem ar2_4_626 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_4_627 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_4_634 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_4_636 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_4_639 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((r3 + (-1 * r2)) ≤ 0) → ¬((k + (2 * r0) + (-1 * r2)) ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_4_640 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + k + r3 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar2_4_641 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ¬((r1 + (-1 * r0)) ≤ 0) → False := by omega
private theorem ar2_4_642 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r0 + (-1 * r1)) ≤ -1) → ((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_4_643 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_4_645 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar2_4_647 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_4_648 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -6) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_4_649 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_4_650 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_4_651 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar2_4_652 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_4_653 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_4_654 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_4_655 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_4_656 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_4_658 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_4_659 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_4_664 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → False := by omega
private theorem ar2_4_666 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r0 + (-1 * r1)) ≤ -1) → ((k + (-1 * r1) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_4_668 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_4_670 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ -2) → False := by omega
theorem u2_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r1 ≤ 0) then (¬((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r3 + r2) % 2) = 0) then (((r0 + k + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2)) ≤ 0))) else (if ((r0 + k + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r0 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r2)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r0)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + (-1 * r2)) ≥ -1)) ∧ (¬(r0 ≤ 0))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 0) then (¬((r1 + (-1 * r0) + (2 * r3) + (-2 * r2)) ≤ 2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r2)) ≤ -2) then (¬(((3 * r1) + (-2 * r3) + (-1 * r2)) ≤ -1)) else ((¬((k + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r3) + (-1 * r2)) ≤ -5)))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ -2) then (¬((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ -2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r3)) ≤ -3) then (¬(((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 0)) else ((¬((r0 + (-1 * r1)) ≤ -2)) ∨ (¬((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r2)) ≤ -1) then (¬(((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -4)) else ((¬((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -6)))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r2)) ≤ 3) then (((2 * r1) + (-1 * k) + r3) ≤ 2) else ((¬((k + (-1 * r2)) ≤ 1)) ∨ (¬((r1 + k + (-1 * r3)) ≤ -1)) ∨ (¬(((2 * k) + (-1 * r3) + (-1 * r2)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 2)) ∧ (if ((r1 + k + r3 + (-1 * r2)) ≤ 0) then (¬((k + (-1 * r2)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ 0)) ∧ (¬(r1 ≤ 1))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9) then (((2 * r1) + r2 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))) ∨ (if (r1 ≤ 1) then ((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r3 + r2 + k) % 2) = 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + r3 + k + r2) % 2) = 0) then (((r0 + r3 + k + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2)) ≤ 0))) else (if ((r0 + r3 + k + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r0 + r3 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r2)) ≤ 0)) ∧ (if (r3 ≤ 2) then (¬((r0 + (-1 * k) + r2) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)))) else ((((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) then (((3 * r0) + r1 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r1) + r2) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((k + (-1 * r1) + r3 + (-1 * r0) + (-1 * r2)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 2))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r0 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + k + r2 + r3) % 2) = 0)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1)))) else (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -4)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -3)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)))))) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 1))) else (if ((r1 + k + r3 + (-1 * r2)) ≤ 1) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 2)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + r2) ≤ 2)) else (¬((k + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ 0)) ∧ (¬(r1 ≤ 1)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((k + (2 * r3) + (-1 * r2)) ≤ 1)))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r1 ≤ 0)
  let p11 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p12 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p13 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p14 : Prop := (((r0 + r3 + r2 + k) % 2) = 0)
  let p15 : Prop := (r0 ≤ 0)
  let p16 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p17 : Prop := (((r0 + k + r3 + r2) % 2) = 0)
  let p18 : Prop := ((r0 + k + r3 + (-1 * r2)) ≤ -2)
  let p19 : Prop := ((k + (-1 * r2)) ≤ 1)
  let p20 : Prop := ((k + r0 + (-1 * r2)) ≤ 0)
  let p21 : Prop := ((r0 + k + r3 + (-1 * r2)) ≤ 0)
  let p22 : Prop := ((r0 + k + (-1 * r3)) ≤ -1)
  let p23 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p24 : Prop := (((2 * k) + (-1 * r3)) ≤ 2)
  let p25 : Prop := ((r0 + (-1 * r3) + r2) ≤ 1)
  let p26 : Prop := ((k + (-1 * r0)) ≤ 1)
  let p27 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p28 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p29 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p30 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p31 : Prop := ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p32 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p33 : Prop := ((r0 + (-1 * r2)) ≥ -1)
  let p34 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p35 : Prop := ((r0 + (-1 * r3)) ≤ -1)
  let p36 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -4)
  let p37 : Prop := ((k + (-1 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 0)
  let p38 : Prop := ((r1 + (-1 * r0) + (2 * r3) + (-2 * r2)) ≤ 2)
  let p39 : Prop := ((k + r1 + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p40 : Prop := ((k + (-1 * r1) + (-1 * r2)) ≤ -2)
  let p41 : Prop := (((3 * r1) + (-2 * r3) + (-1 * r2)) ≤ -1)
  let p42 : Prop := ((k + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p43 : Prop := ((k + (-1 * r1) + (-2 * r0) + (-1 * r3) + (-1 * r2)) ≤ -5)
  let p44 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p45 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ -2)
  let p46 : Prop := ((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p47 : Prop := ((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p48 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -3)
  let p49 : Prop := (((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ 0)
  let p50 : Prop := ((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p51 : Prop := ((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p52 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p53 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0)
  let p54 : Prop := ((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 0)
  let p55 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p56 : Prop := ((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p57 : Prop := ((k + (-1 * r0) + (-1 * r2)) ≤ -1)
  let p58 : Prop := (((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -4)
  let p59 : Prop := ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -1)
  let p60 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -6)
  let p61 : Prop := (((1 + r1 + k + r3 + r2) % 2) = 0)
  let p62 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ -1)
  let p63 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 3)
  let p64 : Prop := (((2 * r1) + (-1 * k) + r3) ≤ 2)
  let p65 : Prop := ((r1 + k + (-1 * r3)) ≤ -1)
  let p66 : Prop := (((2 * k) + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p67 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 2)
  let p68 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ 0)
  let p69 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p70 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0)
  let p71 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p72 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p73 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p74 : Prop := ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p75 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p76 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0)
  let p77 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p78 : Prop := ((r1 + (-1 * r2)) ≥ 0)
  let p79 : Prop := (r1 ≤ 1)
  let p80 : Prop := ((r0 + (-1 * r2)) ≤ -1)
  let p81 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p82 : Prop := (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4)
  let p83 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p84 : Prop := ((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)
  let p85 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9)
  let p86 : Prop := (((2 * r1) + r2 + (-1 * r0)) ≤ 3)
  let p87 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 4)
  let p88 : Prop := (((2 * r1) + (-1 * r0)) ≤ 0)
  let p89 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p90 : Prop := (((r0 + r3 + k + r2) % 2) = 0)
  let p91 : Prop := ((r0 + r3 + k + (-1 * r2)) ≤ -2)
  let p92 : Prop := ((r0 + r3 + k + (-1 * r2)) ≤ 0)
  let p93 : Prop := ((r0 + r3 + (-1 * k)) ≤ -1)
  let p94 : Prop := (r3 ≤ 2)
  let p95 : Prop := ((r0 + (-1 * k) + r2) ≤ 1)
  let p96 : Prop := (((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1)
  let p97 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p98 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p99 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p100 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p101 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -1)
  let p102 : Prop := ((r0 + (-1 * r1) + r2) ≤ -1)
  let p103 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -1)
  let p104 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p105 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p106 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let p107 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p108 : Prop := ((k + (-1 * r1) + r3 + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p109 : Prop := ((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 2)
  let p110 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 0)
  let p111 : Prop := (((r0 + k + r2 + r3) % 2) = 0)
  let p112 : Prop := (((2 * k) + (-1 * r2)) ≤ 1)
  let p113 : Prop := (((2 * k) + (-1 * r2)) ≤ 0)
  let p114 : Prop := ((r0 + k + r2 + (-1 * r3)) ≤ -2)
  let p115 : Prop := (r2 ≤ 1)
  let p116 : Prop := (r2 ≤ 0)
  let p117 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p118 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p119 : Prop := ((k + r2 + (-1 * r3)) ≤ 0)
  let p120 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p121 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p122 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p123 : Prop := (((2 * k) + (-1 * r2)) ≤ 2)
  let p124 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p125 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p126 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p127 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p128 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p129 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p130 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p131 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -4)
  let p132 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p133 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -3)
  let p134 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)
  let p135 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p136 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ 1)
  let p137 : Prop := ((r1 + k + (-1 * r3)) ≤ 0)
  let p138 : Prop := ((r1 + (-1 * r3) + r2) ≤ 2)
  let p139 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p140 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 1)
  let b141 : Prop := ((¬p4) ∨ (¬p5))
  let b142 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b141))
  let b143 : Prop := ((¬p8) ∨ (¬p9))
  let b144 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b143))
  let b145 : Prop := ((p1) ∧ (b142) ∨ ¬(p1) ∧ (b144))
  let b146 : Prop := ((¬p14) ∧ (¬p15))
  let b147 : Prop := ((p13) ∧ (b146))
  let b148 : Prop := ((p12) ∧ (b147))
  let b149 : Prop := ((p11) ∧ (b148))
  let b150 : Prop := ((p19) ∧ (¬p20))
  let b151 : Prop := ((p18) ∧ (b150))
  let b152 : Prop := ((p22) ∧ (¬p23))
  let b153 : Prop := ((p19) ∧ (b152))
  let b154 : Prop := ((p24) ∧ (¬p25) ∨ ¬(p24) ∧ (¬p26))
  let b155 : Prop := ((¬p23) ∧ (b154))
  let b156 : Prop := ((p21) ∧ (b153) ∨ ¬(p21) ∧ (b155))
  let b157 : Prop := ((p17) ∧ (b151) ∨ ¬(p17) ∧ (b156))
  let b158 : Prop := ((p11) ∧ (b157))
  let b159 : Prop := ((p16) ∧ (b158))
  let b160 : Prop := ((¬p30) ∧ (¬p15))
  let b161 : Prop := ((p29) ∧ (b160))
  let b162 : Prop := ((p28) ∧ (b161))
  let b163 : Prop := ((p27) ∧ (b162))
  let b164 : Prop := ((¬p33) ∧ (¬p15))
  let b165 : Prop := ((¬p32) ∧ (b164))
  let b166 : Prop := ((p31) ∧ (b165))
  let b167 : Prop := ((p16) ∧ (b166))
  let b168 : Prop := ((p12) ∧ (b167))
  let b169 : Prop := ((b163) ∨ (b168))
  let b170 : Prop := ((b159) ∨ (b169))
  let b171 : Prop := ((b149) ∨ (b170))
  let b172 : Prop := ((¬p34) ∨ (¬p39))
  let b173 : Prop := ((p37) ∧ (¬p38) ∨ ¬(p37) ∧ (b172))
  let b174 : Prop := ((¬p42) ∨ (¬p43))
  let b175 : Prop := ((p40) ∧ (¬p41) ∨ ¬(p40) ∧ (b174))
  let b176 : Prop := ((p36) ∧ (b173) ∨ ¬(p36) ∧ (b175))
  let b177 : Prop := ((p11) ∧ (b176))
  let b178 : Prop := ((p35) ∧ (b177))
  let b179 : Prop := ((p34) ∧ (b178))
  let b180 : Prop := ((¬p34) ∨ (¬p47))
  let b181 : Prop := ((p45) ∧ (¬p46) ∨ ¬(p45) ∧ (b180))
  let b182 : Prop := ((¬p50) ∨ (¬p51))
  let b183 : Prop := ((p48) ∧ (¬p49) ∨ ¬(p48) ∧ (b182))
  let b184 : Prop := ((p44) ∧ (b181) ∨ ¬(p44) ∧ (b183))
  let b185 : Prop := ((p27) ∧ (b184))
  let b186 : Prop := ((p34) ∧ (b185))
  let b187 : Prop := ((¬p55) ∨ (¬p56))
  let b188 : Prop := ((p53) ∧ (¬p54) ∨ ¬(p53) ∧ (b187))
  let b189 : Prop := ((¬p59) ∨ (¬p60))
  let b190 : Prop := ((p57) ∧ (¬p58) ∨ ¬(p57) ∧ (b189))
  let b191 : Prop := ((p52) ∧ (b188) ∨ ¬(p52) ∧ (b190))
  let b192 : Prop := ((p11) ∧ (b191))
  let b193 : Prop := ((p5) ∧ (b192))
  let b194 : Prop := ((¬p65) ∨ (¬p66))
  let b195 : Prop := ((¬p19) ∨ (b194))
  let b196 : Prop := ((p63) ∧ (p64) ∨ ¬(p63) ∧ (b195))
  let b197 : Prop := ((p62) ∧ (b196))
  let b198 : Prop := ((p68) ∧ (¬p19) ∨ ¬(p68) ∧ (¬p69))
  let b199 : Prop := ((¬p67) ∧ (b198))
  let b200 : Prop := ((p61) ∧ (b197) ∨ ¬(p61) ∧ (b199))
  let b201 : Prop := ((p11) ∧ (b200))
  let b202 : Prop := ((p16) ∧ (b201))
  let b203 : Prop := ((p70) ∧ (¬p71))
  let b204 : Prop := ((p12) ∧ (b203))
  let b205 : Prop := ((p11) ∧ (b204))
  let b206 : Prop := ((¬p74) ∧ (¬p75))
  let b207 : Prop := ((¬p73) ∧ (b206))
  let b208 : Prop := ((p72) ∧ (b207))
  let b209 : Prop := ((p28) ∧ (b208))
  let b210 : Prop := ((p27) ∧ (b209))
  let b211 : Prop := ((¬p78) ∧ (¬p79))
  let b212 : Prop := ((¬p77) ∧ (b211))
  let b213 : Prop := ((p76) ∧ (b212))
  let b214 : Prop := ((p16) ∧ (b213))
  let b215 : Prop := ((p12) ∧ (b214))
  let b216 : Prop := ((b210) ∨ (b215))
  let b217 : Prop := ((b205) ∨ (b216))
  let b218 : Prop := ((b202) ∨ (b217))
  let b219 : Prop := ((p15) ∧ (b218))
  let b220 : Prop := ((¬p81) ∨ (p82))
  let b221 : Prop := ((p80) ∧ (b220))
  let b222 : Prop := ((p34) ∧ (b221))
  let b223 : Prop := ((p87) ∧ (p88))
  let b224 : Prop := ((p85) ∧ (p86) ∨ ¬(p85) ∧ (b223))
  let b225 : Prop := ((¬p84) ∨ (b224))
  let b226 : Prop := ((p83) ∧ (b225))
  let b227 : Prop := ((p13) ∧ (¬p14))
  let b228 : Prop := ((p12) ∧ (b227))
  let b229 : Prop := ((p11) ∧ (b228))
  let b230 : Prop := ((p91) ∧ (b150))
  let b231 : Prop := ((p93) ∧ (¬p23))
  let b232 : Prop := ((p19) ∧ (b231))
  let b233 : Prop := ((p94) ∧ (¬p95) ∨ ¬(p94) ∧ (¬p96))
  let b234 : Prop := ((¬p23) ∧ (b233))
  let b235 : Prop := ((p92) ∧ (b232) ∨ ¬(p92) ∧ (b234))
  let b236 : Prop := ((p90) ∧ (b230) ∨ ¬(p90) ∧ (b235))
  let b237 : Prop := ((p89) ∧ (b236))
  let b238 : Prop := ((¬p97) ∧ (¬p98))
  let b239 : Prop := ((¬p30) ∧ (b238))
  let b240 : Prop := ((p29) ∧ (b239))
  let b241 : Prop := ((p27) ∧ (b240))
  let b242 : Prop := ((b237) ∨ (b241))
  let b243 : Prop := ((b229) ∨ (b242))
  let b244 : Prop := ((p102) ∧ (p103))
  let b245 : Prop := ((p100) ∧ (p101) ∨ ¬(p100) ∧ (b244))
  let b246 : Prop := ((p99) ∧ (b245) ∨ ¬(p99) ∧ (¬p104))
  let b247 : Prop := ((p27) ∧ (b246))
  let b248 : Prop := ((p55) ∧ (b247))
  let b249 : Prop := ((¬p105) ∧ (¬p106))
  let b250 : Prop := ((p11) ∧ (b249))
  let b251 : Prop := ((p55) ∧ (b250))
  let b252 : Prop := ((b248) ∨ (b251))
  let b253 : Prop := ((p79) ∧ (b243) ∨ ¬(p79) ∧ (b252))
  let b254 : Prop := ((¬p108) ∧ (¬p109))
  let b255 : Prop := ((p107) ∧ (b254))
  let b256 : Prop := ((p27) ∧ (p110))
  let b257 : Prop := ((p5) ∧ (b256))
  let b258 : Prop := ((p112) ∧ (¬p113))
  let b259 : Prop := ((¬p114) ∧ (¬p98))
  let b260 : Prop := ((p111) ∧ (b258) ∨ ¬(p111) ∧ (b259))
  let b261 : Prop := ((p89) ∧ (b260))
  let b262 : Prop := ((p115) ∧ (¬p116))
  let b263 : Prop := ((¬p117) ∧ (¬p98))
  let b264 : Prop := ((p32) ∧ (b262) ∨ ¬(p32) ∧ (b263))
  let b265 : Prop := ((p16) ∧ (b264))
  let b266 : Prop := ((p12) ∧ (b265))
  let b267 : Prop := ((p118) ∧ (¬p119))
  let b268 : Prop := ((¬p120) ∧ (¬p15))
  let b269 : Prop := ((p30) ∧ (b267) ∨ ¬(p30) ∧ (b268))
  let b270 : Prop := ((p28) ∧ (b269))
  let b271 : Prop := ((b266) ∨ (b270))
  let b272 : Prop := ((b261) ∨ (b271))
  let b273 : Prop := ((p79) ∧ (b272))
  let b274 : Prop := ((¬p75) ∧ (¬p123))
  let b275 : Prop := ((¬p122) ∧ (b274))
  let b276 : Prop := ((¬p121) ∧ (b275))
  let b277 : Prop := ((p89) ∧ (b276))
  let b278 : Prop := ((p73) ∧ (p124) ∨ ¬(p73) ∧ (¬p125))
  let b279 : Prop := ((p28) ∧ (b278))
  let b280 : Prop := ((¬p126) ∧ (¬p127))
  let b281 : Prop := ((¬p77) ∧ (b280))
  let b282 : Prop := ((p16) ∧ (b281))
  let b283 : Prop := ((p12) ∧ (b282))
  let b284 : Prop := ((b279) ∨ (b283))
  let b285 : Prop := ((b277) ∨ (b284))
  let b286 : Prop := ((¬p129) ∨ (¬p2))
  let b287 : Prop := ((p5) ∧ (¬p128) ∨ ¬(p5) ∧ (b286))
  let b288 : Prop := ((p15) ∧ (b285) ∨ ¬(p15) ∧ (b287))
  let b289 : Prop := ((¬p4) ∨ (¬p55))
  let b290 : Prop := ((p130) ∧ (¬p131) ∨ ¬(p130) ∧ (b289))
  let b291 : Prop := ((¬p8) ∨ (¬p134))
  let b292 : Prop := ((p132) ∧ (¬p133) ∨ ¬(p132) ∧ (b291))
  let b293 : Prop := ((p1) ∧ (b290) ∨ ¬(p1) ∧ (b292))
  let b294 : Prop := ((p27) ∧ (b293))
  let b295 : Prop := ((p5) ∧ (b294))
  let b296 : Prop := ((¬p71) ∧ (¬p79))
  let b297 : Prop := ((p70) ∧ (b296))
  let b298 : Prop := ((p12) ∧ (b297))
  let b299 : Prop := ((p11) ∧ (b298))
  let b300 : Prop := ((p19) ∧ (¬p135))
  let b301 : Prop := ((p62) ∧ (b300))
  let b302 : Prop := ((p137) ∧ (¬p67))
  let b303 : Prop := ((p19) ∧ (b302))
  let b304 : Prop := ((p24) ∧ (¬p138) ∨ ¬(p24) ∧ (¬p139))
  let b305 : Prop := ((¬p67) ∧ (b304))
  let b306 : Prop := ((p136) ∧ (b303) ∨ ¬(p136) ∧ (b305))
  let b307 : Prop := ((p61) ∧ (b301) ∨ ¬(p61) ∧ (b306))
  let b308 : Prop := ((p11) ∧ (b307))
  let b309 : Prop := ((p16) ∧ (b308))
  let b310 : Prop := ((¬p73) ∧ (¬p79))
  let b311 : Prop := ((p72) ∧ (b310))
  let b312 : Prop := ((p28) ∧ (b311))
  let b313 : Prop := ((p27) ∧ (b312))
  let b314 : Prop := ((b313) ∨ (b215))
  let b315 : Prop := ((b309) ∨ (b314))
  let b316 : Prop := ((b299) ∨ (b315))
  let b317 : Prop := ((p11) ∧ (p140))
  let b318 : Prop := ((p34) ∧ (b317))
  let b319 : Prop := ((p15) ∧ (b316) ∨ ¬(p15) ∧ (b318))
  let b320 : Prop := ((b295) ∨ (b319))
  let b321 : Prop := ((b288) ∨ (b320))
  let b322 : Prop := ((b273) ∨ (b321))
  let b323 : Prop := ((b257) ∨ (b322))
  let b324 : Prop := ((b255) ∨ (b323))
  let b325 : Prop := ((b253) ∨ (b324))
  let b326 : Prop := ((b226) ∨ (b325))
  let b327 : Prop := ((b222) ∨ (b326))
  let b328 : Prop := ((b219) ∨ (b327))
  let b329 : Prop := ((b193) ∨ (b328))
  let b330 : Prop := ((b186) ∨ (b329))
  let b331 : Prop := ((b179) ∨ (b330))
  let b332 : Prop := ((p10) ∧ (¬b171) ∨ ¬(p10) ∧ (b331))
  let b333 : Prop := ((¬b145) ∨ (b332))
  simp only [ite_prop_iff_or]
  change b333
  apply Classical.byContradiction
  intro bad
  have c2 : ¬b141 → ¬p5 → False := gateRule12 p4 p5
  have c3 : b141 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b142 → False := gateRule1 p2 p3 b141
  have c6 : ¬p2 → b141 → ¬b142 → False := gateRule13 p2 p3 b141
  have c7 : ¬p2 → ¬b141 → b142 → False := gateRule2 p2 p3 b141
  have c10 : b143 → p8 → p9 → False := gateRule0 p8 p9
  have c12 : p6 → p7 → b144 → False := gateRule1 p6 p7 b143
  have c14 : ¬p6 → ¬b143 → b144 → False := gateRule2 p6 p7 b143
  have c16 : p1 → ¬b142 → b145 → False := gateRule3 p1 b142 b144
  have c18 : ¬p1 → ¬b144 → b145 → False := gateRule4 p1 b142 b144
  have c20 : b146 → p15 → False := gateRule9 p14 p15
  have c23 : b147 → ¬b146 → False := gateRule7 p13 b146
  have c26 : b148 → ¬b147 → False := gateRule7 p12 b147
  have c29 : b149 → ¬b148 → False := gateRule7 p11 b148
  have c34 : b151 → ¬p18 → False := gateRule5 p18 b150
  have c37 : b152 → ¬p22 → False := gateRule6 p22 p23
  have c41 : b153 → ¬b152 → False := gateRule7 p19 b152
  have c47 : b155 → p23 → False := gateRule8 p23 b154
  have c51 : p21 → ¬b153 → b156 → False := gateRule3 p21 b153 b155
  have c53 : ¬p21 → ¬b155 → b156 → False := gateRule4 p21 b153 b155
  have c55 : p17 → ¬b151 → b157 → False := gateRule3 p17 b151 b156
  have c57 : ¬p17 → ¬b156 → b157 → False := gateRule4 p17 b151 b156
  have c58 : b158 → ¬p11 → False := gateRule5 p11 b157
  have c59 : b158 → ¬b157 → False := gateRule7 p11 b157
  have c61 : b159 → ¬p16 → False := gateRule5 p16 b158
  have c62 : b159 → ¬b158 → False := gateRule7 p16 b158
  have c65 : b160 → p15 → False := gateRule9 p30 p15
  have c68 : b161 → ¬b160 → False := gateRule7 p29 b160
  have c71 : b162 → ¬b161 → False := gateRule7 p28 b161
  have c74 : b163 → ¬b162 → False := gateRule7 p27 b162
  have c77 : b164 → p15 → False := gateRule9 p33 p15
  have c80 : b165 → ¬b164 → False := gateRule25 p32 b164
  have c83 : b166 → ¬b165 → False := gateRule7 p31 b165
  have c86 : b167 → ¬b166 → False := gateRule7 p16 b166
  have c89 : b168 → ¬b167 → False := gateRule7 p12 b167
  have c93 : b169 → ¬b163 → ¬b168 → False := gateRule10 b163 b168
  have c96 : b170 → ¬b159 → ¬b169 → False := gateRule10 b159 b169
  have c99 : b171 → ¬b149 → ¬b170 → False := gateRule10 b149 b170
  have c128 : ¬b180 → ¬p47 → False := gateRule12 p34 p47
  have c132 : ¬p45 → b180 → ¬b181 → False := gateRule13 p45 p46 b180
  have c134 : ¬b182 → ¬p50 → False := gateRule11 p50 p51
  have c139 : ¬p48 → b182 → ¬b183 → False := gateRule13 p48 p49 b182
  have c141 : p44 → b181 → ¬b184 → False := gateRule16 p44 b181 b183
  have c143 : ¬p44 → b183 → ¬b184 → False := gateRule17 p44 b181 b183
  have c147 : ¬b185 → p27 → b184 → False := gateRule15 p27 b184
  have c150 : ¬b186 → p34 → b185 → False := gateRule15 p34 b185
  have c151 : ¬b187 → ¬p55 → False := gateRule11 p55 p56
  have c152 : ¬b187 → ¬p56 → False := gateRule12 p55 p56
  have c156 : ¬p53 → b187 → ¬b188 → False := gateRule13 p53 p54 b187
  have c158 : ¬b189 → ¬p59 → False := gateRule11 p59 p60
  have c159 : ¬b189 → ¬p60 → False := gateRule12 p59 p60
  have c163 : ¬p57 → b189 → ¬b190 → False := gateRule13 p57 p58 b189
  have c165 : p52 → b188 → ¬b191 → False := gateRule16 p52 b188 b190
  have c167 : ¬p52 → b190 → ¬b191 → False := gateRule17 p52 b188 b190
  have c171 : ¬b192 → p11 → b191 → False := gateRule15 p11 b191
  have c174 : ¬b193 → p5 → b192 → False := gateRule15 p5 b192
  have c465 : ¬b286 → ¬p129 → False := gateRule11 p129 p2
  have c466 : ¬b286 → ¬p2 → False := gateRule12 p129 p2
  have c470 : ¬p5 → b286 → ¬b287 → False := gateRule13 p5 p128 b286
  have c474 : ¬p15 → b287 → ¬b288 → False := gateRule17 p15 b285 b287
  have c476 : ¬b289 → ¬p4 → False := gateRule11 p4 p55
  have c481 : ¬p130 → b289 → ¬b290 → False := gateRule13 p130 p131 b289
  have c483 : ¬b291 → ¬p8 → False := gateRule11 p8 p134
  have c484 : ¬b291 → ¬p134 → False := gateRule12 p8 p134
  have c488 : ¬p132 → b291 → ¬b292 → False := gateRule13 p132 p133 b291
  have c490 : p1 → b290 → ¬b293 → False := gateRule16 p1 b290 b292
  have c492 : ¬p1 → b292 → ¬b293 → False := gateRule17 p1 b290 b292
  have c496 : ¬b294 → p27 → b293 → False := gateRule15 p27 b293
  have c499 : ¬b295 → p5 → b294 → False := gateRule15 p5 b294
  have c576 : ¬b320 → b295 → False := gateRule18 b295 b319
  have c579 : ¬b321 → b288 → False := gateRule18 b288 b320
  have c580 : ¬b321 → b320 → False := gateRule19 b288 b320
  have c583 : ¬b322 → b321 → False := gateRule19 b273 b321
  have c586 : ¬b323 → b322 → False := gateRule19 b257 b322
  have c589 : ¬b324 → b323 → False := gateRule19 b255 b323
  have c592 : ¬b325 → b324 → False := gateRule19 b253 b324
  have c595 : ¬b326 → b325 → False := gateRule19 b226 b325
  have c598 : ¬b327 → b326 → False := gateRule19 b222 b326
  have c601 : ¬b328 → b327 → False := gateRule19 b219 b327
  have c603 : ¬b329 → b193 → False := gateRule18 b193 b328
  have c604 : ¬b329 → b328 → False := gateRule19 b193 b328
  have c606 : ¬b330 → b186 → False := gateRule18 b186 b329
  have c607 : ¬b330 → b329 → False := gateRule19 b186 b329
  have c610 : ¬b331 → b330 → False := gateRule19 b179 b330
  have c612 : p10 → ¬b171 → ¬b332 → False := gateRule20 p10 b171 b331
  have c614 : ¬p10 → b331 → ¬b332 → False := gateRule13 p10 b171 b331
  have c616 : ¬b333 → ¬b145 → False := gateRule14 b145 b332
  have c617 : ¬b333 → b332 → False := gateRule21 b145 b332
  have c619 : b333 → False := bad
  have c626 : ¬p52 → p1 → False := ar2_4_626 k r0 r1 r2 r3 dom
  have c627 : ¬p8 → p59 → False := ar2_4_627 k r0 r1 r2 r3 dom
  have c634 : p10 → ¬p15 → False := ar2_4_634 k r0 r1 r2 r3 dom
  have c636 : p22 → False := ar2_4_636 k r0 r1 r2 r3 dom
  have c639 : p10 → p11 → ¬p23 → p16 → False := ar2_4_639 k r0 r1 r2 r3 dom
  have c640 : p18 → False := ar2_4_640 k r0 r1 r2 r3 dom
  have c641 : ¬p5 → ¬p34 → False := ar2_4_641 k r0 r1 r2 r3 dom
  have c642 : ¬p1 → ¬p5 → p50 → False := ar2_4_642 k r0 r1 r2 r3 dom
  have c643 : p129 → ¬p3 → False := ar2_4_643 k r0 r1 r2 r3 dom
  have c645 : ¬p1 → p52 → False := ar2_4_645 k r0 r1 r2 r3 dom
  have c647 : ¬p7 → p5 → False := ar2_4_647 k r0 r1 r2 r3 dom
  have c648 : p60 → ¬p9 → False := ar2_4_648 k r0 r1 r2 r3 dom
  have c649 : p132 → ¬p6 → False := ar2_4_649 k r0 r1 r2 r3 dom
  have c650 : p134 → ¬p9 → False := ar2_4_650 k r0 r1 r2 r3 dom
  have c651 : ¬p3 → p55 → False := ar2_4_651 k r0 r1 r2 r3 dom
  have c652 : ¬p2 → p130 → False := ar2_4_652 k r0 r1 r2 r3 dom
  have c653 : ¬p2 → p53 → False := ar2_4_653 k r0 r1 r2 r3 dom
  have c654 : ¬p4 → p56 → False := ar2_4_654 k r0 r1 r2 r3 dom
  have c655 : ¬p27 → ¬p11 → False := ar2_4_655 k r0 r1 r2 r3 dom
  have c656 : p5 → ¬p3 → False := ar2_4_656 k r0 r1 r2 r3 dom
  have c658 : p57 → ¬p6 → False := ar2_4_658 k r0 r1 r2 r3 dom
  have c659 : p129 → ¬p27 → ¬p5 → False := ar2_4_659 k r0 r1 r2 r3 dom
  have c664 : ¬p10 → ¬p5 → p15 → False := ar2_4_664 k r0 r1 r2 r3 dom
  have c666 : ¬p1 → ¬p5 → p48 → False := ar2_4_666 k r0 r1 r2 r3 dom
  have c668 : p47 → p2 → False := ar2_4_668 k r0 r1 r2 r3 dom
  have c670 : ¬p1 → p45 → False := ar2_4_670 k r0 r1 r2 r3 dom
  have c671 : ¬b145 → False := by
    intro h0
    have w0 : ¬b333 := fun hh => c619 hh
    exact c616 w0 h0
  have c672 : b332 → False := by
    intro h0
    have w0 : ¬b333 := fun hh => c619 hh
    exact c617 w0 h0
  have c673 : b152 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c636 hh
    exact c37 h0 w0
  have c674 : b153 → False := by
    intro h0
    have w0 : ¬b152 := fun hh => c673 hh
    exact c41 h0 w0
  have c675 : b151 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c640 hh
    exact c34 h0 w0
  have c676 : ¬b155 → b156 → False := by
    intro h0 h1
    have w0 : ¬b153 := fun hh => c674 hh
    have w1 : p21 := Classical.byContradiction (fun hh => c53 hh h0 h1)
    exact c51 w1 w0 h1
  have c677 : p10 → False := by
    intro h0
    have w0 : ¬b332 := fun hh => c672 hh
    have w1 : ¬b151 := fun hh => c675 hh
    have w2 : b171 := Classical.byContradiction (fun hh => c612 h0 hh w0)
    have w3 : p15 := Classical.byContradiction (fun hh => c634 h0 hh)
    have w4 : ¬b146 := fun hh => c20 hh w3
    have w5 : ¬b160 := fun hh => c65 hh w3
    have w6 : ¬b164 := fun hh => c77 hh w3
    have w7 : ¬b147 := fun hh => c23 hh w4
    have w8 : ¬b161 := fun hh => c68 hh w5
    have w9 : ¬b165 := fun hh => c80 hh w6
    have w10 : ¬b148 := fun hh => c26 hh w7
    have w11 : ¬b162 := fun hh => c71 hh w8
    have w12 : ¬b166 := fun hh => c83 hh w9
    have w13 : ¬b149 := fun hh => c29 hh w10
    have w14 : ¬b163 := fun hh => c74 hh w11
    have w15 : ¬b167 := fun hh => c86 hh w12
    have w16 : b170 := Classical.byContradiction (fun hh => c99 w2 w13 hh)
    have w17 : ¬b168 := fun hh => c89 hh w15
    have w18 : ¬b169 := fun hh => c93 hh w14 w17
    have w19 : b159 := Classical.byContradiction (fun hh => c96 w16 hh w18)
    have w20 : p16 := Classical.byContradiction (fun hh => c61 w19 hh)
    have w21 : b158 := Classical.byContradiction (fun hh => c62 w19 hh)
    have w22 : p11 := Classical.byContradiction (fun hh => c58 w21 hh)
    have w23 : b157 := Classical.byContradiction (fun hh => c59 w21 hh)
    have w24 : p23 := Classical.byContradiction (fun hh => c639 h0 w22 hh w20)
    have w25 : ¬p17 := fun hh => c55 hh w1 w23
    have w26 : ¬b155 := fun hh => c47 hh w24
    have w27 : b156 := Classical.byContradiction (fun hh => c57 w25 hh w23)
    exact c676 w26 w27
  have c678 : b331 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c677 hh
    have w1 : ¬b332 := fun hh => c672 hh
    exact c614 w0 h0 w1
  have c680 : b330 → False := by
    intro h0
    have w0 : ¬b331 := fun hh => c678 hh
    exact c610 w0 h0
  have c681 : b186 → False := by
    intro h0
    have w0 : ¬b330 := fun hh => c680 hh
    exact c606 w0 h0
  have c682 : b329 → False := by
    intro h0
    have w0 : ¬b330 := fun hh => c680 hh
    exact c607 w0 h0
  have c683 : b193 → False := by
    intro h0
    have w0 : ¬b329 := fun hh => c682 hh
    exact c603 w0 h0
  have c684 : b328 → False := by
    intro h0
    have w0 : ¬b329 := fun hh => c682 hh
    exact c604 w0 h0
  have c686 : b327 → False := by
    intro h0
    have w0 : ¬b328 := fun hh => c684 hh
    exact c601 w0 h0
  have c688 : b326 → False := by
    intro h0
    have w0 : ¬b327 := fun hh => c686 hh
    exact c598 w0 h0
  have c690 : b325 → False := by
    intro h0
    have w0 : ¬b326 := fun hh => c688 hh
    exact c595 w0 h0
  have c692 : b324 → False := by
    intro h0
    have w0 : ¬b325 := fun hh => c690 hh
    exact c592 w0 h0
  have c694 : b323 → False := by
    intro h0
    have w0 : ¬b324 := fun hh => c692 hh
    exact c589 w0 h0
  have c696 : b322 → False := by
    intro h0
    have w0 : ¬b323 := fun hh => c694 hh
    exact c586 w0 h0
  have c698 : b321 → False := by
    intro h0
    have w0 : ¬b322 := fun hh => c696 hh
    exact c583 w0 h0
  have c699 : b288 → False := by
    intro h0
    have w0 : ¬b321 := fun hh => c698 hh
    exact c579 w0 h0
  have c700 : b320 → False := by
    intro h0
    have w0 : ¬b321 := fun hh => c698 hh
    exact c580 w0 h0
  have c701 : b295 → False := by
    intro h0
    have w0 : ¬b320 := fun hh => c700 hh
    exact c576 w0 h0
  have c706 : ¬p5 → b286 → False := by
    intro h0 h1
    have w0 : ¬b288 := fun hh => c699 hh
    have w1 : ¬p10 := fun hh => c677 hh
    have w2 : b287 := Classical.byContradiction (fun hh => c470 h0 h1 hh)
    have w3 : ¬p15 := fun hh => c664 w1 h0 hh
    exact c474 w3 w2 w0
  have c707 : b142 → ¬b187 → False := by
    intro h0 h1
    have w0 : p56 := Classical.byContradiction (fun hh => c152 h1 hh)
    have w1 : p4 := Classical.byContradiction (fun hh => c654 hh w0)
    have w2 : p55 := Classical.byContradiction (fun hh => c151 h1 hh)
    have w3 : p3 := Classical.byContradiction (fun hh => c651 hh w2)
    have w4 : ¬p2 := fun hh => c5 hh w3 h0
    have w5 : b286 := Classical.byContradiction (fun hh => c466 hh w4)
    have w6 : b141 := Classical.byContradiction (fun hh => c7 w4 hh h0)
    have w7 : ¬p5 := fun hh => c3 w6 w1 hh
    exact c706 w7 w5
  have c708 : ¬p6 → b144 → ¬b190 → False := by
    intro h0 h1 h2
    have w0 : b143 := Classical.byContradiction (fun hh => c14 h0 hh h1)
    have w1 : ¬p57 := fun hh => c658 hh h0
    have w2 : ¬b189 := fun hh => c163 w1 hh h2
    have w3 : p59 := Classical.byContradiction (fun hh => c158 w2 hh)
    have w4 : p60 := Classical.byContradiction (fun hh => c159 w2 hh)
    have w5 : p8 := Classical.byContradiction (fun hh => c627 hh w3)
    have w6 : p9 := Classical.byContradiction (fun hh => c648 w4 hh)
    exact c10 w0 w5 w6
  have c709 : ¬b142 → ¬b190 → False := by
    intro h0 h1
    have w0 : b145 := Classical.byContradiction (fun hh => c671 hh)
    have w1 : ¬b186 := fun hh => c681 hh
    have w2 : ¬p1 := fun hh => c16 hh h0 w0
    have w3 : b144 := Classical.byContradiction (fun hh => c18 w2 hh w0)
    have w4 : ¬p45 := fun hh => c670 w2 hh
    have w5 : p6 := Classical.byContradiction (fun hh => c708 hh w3 h1)
    have w6 : ¬p7 := fun hh => c12 w5 hh w3
    have w7 : ¬p5 := fun hh => c647 w6 hh
    have w8 : b141 := Classical.byContradiction (fun hh => c2 hh w7)
    have w9 : p34 := Classical.byContradiction (fun hh => c641 w7 hh)
    have w10 : ¬p50 := fun hh => c642 w2 w7 hh
    have w11 : ¬p48 := fun hh => c666 w2 w7 hh
    have w12 : ¬b286 := fun hh => c706 w7 hh
    have w13 : p2 := Classical.byContradiction (fun hh => c6 hh w8 h0)
    have w14 : ¬b185 := fun hh => c150 w1 w9 hh
    have w15 : b182 := Classical.byContradiction (fun hh => c134 hh w10)
    have w16 : p129 := Classical.byContradiction (fun hh => c465 w12 hh)
    have w17 : ¬p47 := fun hh => c668 hh w13
    have w18 : b183 := Classical.byContradiction (fun hh => c139 w11 w15 hh)
    have w19 : p27 := Classical.byContradiction (fun hh => c659 w16 hh w7)
    have w20 : b180 := Classical.byContradiction (fun hh => c128 hh w17)
    have w21 : ¬b184 := fun hh => c147 w14 w19 hh
    have w22 : b181 := Classical.byContradiction (fun hh => c132 w4 w20 hh)
    have w23 : p44 := Classical.byContradiction (fun hh => c143 hh w18 w21)
    exact c141 w23 w22 w21
  have c710 : ¬b286 → b142 → False := by
    intro h0 h1
    have w0 : p129 := Classical.byContradiction (fun hh => c465 h0 hh)
    have w1 : p2 := Classical.byContradiction (fun hh => c466 h0 hh)
    have w2 : p3 := Classical.byContradiction (fun hh => c643 w0 hh)
    exact c5 w1 w2 h1
  have c711 : ¬b190 → ¬b191 → False := by
    intro h0 h1
    have w0 : b145 := Classical.byContradiction (fun hh => c671 hh)
    have w1 : b142 := Classical.byContradiction (fun hh => c709 hh h0)
    have w2 : b187 := Classical.byContradiction (fun hh => c707 w1 hh)
    have w3 : b286 := Classical.byContradiction (fun hh => c710 hh w1)
    have w4 : p5 := Classical.byContradiction (fun hh => c706 hh w3)
    have w5 : p7 := Classical.byContradiction (fun hh => c647 hh w4)
    have w6 : p3 := Classical.byContradiction (fun hh => c656 w4 hh)
    have w7 : ¬p2 := fun hh => c5 hh w6 w1
    have w8 : ¬p53 := fun hh => c653 w7 hh
    have w9 : b188 := Classical.byContradiction (fun hh => c156 w8 w2 hh)
    have w10 : ¬p52 := fun hh => c165 hh w9 h1
    have w11 : ¬p1 := fun hh => c626 w10 hh
    have w12 : b144 := Classical.byContradiction (fun hh => c18 w11 hh w0)
    have w13 : p6 := Classical.byContradiction (fun hh => c708 hh w12 h0)
    exact c12 w13 w5 w12
  have c712 : b190 → ¬b191 → False := by
    intro h0 h1
    have w0 : b145 := Classical.byContradiction (fun hh => c671 hh)
    have w1 : p52 := Classical.byContradiction (fun hh => c167 hh h0 h1)
    have w2 : p1 := Classical.byContradiction (fun hh => c645 hh w1)
    have w3 : ¬b188 := fun hh => c165 w1 hh h1
    have w4 : b142 := Classical.byContradiction (fun hh => c16 w2 hh w0)
    have w5 : b187 := Classical.byContradiction (fun hh => c707 w4 hh)
    have w6 : b286 := Classical.byContradiction (fun hh => c710 hh w4)
    have w7 : p53 := Classical.byContradiction (fun hh => c156 hh w5 w3)
    have w8 : p5 := Classical.byContradiction (fun hh => c706 hh w6)
    have w9 : p2 := Classical.byContradiction (fun hh => c653 hh w7)
    have w10 : p3 := Classical.byContradiction (fun hh => c656 w8 hh)
    exact c5 w9 w10 w4
  have c713 : ¬b191 → False := by
    intro h0
    have w0 : b190 := Classical.byContradiction (fun hh => c711 hh h0)
    exact c712 w0 h0
  have c714 : ¬p1 → p5 → False := by
    intro h0 h1
    have w0 : ¬b193 := fun hh => c683 hh
    have w1 : b191 := Classical.byContradiction (fun hh => c713 hh)
    have w2 : ¬b295 := fun hh => c701 hh
    have w3 : b145 := Classical.byContradiction (fun hh => c671 hh)
    have w4 : ¬b294 := fun hh => c499 w2 h1 hh
    have w5 : ¬b192 := fun hh => c174 w0 h1 hh
    have w6 : ¬p11 := fun hh => c171 w5 hh w1
    have w7 : p27 := Classical.byContradiction (fun hh => c655 hh w6)
    have w8 : ¬b293 := fun hh => c496 w4 w7 hh
    have w9 : p7 := Classical.byContradiction (fun hh => c647 hh h1)
    have w10 : b144 := Classical.byContradiction (fun hh => c18 h0 hh w3)
    have w11 : ¬b292 := fun hh => c492 h0 hh w8
    have w12 : ¬p6 := fun hh => c12 hh w9 w10
    have w13 : b143 := Classical.byContradiction (fun hh => c14 w12 hh w10)
    have w14 : ¬p132 := fun hh => c649 hh w12
    have w15 : ¬b291 := fun hh => c488 w14 hh w11
    have w16 : p8 := Classical.byContradiction (fun hh => c483 w15 hh)
    have w17 : p134 := Classical.byContradiction (fun hh => c484 w15 hh)
    have w18 : ¬p9 := fun hh => c10 w13 w16 hh
    exact c650 w17 w18
  have c715 : p5 → False := by
    intro h0
    have w0 : ¬b193 := fun hh => c683 hh
    have w1 : ¬b295 := fun hh => c701 hh
    have w2 : b191 := Classical.byContradiction (fun hh => c713 hh)
    have w3 : b145 := Classical.byContradiction (fun hh => c671 hh)
    have w4 : ¬b192 := fun hh => c174 w0 h0 hh
    have w5 : ¬b294 := fun hh => c499 w1 h0 hh
    have w6 : p3 := Classical.byContradiction (fun hh => c656 h0 hh)
    have w7 : ¬p11 := fun hh => c171 w4 hh w2
    have w8 : p27 := Classical.byContradiction (fun hh => c655 hh w7)
    have w9 : ¬b293 := fun hh => c496 w5 w8 hh
    have w10 : p1 := Classical.byContradiction (fun hh => c714 hh h0)
    have w11 : b142 := Classical.byContradiction (fun hh => c16 w10 hh w3)
    have w12 : ¬b290 := fun hh => c490 w10 hh w9
    have w13 : ¬p2 := fun hh => c5 hh w6 w11
    have w14 : ¬p130 := fun hh => c652 w13 hh
    have w15 : b141 := Classical.byContradiction (fun hh => c7 w13 hh w11)
    have w16 : ¬b289 := fun hh => c481 w14 hh w12
    have w17 : ¬p4 := fun hh => c3 w15 hh h0
    exact c476 w16 w17
  have c717 : ¬p34 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c715 hh
    exact c641 w0 h0
  have c718 : b286 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c715 hh
    exact c706 w0 h0
  have c721 : b185 → False := by
    intro h0
    have w0 : p34 := Classical.byContradiction (fun hh => c717 hh)
    have w1 : ¬b186 := fun hh => c681 hh
    exact c150 w1 w0 h0
  have c724 : ¬p129 → False := by
    intro h0
    have w0 : ¬b286 := fun hh => c718 hh
    exact c465 w0 h0
  have c725 : ¬p2 → False := by
    intro h0
    have w0 : ¬b286 := fun hh => c718 hh
    exact c466 w0 h0
  have c727 : b142 → False := by
    intro h0
    have w0 : ¬b286 := fun hh => c718 hh
    exact c710 w0 h0
  have c729 : ¬p27 → False := by
    intro h0
    have w0 : p129 := Classical.byContradiction (fun hh => c724 hh)
    have w1 : ¬p5 := fun hh => c715 hh
    exact c659 w0 h0 w1
  have c730 : p47 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c725 hh)
    exact c668 h0 w0
  have c731 : p1 → False := by
    intro h0
    have w0 : ¬b142 := fun hh => c727 hh
    have w1 : b145 := Classical.byContradiction (fun hh => c671 hh)
    exact c16 h0 w0 w1
  have c732 : b184 → False := by
    intro h0
    have w0 : p27 := Classical.byContradiction (fun hh => c729 hh)
    have w1 : ¬b185 := fun hh => c721 hh
    exact c147 w1 w0 h0
  have c733 : ¬b180 → False := by
    intro h0
    have w0 : ¬p47 := fun hh => c730 hh
    exact c128 h0 w0
  have c736 : p45 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c731 hh
    exact c670 w0 h0
  have c737 : p50 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c731 hh
    have w1 : ¬p5 := fun hh => c715 hh
    exact c642 w0 w1 h0
  have c738 : p48 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c731 hh
    have w1 : ¬p5 := fun hh => c715 hh
    exact c666 w0 w1 h0
  have c739 : ¬b181 → False := by
    intro h0
    have w0 : b180 := Classical.byContradiction (fun hh => c733 hh)
    have w1 : ¬p45 := fun hh => c736 hh
    exact c132 w1 w0 h0
  have c740 : ¬b182 → False := by
    intro h0
    have w0 : ¬p50 := fun hh => c737 hh
    exact c134 h0 w0
  have c741 : p44 → False := by
    intro h0
    have w0 : b181 := Classical.byContradiction (fun hh => c739 hh)
    have w1 : ¬b184 := fun hh => c732 hh
    exact c141 h0 w0 w1
  have c742 : ¬b183 → False := by
    intro h0
    have w0 : b182 := Classical.byContradiction (fun hh => c740 hh)
    have w1 : ¬p48 := fun hh => c738 hh
    exact c139 w1 w0 h0
  have c743 : False := by
    have w0 : ¬p44 := fun hh => c741 hh
    have w1 : b183 := Classical.byContradiction (fun hh => c742 hh)
    have w2 : ¬b184 := fun hh => c732 hh
    exact c143 w0 w1 w2
  exact c743

private theorem ar2_5_367 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_5_370 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar2_5_371 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_5_372 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_5_373 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_5_374 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_5_375 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_5_376 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_5_377 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_5_380 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r2 + (-1 * r1)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_381 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar2_5_382 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → ¬((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_5_387 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_5_389 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar2_5_390 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → (((2 * r2) + r1 + (-3 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_393 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ¬((r2 + (-1 * r0)) ≤ 1) → False := by omega
private theorem ar2_5_394 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → (r2 ≤ 1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_396 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_5_397 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_5_398 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r0)) ≤ 1) → ¬((r1 + (-1 * r2)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_399 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r2) + r1 + (-3 * r3)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_400 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar2_5_401 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar2_5_405 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_5_407 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬(r0 ≤ 0) → False := by omega
theorem u2_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) ∨ (if (r2 ≤ 0) then (¬(if (((r0 + r1 + r3 + k) % 2) = 0) then (((r0 + r1 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r1 + r3 + (-1 * k)) ≤ 0) then (((r0 + r1 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r3)) ≤ 0) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)) ∨ ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∨ (r1 ≤ 0) ∨ (¬((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1)) ∨ ((r1 + (-1 * r2)) ≥ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) then (((2 * r0) + r2 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r1 ≤ 0) ∧ ((((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -2) ∧ (¬(((1 + r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + (-1 * r2)) ≥ -2)) ∧ (¬(r0 ≤ 0))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1) then (((3 * r0) + r2 + (-1 * r1)) ≤ -2) else (((r0 + (-1 * r2) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + (-1 * r3)) ≤ -1)) ∧ ((¬((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)) ∨ (¬((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ ((r0 ≤ 0) ∨ (¬(((1 + r0 + r2 + k + r3) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1)) ∨ ((r0 + (-1 * r2)) ≥ -1))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r3)) ≤ 0) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)) ∨ ((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9) then (((2 * r1) + r2 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -2) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ -2)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r2 ≤ 1) then (if (((r0 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r2 + (-1 * r0)) ≤ 1) ∧ (if ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) then (¬(((2 * r2) + r1 + (-3 * r3)) ≤ -1)) else (((r2 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + r0 + r1 + (-1 * r3)) ≤ -1))))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p4 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p7 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r2 ≤ 0)
  let p11 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p12 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p13 : Prop := (r0 ≤ 0)
  let p14 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ 0)
  let p15 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -1)
  let p16 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p17 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p18 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p19 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p20 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p21 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p22 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p23 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)
  let p24 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p25 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p26 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p27 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p28 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p29 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p30 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p31 : Prop := ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p32 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p33 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p34 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p35 : Prop := (r1 ≤ 0)
  let p36 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p37 : Prop := ((r1 + (-1 * r2)) ≥ -1)
  let p38 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p39 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p40 : Prop := (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4)
  let p41 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p42 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9)
  let p43 : Prop := (((2 * r0) + r2 + (-1 * r1)) ≤ 3)
  let p44 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p45 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p46 : Prop := ((r0 + (-1 * r2)) ≤ -1)
  let p47 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p48 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p49 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p50 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p51 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p52 : Prop := ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -2)
  let p53 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p54 : Prop := ((r0 + (-1 * r2)) ≥ -2)
  let p55 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p56 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0)
  let p57 : Prop := ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1)
  let p58 : Prop := (((3 * r0) + r2 + (-1 * r1)) ≤ -2)
  let p59 : Prop := ((r0 + (-1 * r2) + r3) ≤ 1)
  let p60 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2)
  let p61 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)
  let p62 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p63 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p64 : Prop := ((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)
  let p65 : Prop := ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)
  let p66 : Prop := ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p67 : Prop := ((r0 + (-1 * r2)) ≥ -1)
  let p68 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p69 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p70 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p71 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p72 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p73 : Prop := (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4)
  let p74 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p75 : Prop := ((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)
  let p76 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9)
  let p77 : Prop := (((2 * r1) + r2 + (-1 * r0)) ≤ 3)
  let p78 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 4)
  let p79 : Prop := (((2 * r1) + (-1 * r0)) ≤ 0)
  let p80 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p81 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -2)
  let p82 : Prop := ((r1 + (-1 * r2)) ≥ -2)
  let p83 : Prop := (r2 ≤ 1)
  let p84 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p85 : Prop := (((2 * r0) + r1 + (-1 * r3)) ≤ -1)
  let p86 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p87 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -2)
  let p88 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0)
  let p89 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p90 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p91 : Prop := ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p92 : Prop := (((2 * r2) + r1 + (-3 * r3)) ≤ -1)
  let p93 : Prop := ((r2 + r0 + r1 + (-1 * r3)) ≤ -1)
  let b94 : Prop := ((¬p4) ∨ (¬p5))
  let b95 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b94))
  let b96 : Prop := ((¬p8) ∨ (¬p9))
  let b97 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b96))
  let b98 : Prop := ((p1) ∧ (b95) ∨ ¬(p1) ∧ (b97))
  let b99 : Prop := ((p12) ∧ (¬p13))
  let b100 : Prop := ((p15) ∧ (¬p13))
  let b101 : Prop := ((p16) ∧ (¬p17) ∨ ¬(p16) ∧ (¬p18))
  let b102 : Prop := ((¬p13) ∧ (b101))
  let b103 : Prop := ((p14) ∧ (b100) ∨ ¬(p14) ∧ (b102))
  let b104 : Prop := ((p11) ∧ (b99) ∨ ¬(p11) ∧ (b103))
  let b105 : Prop := ((¬p21) ∨ (¬p5))
  let b106 : Prop := ((p2) ∧ (¬p3) ∨ ¬(p2) ∧ (b105))
  let b107 : Prop := ((¬p24) ∨ (¬p25))
  let b108 : Prop := ((p22) ∧ (¬p23) ∨ ¬(p22) ∧ (b107))
  let b109 : Prop := ((p20) ∧ (b106) ∨ ¬(p20) ∧ (b108))
  let b110 : Prop := ((p19) ∧ (b109))
  let b111 : Prop := ((¬p30) ∨ (p31))
  let b112 : Prop := ((¬p29) ∨ (b111))
  let b113 : Prop := ((p28) ∨ (b112))
  let b114 : Prop := ((p27) ∧ (b113))
  let b115 : Prop := ((p19) ∧ (b114))
  let b116 : Prop := ((p32) ∧ (p27))
  let b117 : Prop := ((¬p36) ∨ (p37))
  let b118 : Prop := ((p35) ∨ (b117))
  let b119 : Prop := ((¬p34) ∨ (b118))
  let b120 : Prop := ((p33) ∧ (b119))
  let b121 : Prop := ((p19) ∧ (b120))
  let b122 : Prop := ((p38) ∧ (p33))
  let b123 : Prop := ((p32) ∧ (b122))
  let b124 : Prop := ((b121) ∨ (b123))
  let b125 : Prop := ((b116) ∨ (b124))
  let b126 : Prop := ((b115) ∨ (b125))
  let b127 : Prop := ((p26) ∨ (b126))
  let b128 : Prop := ((¬p39) ∨ (p40))
  let b129 : Prop := ((p19) ∧ (b128))
  let b130 : Prop := ((p44) ∧ (p45))
  let b131 : Prop := ((p42) ∧ (p43) ∨ ¬(p42) ∧ (b130))
  let b132 : Prop := ((¬p41) ∨ (b131))
  let b133 : Prop := ((p32) ∧ (b132))
  let b134 : Prop := ((b129) ∨ (b133))
  let b135 : Prop := ((p13) ∧ (b127) ∨ ¬(p13) ∧ (b134))
  let b136 : Prop := ((¬p48) ∧ (¬p49))
  let b137 : Prop := ((p47) ∧ (b136))
  let b138 : Prop := ((p32) ∧ (b137))
  let b139 : Prop := ((p46) ∧ (b138))
  let b140 : Prop := ((¬p51) ∧ (¬p13))
  let b141 : Prop := ((p50) ∧ (b140))
  let b142 : Prop := ((p27) ∧ (b141))
  let b143 : Prop := ((¬p54) ∧ (¬p13))
  let b144 : Prop := ((¬p53) ∧ (b143))
  let b145 : Prop := ((p52) ∧ (b144))
  let b146 : Prop := ((p33) ∧ (b145))
  let b147 : Prop := ((b142) ∨ (b146))
  let b148 : Prop := ((p35) ∧ (b147))
  let b149 : Prop := ((p59) ∧ (p60))
  let b150 : Prop := ((p57) ∧ (p58) ∨ ¬(p57) ∧ (b149))
  let b151 : Prop := ((p56) ∧ (b150) ∨ ¬(p56) ∧ (¬p61))
  let b152 : Prop := ((p55) ∧ (b151))
  let b153 : Prop := ((p46) ∧ (b152))
  let b154 : Prop := ((¬p64) ∨ (¬p65))
  let b155 : Prop := ((¬p63) ∧ (b154))
  let b156 : Prop := ((p62) ∧ (b155))
  let b157 : Prop := ((¬p66) ∨ (p67))
  let b158 : Prop := ((¬p53) ∨ (b157))
  let b159 : Prop := ((p13) ∨ (b158))
  let b160 : Prop := ((p33) ∧ (b159))
  let b161 : Prop := ((¬p69) ∨ (p70))
  let b162 : Prop := ((¬p51) ∨ (b161))
  let b163 : Prop := ((p68) ∨ (b162))
  let b164 : Prop := ((p27) ∧ (b163))
  let b165 : Prop := ((b160) ∨ (b164))
  let b166 : Prop := ((¬p72) ∨ (p73))
  let b167 : Prop := ((p46) ∧ (b166))
  let b168 : Prop := ((p71) ∧ (b167))
  let b169 : Prop := ((p78) ∧ (p79))
  let b170 : Prop := ((p76) ∧ (p77) ∨ ¬(p76) ∧ (b169))
  let b171 : Prop := ((¬p75) ∨ (b170))
  let b172 : Prop := ((p74) ∧ (b171))
  let b173 : Prop := ((b168) ∨ (b172))
  let b174 : Prop := ((p35) ∧ (b165) ∨ ¬(p35) ∧ (b173))
  let b175 : Prop := ((¬p29) ∧ (¬p35))
  let b176 : Prop := ((p80) ∧ (b175))
  let b177 : Prop := ((p27) ∧ (b176))
  let b178 : Prop := ((p19) ∧ (b177))
  let b179 : Prop := ((¬p82) ∧ (¬p35))
  let b180 : Prop := ((¬p34) ∧ (b179))
  let b181 : Prop := ((p81) ∧ (b180))
  let b182 : Prop := ((p33) ∧ (b181))
  let b183 : Prop := ((p19) ∧ (b182))
  let b184 : Prop := ((b178) ∨ (b183))
  let b185 : Prop := ((p13) ∧ (b184))
  let b186 : Prop := ((¬p86) ∧ (¬p87))
  let b187 : Prop := ((¬p85) ∧ (b186))
  let b188 : Prop := ((¬p85) ∧ (¬p12))
  let b189 : Prop := ((p14) ∧ (b188))
  let b190 : Prop := ((p89) ∧ (b189))
  let b191 : Prop := ((p88) ∨ (b190))
  let b192 : Prop := ((p84) ∧ (b187) ∨ ¬(p84) ∧ (b191))
  let b193 : Prop := ((¬p14) ∧ (¬p13))
  let b194 : Prop := ((p11) ∧ (b192) ∨ ¬(p11) ∧ (b193))
  let b195 : Prop := ((p74) ∧ (¬p93))
  let b196 : Prop := ((p91) ∧ (¬p92) ∨ ¬(p91) ∧ (b195))
  let b197 : Prop := ((p90) ∧ (b196))
  let b198 : Prop := ((p83) ∧ (b194) ∨ ¬(p83) ∧ (b197))
  let b199 : Prop := ((b185) ∨ (b198))
  let b200 : Prop := ((b174) ∨ (b199))
  let b201 : Prop := ((b156) ∨ (b200))
  let b202 : Prop := ((b153) ∨ (b201))
  let b203 : Prop := ((b148) ∨ (b202))
  let b204 : Prop := ((b139) ∨ (b203))
  let b205 : Prop := ((b135) ∨ (b204))
  let b206 : Prop := ((b110) ∨ (b205))
  let b207 : Prop := ((p10) ∧ (¬b104) ∨ ¬(p10) ∧ (b206))
  let b208 : Prop := ((¬b98) ∨ (b207))
  simp only [ite_prop_iff_or]
  change b208
  apply Classical.byContradiction
  intro bad
  have c3 : b94 → p4 → p5 → False := gateRule0 p4 p5
  have c5 : p2 → p3 → b95 → False := gateRule1 p2 p3 b94
  have c7 : ¬p2 → ¬b94 → b95 → False := gateRule2 p2 p3 b94
  have c12 : p6 → p7 → b97 → False := gateRule1 p6 p7 b96
  have c16 : p1 → ¬b95 → b98 → False := gateRule3 p1 b95 b97
  have c18 : ¬p1 → ¬b97 → b98 → False := gateRule4 p1 b95 b97
  have c20 : b99 → p13 → False := gateRule22 p12 p13
  have c23 : b100 → p13 → False := gateRule22 p15 p13
  have c29 : b102 → p13 → False := gateRule8 p13 b101
  have c33 : p14 → ¬b100 → b103 → False := gateRule3 p14 b100 b102
  have c35 : ¬p14 → ¬b102 → b103 → False := gateRule4 p14 b100 b102
  have c37 : p11 → ¬b99 → b104 → False := gateRule3 p11 b99 b103
  have c39 : ¬p11 → ¬b103 → b104 → False := gateRule4 p11 b99 b103
  have c40 : ¬b105 → ¬p21 → False := gateRule11 p21 p5
  have c41 : ¬b105 → ¬p5 → False := gateRule12 p21 p5
  have c43 : p2 → ¬p3 → ¬b106 → False := gateRule20 p2 p3 b105
  have c45 : ¬p2 → b105 → ¬b106 → False := gateRule13 p2 p3 b105
  have c47 : ¬b107 → ¬p24 → False := gateRule11 p24 p25
  have c48 : ¬b107 → ¬p25 → False := gateRule12 p24 p25
  have c50 : p22 → ¬p23 → ¬b108 → False := gateRule20 p22 p23 b107
  have c52 : ¬p22 → b107 → ¬b108 → False := gateRule13 p22 p23 b107
  have c54 : p20 → b106 → ¬b109 → False := gateRule16 p20 b106 b108
  have c56 : ¬p20 → b108 → ¬b109 → False := gateRule17 p20 b106 b108
  have c60 : ¬b110 → p19 → b109 → False := gateRule15 p19 b109
  have c78 : ¬b116 → p32 → p27 → False := gateRule15 p32 p27
  have c96 : ¬b122 → p38 → p33 → False := gateRule15 p38 p33
  have c99 : ¬b123 → p32 → b122 → False := gateRule15 p32 b122
  have c101 : ¬b124 → b123 → False := gateRule19 b121 b123
  have c103 : ¬b125 → b116 → False := gateRule18 b116 b124
  have c104 : ¬b125 → b124 → False := gateRule19 b116 b124
  have c107 : ¬b126 → b125 → False := gateRule19 b115 b125
  have c110 : ¬b127 → b126 → False := gateRule19 p26 b126
  have c125 : ¬b132 → ¬p41 → False := gateRule14 p41 b131
  have c130 : ¬b133 → p32 → b132 → False := gateRule15 p32 b132
  have c132 : ¬b134 → b133 → False := gateRule19 b129 b133
  have c134 : p13 → b127 → ¬b135 → False := gateRule16 p13 b127 b134
  have c136 : ¬p13 → b134 → ¬b135 → False := gateRule17 p13 b127 b134
  have c324 : p91 → ¬p92 → ¬b196 → False := gateRule20 p91 p92 b195
  have c330 : ¬b197 → p90 → b196 → False := gateRule15 p90 b196
  have c333 : ¬p83 → b197 → ¬b198 → False := gateRule17 p83 b194 b197
  have c336 : ¬b199 → b198 → False := gateRule19 b185 b198
  have c339 : ¬b200 → b199 → False := gateRule19 b174 b199
  have c342 : ¬b201 → b200 → False := gateRule19 b156 b200
  have c345 : ¬b202 → b201 → False := gateRule19 b153 b201
  have c348 : ¬b203 → b202 → False := gateRule19 b148 b202
  have c351 : ¬b204 → b203 → False := gateRule19 b139 b203
  have c353 : ¬b205 → b135 → False := gateRule18 b135 b204
  have c354 : ¬b205 → b204 → False := gateRule19 b135 b204
  have c356 : ¬b206 → b110 → False := gateRule18 b110 b205
  have c357 : ¬b206 → b205 → False := gateRule19 b110 b205
  have c359 : p10 → ¬b104 → ¬b207 → False := gateRule20 p10 b104 b206
  have c361 : ¬p10 → b206 → ¬b207 → False := gateRule13 p10 b104 b206
  have c363 : ¬b208 → ¬b98 → False := gateRule14 b98 b207
  have c364 : ¬b208 → b207 → False := gateRule21 b98 b207
  have c366 : b208 → False := bad
  have c367 : ¬p32 → ¬p19 → False := ar2_5_367 k r0 r1 r2 r3 dom
  have c370 : ¬p38 → False := ar2_5_370 k r0 r1 r2 r3 dom
  have c371 : ¬p27 → ¬p33 → False := ar2_5_371 k r0 r1 r2 r3 dom
  have c372 : p91 → ¬p2 → False := ar2_5_372 k r0 r1 r2 r3 dom
  have c373 : p10 → ¬p13 → False := ar2_5_373 k r0 r1 r2 r3 dom
  have c374 : ¬p20 → ¬p91 → p22 → False := ar2_5_374 k r0 r1 r2 r3 dom
  have c375 : p24 → ¬p4 → ¬p20 → False := ar2_5_375 k r0 r1 r2 r3 dom
  have c376 : p21 → ¬p4 → False := ar2_5_376 k r0 r1 r2 r3 dom
  have c377 : ¬p1 → p20 → False := ar2_5_377 k r0 r1 r2 r3 dom
  have c380 : ¬p1 → ¬p32 → p6 → False := ar2_5_380 k r0 r1 r2 r3 dom
  have c381 : ¬p6 → p41 → ¬p19 → False := ar2_5_381 k r0 r1 r2 r3 dom
  have c382 : p41 → ¬p19 → ¬p91 → False := ar2_5_382 k r0 r1 r2 r3 dom
  have c387 : ¬p1 → p6 → ¬p91 → False := ar2_5_387 k r0 r1 r2 r3 dom
  have c389 : ¬p1 → p24 → False := ar2_5_389 k r0 r1 r2 r3 dom
  have c390 : ¬p7 → p92 → False := ar2_5_390 k r0 r1 r2 r3 dom
  have c393 : ¬p7 → ¬p90 → False := ar2_5_393 k r0 r1 r2 r3 dom
  have c394 : ¬p7 → p83 → p6 → False := ar2_5_394 k r0 r1 r2 r3 dom
  have c396 : ¬p6 → p22 → False := ar2_5_396 k r0 r1 r2 r3 dom
  have c397 : p83 → p1 → False := ar2_5_397 k r0 r1 r2 r3 dom
  have c398 : ¬p90 → ¬p19 → ¬p3 → False := ar2_5_398 k r0 r1 r2 r3 dom
  have c399 : p92 → ¬p19 → ¬p3 → False := ar2_5_399 k r0 r1 r2 r3 dom
  have c400 : p24 → p2 → ¬p20 → False := ar2_5_400 k r0 r1 r2 r3 dom
  have c401 : p2 → ¬p20 → p23 → ¬p3 → False := ar2_5_401 k r0 r1 r2 r3 dom
  have c405 : p13 → ¬p20 → p25 → ¬p5 → False := ar2_5_405 k r0 r1 r2 r3 dom
  have c407 : p24 → ¬p20 → ¬p13 → False := ar2_5_407 k r0 r1 r2 r3 dom
  have c408 : ¬b98 → False := by
    intro h0
    have w0 : ¬b208 := fun hh => c366 hh
    exact c363 w0 h0
  have c409 : b207 → False := by
    intro h0
    have w0 : ¬b208 := fun hh => c366 hh
    exact c364 w0 h0
  have c410 : p10 → False := by
    intro h0
    have w0 : ¬b207 := fun hh => c409 hh
    have w1 : b104 := Classical.byContradiction (fun hh => c359 h0 hh w0)
    have w2 : p13 := Classical.byContradiction (fun hh => c373 h0 hh)
    have w3 : ¬b99 := fun hh => c20 hh w2
    have w4 : ¬b100 := fun hh => c23 hh w2
    have w5 : ¬b102 := fun hh => c29 hh w2
    have w6 : ¬p11 := fun hh => c37 hh w3 w1
    have w7 : b103 := Classical.byContradiction (fun hh => c39 w6 hh w1)
    have w8 : ¬p14 := fun hh => c33 hh w4 w7
    exact c35 w8 w5 w7
  have c411 : b206 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c410 hh
    have w1 : ¬b207 := fun hh => c409 hh
    exact c361 w0 h0 w1
  have c412 : b110 → False := by
    intro h0
    have w0 : ¬b206 := fun hh => c411 hh
    exact c356 w0 h0
  have c413 : b205 → False := by
    intro h0
    have w0 : ¬b206 := fun hh => c411 hh
    exact c357 w0 h0
  have c414 : b135 → False := by
    intro h0
    have w0 : ¬b205 := fun hh => c413 hh
    exact c353 w0 h0
  have c415 : b204 → False := by
    intro h0
    have w0 : ¬b205 := fun hh => c413 hh
    exact c354 w0 h0
  have c417 : b203 → False := by
    intro h0
    have w0 : ¬b204 := fun hh => c415 hh
    exact c351 w0 h0
  have c419 : b202 → False := by
    intro h0
    have w0 : ¬b203 := fun hh => c417 hh
    exact c348 w0 h0
  have c421 : b201 → False := by
    intro h0
    have w0 : ¬b202 := fun hh => c419 hh
    exact c345 w0 h0
  have c423 : b200 → False := by
    intro h0
    have w0 : ¬b201 := fun hh => c421 hh
    exact c342 w0 h0
  have c425 : b199 → False := by
    intro h0
    have w0 : ¬b200 := fun hh => c423 hh
    exact c339 w0 h0
  have c427 : b198 → False := by
    intro h0
    have w0 : ¬b199 := fun hh => c425 hh
    exact c336 w0 h0
  have c428 : p6 → p83 → False := by
    intro h0 h1
    have w0 : b98 := Classical.byContradiction (fun hh => c408 hh)
    have w1 : ¬p1 := fun hh => c397 h1 hh
    have w2 : b97 := Classical.byContradiction (fun hh => c18 w1 hh w0)
    have w3 : ¬p7 := fun hh => c12 h0 hh w2
    exact c394 w3 h1 h0
  have c429 : b132 → p32 → False := by
    intro h0 h1
    have w0 : p38 := Classical.byContradiction (fun hh => c370 hh)
    have w1 : ¬b135 := fun hh => c414 hh
    have w2 : b133 := Classical.byContradiction (fun hh => c130 hh h1 h0)
    have w3 : b134 := Classical.byContradiction (fun hh => c132 hh w2)
    have w4 : p13 := Classical.byContradiction (fun hh => c136 hh w3 w1)
    have w5 : ¬b127 := fun hh => c134 w4 hh w1
    have w6 : ¬b126 := fun hh => c110 w5 hh
    have w7 : ¬b125 := fun hh => c107 w6 hh
    have w8 : ¬b116 := fun hh => c103 w7 hh
    have w9 : ¬b124 := fun hh => c104 w7 hh
    have w10 : ¬p27 := fun hh => c78 w8 h1 hh
    have w11 : ¬b123 := fun hh => c101 w9 hh
    have w12 : p33 := Classical.byContradiction (fun hh => c371 w10 hh)
    have w13 : ¬b122 := fun hh => c99 w11 h1 hh
    exact c96 w13 w0 w12
  have c430 : p83 → False := by
    intro h0
    have w0 : ¬b110 := fun hh => c412 hh
    have w1 : ¬p1 := fun hh => c397 h0 hh
    have w2 : ¬p20 := fun hh => c377 w1 hh
    have w3 : ¬p24 := fun hh => c389 w1 hh
    have w4 : b107 := Classical.byContradiction (fun hh => c47 hh w3)
    have w5 : ¬p6 := fun hh => c428 hh h0
    have w6 : ¬p22 := fun hh => c396 w5 hh
    have w7 : b108 := Classical.byContradiction (fun hh => c52 w6 w4 hh)
    have w8 : b109 := Classical.byContradiction (fun hh => c56 w2 w7 hh)
    have w9 : ¬p19 := fun hh => c60 w0 hh w8
    have w10 : p32 := Classical.byContradiction (fun hh => c367 hh w9)
    have w11 : ¬p41 := fun hh => c381 w5 hh w9
    have w12 : b132 := Classical.byContradiction (fun hh => c125 hh w11)
    exact c429 w12 w10
  have c431 : b197 → False := by
    intro h0
    have w0 : ¬p83 := fun hh => c430 hh
    have w1 : ¬b198 := fun hh => c427 hh
    exact c333 w0 h0 w1
  have c433 : p2 → b95 → ¬b106 → False := by
    intro h0 h1 h2
    have w0 : ¬p3 := fun hh => c5 h0 hh h1
    exact c43 h0 w0 h2
  have c434 : b95 → ¬b106 → False := by
    intro h0 h1
    have w0 : ¬p2 := fun hh => c433 hh h0 h1
    have w1 : b94 := Classical.byContradiction (fun hh => c7 w0 hh h0)
    have w2 : ¬b105 := fun hh => c45 w0 hh h1
    have w3 : p21 := Classical.byContradiction (fun hh => c40 w2 hh)
    have w4 : p4 := Classical.byContradiction (fun hh => c376 w3 hh)
    have w5 : p5 := Classical.byContradiction (fun hh => c41 w2 hh)
    exact c3 w1 w4 w5
  have c435 : p20 → ¬b109 → False := by
    intro h0 h1
    have w0 : b98 := Classical.byContradiction (fun hh => c408 hh)
    have w1 : ¬b106 := fun hh => c54 h0 hh h1
    have w2 : p1 := Classical.byContradiction (fun hh => c377 hh h0)
    have w3 : b95 := Classical.byContradiction (fun hh => c16 w2 hh w0)
    exact c434 w3 w1
  have c440 : ¬p32 → ¬p1 → False := by
    intro h0 h1
    have w0 : ¬b110 := fun hh => c412 hh
    have w1 : ¬p24 := fun hh => c389 h1 hh
    have w2 : b107 := Classical.byContradiction (fun hh => c47 hh w1)
    have w3 : ¬p20 := fun hh => c377 h1 hh
    have w4 : p19 := Classical.byContradiction (fun hh => c367 h0 hh)
    have w5 : ¬p6 := fun hh => c380 h1 h0 hh
    have w6 : ¬b109 := fun hh => c60 w0 w4 hh
    have w7 : ¬p22 := fun hh => c396 w5 hh
    have w8 : ¬b108 := fun hh => c56 w3 hh w6
    exact c52 w7 w2 w8
  have c441 : ¬p6 → ¬p1 → False := by
    intro h0 h1
    have w0 : ¬b110 := fun hh => c412 hh
    have w1 : p32 := Classical.byContradiction (fun hh => c440 hh h1)
    have w2 : ¬b132 := fun hh => c429 hh w1
    have w3 : p41 := Classical.byContradiction (fun hh => c125 w2 hh)
    have w4 : ¬p24 := fun hh => c389 h1 hh
    have w5 : b107 := Classical.byContradiction (fun hh => c47 hh w4)
    have w6 : ¬p20 := fun hh => c377 h1 hh
    have w7 : ¬p22 := fun hh => c396 h0 hh
    have w8 : p19 := Classical.byContradiction (fun hh => c381 h0 w3 hh)
    have w9 : b108 := Classical.byContradiction (fun hh => c52 w7 w5 hh)
    have w10 : ¬b109 := fun hh => c60 w0 w8 hh
    exact c56 w6 w9 w10
  have c442 : ¬p1 → False := by
    intro h0
    have w0 : b98 := Classical.byContradiction (fun hh => c408 hh)
    have w1 : ¬b197 := fun hh => c431 hh
    have w2 : b97 := Classical.byContradiction (fun hh => c18 h0 hh w0)
    have w3 : p6 := Classical.byContradiction (fun hh => c441 hh h0)
    have w4 : p91 := Classical.byContradiction (fun hh => c387 h0 w3 hh)
    have w5 : ¬p7 := fun hh => c12 w3 hh w2
    have w6 : ¬p92 := fun hh => c390 w5 hh
    have w7 : p90 := Classical.byContradiction (fun hh => c393 w5 hh)
    have w8 : b196 := Classical.byContradiction (fun hh => c324 w4 w6 hh)
    exact c330 w1 w7 w8
  have c443 : ¬b95 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c442 hh)
    have w1 : b98 := Classical.byContradiction (fun hh => c408 hh)
    exact c16 w0 h0 w1
  have c445 : p41 → ¬p19 → False := by
    intro h0 h1
    have w0 : ¬b197 := fun hh => c431 hh
    have w1 : b95 := Classical.byContradiction (fun hh => c443 hh)
    have w2 : p91 := Classical.byContradiction (fun hh => c382 h0 h1 hh)
    have w3 : p2 := Classical.byContradiction (fun hh => c372 w2 hh)
    have w4 : ¬p3 := fun hh => c5 w3 hh w1
    have w5 : ¬p92 := fun hh => c399 hh h1 w4
    have w6 : p90 := Classical.byContradiction (fun hh => c398 hh h1 w4)
    have w7 : b196 := Classical.byContradiction (fun hh => c324 w2 w5 hh)
    exact c330 w0 w6 w7
  have c446 : ¬p19 → False := by
    intro h0
    have w0 : p32 := Classical.byContradiction (fun hh => c367 hh h0)
    have w1 : ¬b132 := fun hh => c429 hh w0
    have w2 : p41 := Classical.byContradiction (fun hh => c125 w1 hh)
    exact c445 w2 h0
  have c447 : b109 → False := by
    intro h0
    have w0 : p19 := Classical.byContradiction (fun hh => c446 hh)
    have w1 : ¬b110 := fun hh => c412 hh
    exact c60 w1 w0 h0
  have c451 : ¬b107 → ¬p20 → False := by
    intro h0 h1
    have w0 : b95 := Classical.byContradiction (fun hh => c443 hh)
    have w1 : p24 := Classical.byContradiction (fun hh => c47 h0 hh)
    have w2 : p25 := Classical.byContradiction (fun hh => c48 h0 hh)
    have w3 : p13 := Classical.byContradiction (fun hh => c407 w1 h1 hh)
    have w4 : ¬p2 := fun hh => c400 w1 hh h1
    have w5 : p4 := Classical.byContradiction (fun hh => c375 w1 hh h1)
    have w6 : p5 := Classical.byContradiction (fun hh => c405 w3 h1 w2 hh)
    have w7 : b94 := Classical.byContradiction (fun hh => c7 w4 hh w0)
    exact c3 w7 w5 w6
  have c452 : p23 → p2 → ¬p20 → False := by
    intro h0 h1 h2
    have w0 : b95 := Classical.byContradiction (fun hh => c443 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c401 h1 h2 h0 hh)
    exact c5 h1 w1 w0
  have c453 : ¬p20 → False := by
    intro h0
    have w0 : ¬b109 := fun hh => c447 hh
    have w1 : ¬b108 := fun hh => c56 h0 hh w0
    have w2 : b107 := Classical.byContradiction (fun hh => c451 hh h0)
    have w3 : p22 := Classical.byContradiction (fun hh => c52 hh w2 w1)
    have w4 : p91 := Classical.byContradiction (fun hh => c374 h0 hh w3)
    have w5 : p23 := Classical.byContradiction (fun hh => c50 w3 hh w1)
    have w6 : p2 := Classical.byContradiction (fun hh => c372 w4 hh)
    exact c452 w5 w6 h0
  have c454 : False := by
    have w0 : p20 := Classical.byContradiction (fun hh => c453 hh)
    have w1 : ¬b109 := fun hh => c447 hh
    exact c435 w0 w1
  exact c454

private theorem ar2_6_2180 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r1) + r2 + (-1 * r0) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2182 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 2) → False := by omega
private theorem ar2_6_2187 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r2 ≤ 0) → False := by omega
private theorem ar2_6_2188 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar2_6_2189 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2192 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_6_2193 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r2)) ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2198 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2205 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4) → False := by omega
private theorem ar2_6_2206 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2207 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2208 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2)) ≤ -1) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2210 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2)) ≤ -1) → ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2211 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r3)) ≤ 1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2212 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2213 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 1) → ¬(r0 ≤ 0) → ¬(((r1 + r2 + k + r3) % 2) = 0) → False := by omega
private theorem ar2_6_2214 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 1) → ¬(r0 ≤ 0) → ¬(((r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar2_6_2215 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2217 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((r0 + (3 * r2)) ≤ 5) → False := by omega
private theorem ar2_6_2218 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r1)) ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2219 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2222 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r2)) ≤ -1) → ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 5) → False := by omega
private theorem ar2_6_2223 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2224 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2225 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → ((r0 + (3 * r2)) ≤ 5) → False := by omega
private theorem ar2_6_2226 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r1) + (-1 * r0)) ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2228 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2229 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + r3 + (-1 * k)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2230 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_6_2231 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 5) → ¬(((r0 + r1 + r3 + k) % 2) = 0) → False := by omega
private theorem ar2_6_2232 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2233 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r0) + (-1 * r1)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ((r1 + (-1 * r0)) ≤ 0) → False := by omega
private theorem ar2_6_2234 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ 0) → ¬(r0 ≤ 0) → (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) → False := by omega
private theorem ar2_6_2235 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar2_6_2237 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ¬(r0 ≤ 0) → (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) → False := by omega
private theorem ar2_6_2239 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2240 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 5) → False := by omega
private theorem ar2_6_2241 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r0) + (-1 * r1)) ≤ 0) → (r1 ≤ 1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2242 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4) → False := by omega
private theorem ar2_6_2248 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2251 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r0) + (-1 * r2)) ≤ 4) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_6_2252 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2253 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) → ((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar2_6_2254 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2255 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2256 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r0) + (-1 * r2)) ≤ 4) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2258 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_6_2260 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2261 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + r2) ≤ -1) → False := by omega
private theorem ar2_6_2264 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2265 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2266 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 1) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2267 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r0)) ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2268 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬(r0 ≤ 0) → ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2269 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2273 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ((r0 + (-1 * r1)) ≤ -1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2274 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r3 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2275 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2276 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -2) → ((r0 + (-1 * r1)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2278 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r2 + (-1 * r3)) ≤ 1) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_6_2279 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 1) → ¬(r0 ≤ 0) → ¬(((r1 + k + r2 + r3) % 2) = 0) → False := by omega
private theorem ar2_6_2282 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2283 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 1) → ((r3 + (-1 * k)) ≤ -1) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2285 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2288 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ((r0 + (-1 * r2)) ≤ -1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar2_6_2289 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ¬(((r0 + r1 + r3 + k) % 2) = 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar2_6_2290 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r3) + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar2_6_2292 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r0)) ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2295 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2296 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2298 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar2_6_2300 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar2_6_2301 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2302 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → (r3 ≤ 1) → False := by omega
private theorem ar2_6_2303 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2)) ≤ 1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2304 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((r3 + (-1 * r0)) ≤ 1) → False := by omega
private theorem ar2_6_2305 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2306 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2309 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2) → ¬((r2 + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2310 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2311 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2314 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + r2 + r3 + k) % 2) = 0) → ¬(((r1 + k + r2 + r3) % 2) = 0) → False := by omega
private theorem ar2_6_2315 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_6_2316 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + k + r2 + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_6_2319 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r2)) ≤ 0) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar2_6_2321 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + r2 + k + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_6_2322 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2323 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_6_2325 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar2_6_2326 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar2_6_2327 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar2_6_2330 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ((k + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar2_6_2331 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + k + r2 + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar2_6_2333 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → (r0 ≤ 0) → ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar2_6_2334 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2336 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar2_6_2338 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar2_6_2339 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar2_6_2349 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar2_6_2351 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r3)) ≤ -1) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar2_6_2356 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar2_6_2357 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → (r0 ≤ 0) → False := by omega
private theorem ar2_6_2359 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → (r0 ≤ 0) → False := by omega
theorem u2_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((if (r0 ≤ 0) then (¬((((k + (-1 * r1)) ≤ 0) ∧ (if (((k + r1 + r2 + r3) % 2) = 0) then (((k + r1 + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r3)) ≤ 0))) else (if ((k + r1 + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((k + r1 + (-1 * r2)) ≤ -1) ∧ (¬(((3 * k) + (-1 * r3)) ≤ 0))) else ((¬(((3 * k) + (-1 * r3)) ≤ 0)) ∧ (if ((k + r1 + (-1 * r2)) ≤ 2) then (¬((k + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + (-1 * r2)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r1 + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬((r1 + r2) ≥ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -3) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 1) ∨ (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -1)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0))))))))) ∧ (if (r1 ≤ 0) then (¬((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then (((r0 + k + r2 + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + k + r2 + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + k + (-1 * r2)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r0 + (-1 * r2) + r3) ≤ 1)) else (¬((k + (-1 * r0)) ≤ 1))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -2)) ∧ (¬((r0 + r2) ≥ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r0 + r2) ≥ -3) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9) then (((2 * r1) + r3 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r2)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 0)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -4)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0) then (¬((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ 2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r3)) ≤ -2) then (¬(((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ -1)) else ((¬((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 2))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1))) else (if ((r1 + k + r2 + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if (((2 * k) + (-1 * r2)) ≤ 2) then (¬((r1 + (-1 * r2) + r3) ≤ 2)) else (¬((k + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 1))) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r0 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + k + r2 + r3) % 2) = 0)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1)))) else (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))))))) ∧ (if (r3 ≤ 0) then (¬(if (((r0 + r1 + r2 + k) % 2) = 0) then (((r0 + r1 + r2 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r1 + r2 + (-1 * k)) ≤ 0) then (((r0 + r1 + (-1 * r2)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r1 + (-1 * r2)) ≤ 2) then (¬((r0 + (-1 * r2) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) else ((if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∧ (¬((r0 + (-1 * r3)) ≥ -2)) ∧ (¬(r0 ≤ 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 0))) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (if (r2 ≤ 0) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r1 + r3 + k) % 2) = 0))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1) then (((3 * r0) + r2 + (-1 * r1)) ≤ -2) else (((r0 + (-1 * r2) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + (-1 * r3)) ≤ -1)) ∧ ((¬((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)) ∨ (¬((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)))))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r2)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0) then (¬(((2 * r3) + r1 + (-3 * r2)) ≤ -1)) else (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1))))))) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 ≤ 0) ∨ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r0 + (-1 * r3)) ≥ -1)))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9) then (((2 * r1) + r3 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r2)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∧ (¬((r1 + (-1 * r3)) ≥ -2)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))))) ∧ (if (r0 ≤ 0) then (¬((((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ -1)) ∧ (¬(r1 ≤ 0))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((k + r1 + r3 + r2) % 2) = 0) then (((k + r1 + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else (if ((k + r1 + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((k + r1 + (-1 * r3)) ≤ -1) ∧ (¬(((3 * k) + (-1 * r2)) ≤ 0))) else ((¬(((3 * k) + (-1 * r2)) ≤ 0)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((k + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 0))) else (if ((r1 + k + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) else ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((k + (2 * r3) + (-1 * r2)) ≤ 1)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) then (((2 * r0) + r2 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -3) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0))))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + r3 + k + r2) % 2) = 0) then (((r1 + r3 + k + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 0))) else (if ((r1 + r3 + k + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + r3 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 0)) ∧ (if (r3 ≤ 2) then (¬((r1 + (-1 * k) + r2) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r3 + r2 + k) % 2) = 0))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 2)) else ((¬((r0 + (-1 * r1)) ≤ 0)) ∨ (¬((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r2)) ≤ -2) then (¬(((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -1)) else ((¬((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -5)))))))) ∧ (if (r1 ≤ 0) then (¬((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r3 + r2) % 2) = 0) then (((r0 + k + r3 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2)) ≤ 0))) else (if ((r0 + k + r3 + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r0 + k + (-1 * r3)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r2)) ≤ 0)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + r2) ≤ 1)) else (¬((k + (-1 * r0)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + (-1 * r2)) ≥ -1)) ∧ (¬(r0 ≤ 0))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 0) then (¬((r1 + (-1 * r0) + (2 * r3) + (-2 * r2)) ≤ 2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r2)) ≤ -2) then (¬(((3 * r1) + (-2 * r3) + (-1 * r2)) ≤ -1)) else ((¬((k + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r3) + (-1 * r2)) ≤ -5)))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ -2) then (¬((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ -2)) else ((¬((r1 + (-1 * r0)) ≤ 0)) ∨ (¬((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)))) else (if ((k + (-1 * r1) + (-1 * r3)) ≤ -3) then (¬(((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 0)) else ((¬((r0 + (-1 * r1)) ≤ -2)) ∨ (¬((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)))) else (if ((k + (-1 * r0) + (-1 * r2)) ≤ -1) then (¬(((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -4)) else ((¬((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -6)))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r2)) ≤ 3) then (((2 * r1) + (-1 * k) + r3) ≤ 2) else ((¬((k + (-1 * r2)) ≤ 1)) ∨ (¬((r1 + k + (-1 * r3)) ≤ -1)) ∨ (¬(((2 * k) + (-1 * r3) + (-1 * r2)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 2)) ∧ (if ((r1 + k + r3 + (-1 * r2)) ≤ 0) then (¬((k + (-1 * r2)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ 0)) ∧ (¬(r1 ≤ 1))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9) then (((2 * r1) + r2 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))) ∨ (if (r1 ≤ 1) then ((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r3 + r2 + k) % 2) = 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + r3 + k + r2) % 2) = 0) then (((r0 + r3 + k + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2)) ≤ 0))) else (if ((r0 + r3 + k + (-1 * r2)) ≤ 0) then (((k + (-1 * r2)) ≤ 1) ∧ ((r0 + r3 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r2)) ≤ 0)) ∧ (if (r3 ≤ 2) then (¬((r0 + (-1 * k) + r2) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)))) else ((((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) then (((3 * r0) + r1 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r1) + r2) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((k + (-1 * r1) + r3 + (-1 * r0) + (-1 * r2)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 2))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((r0 + k + r2 + r3) % 2) = 0) then ((((2 * k) + (-1 * r2)) ≤ 1) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 0))) else ((¬((r0 + k + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 1) ∧ (¬(r2 ≤ 0))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + k + r2 + r3) % 2) = 0)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(((2 * k) + (-1 * r2)) ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1)))) else (if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -4)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -3)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)))))) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r3 + r2) % 2) = 0) then (((r1 + k + r3 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2)) ≤ 1))) else (if ((r1 + k + r3 + (-1 * r2)) ≤ 1) then (((k + (-1 * r2)) ≤ 1) ∧ ((r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r2)) ≤ 2)) ∧ (if (((2 * k) + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + r2) ≤ 2)) else (¬((k + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 1))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ 0)) ∧ (¬(r1 ≤ 1)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((k + (2 * r3) + (-1 * r2)) ≤ 1))))) ∧ (if (r2 ≤ 0) then (¬(if (((r0 + r1 + r3 + k) % 2) = 0) then (((r0 + r1 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r1 + r3 + (-1 * k)) ≤ 0) then (((r0 + r1 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r3)) ≤ 0) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)) ∨ ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∨ (r1 ≤ 0) ∨ (¬((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1)) ∨ ((r1 + (-1 * r2)) ≥ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9) then (((2 * r0) + r2 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r1 ≤ 0) ∧ ((((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -2) ∧ (¬(((1 + r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + (-1 * r2)) ≥ -2)) ∧ (¬(r0 ≤ 0))))) ∨ (((r0 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1) then (((3 * r0) + r2 + (-1 * r1)) ≤ -2) else (((r0 + (-1 * r2) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)))) ∨ (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + (-1 * r3)) ≤ -1)) ∧ ((¬((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)) ∨ (¬((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ ((r0 ≤ 0) ∨ (¬(((1 + r0 + r2 + k + r3) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1)) ∨ ((r0 + (-1 * r2)) ≥ -1))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r3)) ≤ 0) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)) ∨ ((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4))) ∨ (((r2 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9) then (((2 * r1) + r2 + (-1 * r0)) ≤ 3) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r0)) ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -2) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + (-1 * r2)) ≥ -2)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r2 ≤ 1) then (if (((r0 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r2 + (-1 * r0)) ≤ 1) ∧ (if ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0) then (¬(((2 * r2) + r1 + (-3 * r3)) ≤ -1)) else (((r2 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + r0 + r1 + (-1 * r3)) ≤ -1)))))))))) ∨ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)))))) := by
  classical
  let p1 : Prop := (r0 ≤ 0)
  let p2 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p3 : Prop := (((k + r1 + r2 + r3) % 2) = 0)
  let p4 : Prop := ((k + r1 + r2 + (-1 * r3)) ≤ -2)
  let p5 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p6 : Prop := (((2 * k) + (-1 * r3)) ≤ 0)
  let p7 : Prop := ((k + r1 + r2 + (-1 * r3)) ≤ 0)
  let p8 : Prop := ((k + r1 + (-1 * r2)) ≤ -1)
  let p9 : Prop := (((3 * k) + (-1 * r3)) ≤ 0)
  let p10 : Prop := ((k + r1 + (-1 * r2)) ≤ 2)
  let p11 : Prop := ((k + (-1 * r2) + r3) ≤ 1)
  let p12 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p13 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p14 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p15 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p16 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p17 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p19 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p20 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p21 : Prop := (((2 * k) + (-1 * r2)) ≤ 2)
  let p22 : Prop := ((r1 + (-1 * r2) + r3) ≤ 1)
  let p23 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p24 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p25 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p26 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p27 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p28 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p29 : Prop := ((r1 + r2) ≥ -1)
  let p30 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p31 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p32 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p33 : Prop := ((r1 + r2) ≥ -3)
  let p34 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p35 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p36 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p37 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p38 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p39 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p40 : Prop := (r1 ≤ 0)
  let p41 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p42 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p43 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p44 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p45 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p46 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p47 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p48 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p49 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p50 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p51 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p52 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p53 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p54 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p55 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p56 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p57 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p58 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p59 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p60 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p61 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 2)
  let p62 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p63 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p64 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p65 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -1)
  let p66 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p67 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p68 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p69 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p70 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p71 : Prop := (r0 ≤ 1)
  let p72 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p73 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p74 : Prop := (r2 ≤ 2)
  let p75 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p76 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p77 : Prop := (((2 * k) + (-1 * r2)) ≤ 1)
  let p78 : Prop := (((2 * k) + (-1 * r2)) ≤ 0)
  let p79 : Prop := (r2 ≤ 1)
  let p80 : Prop := (r2 ≤ 0)
  let p81 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p82 : Prop := ((k + r2 + (-1 * r3)) ≤ 0)
  let p83 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p84 : Prop := (((r0 + k + r2 + r3) % 2) = 0)
  let p85 : Prop := ((r0 + k + r2 + (-1 * r3)) ≤ -2)
  let p86 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p87 : Prop := ((r0 + k + r2 + (-1 * r3)) ≤ 0)
  let p88 : Prop := ((r0 + k + (-1 * r2)) ≤ -1)
  let p89 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p90 : Prop := ((r0 + (-1 * r2) + r3) ≤ 1)
  let p91 : Prop := ((k + (-1 * r0)) ≤ 1)
  let p92 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p93 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p94 : Prop := ((r0 + r2 + (-1 * k)) ≤ -2)
  let p95 : Prop := ((r0 + r2) ≥ -1)
  let p96 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 0)
  let p97 : Prop := ((r0 + r2) ≥ -3)
  let p98 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p99 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p100 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p101 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p102 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p103 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p104 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p105 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p106 : Prop := ((r0 + (-1 * r3)) ≤ -1)
  let p107 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p108 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let p109 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p110 : Prop := ((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)
  let p111 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r2)) ≤ 9)
  let p112 : Prop := (((2 * r1) + r3 + (-1 * r0)) ≤ 3)
  let p113 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 4)
  let p114 : Prop := (((2 * r1) + (-1 * r0)) ≤ 0)
  let p115 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p116 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 0)
  let p117 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p118 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -4)
  let p119 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p120 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -6)
  let p121 : Prop := ((r0 + (-1 * r2)) ≤ -1)
  let p122 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p123 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)
  let p124 : Prop := ((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ 2)
  let p125 : Prop := ((k + r1 + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p126 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p127 : Prop := (((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ -1)
  let p128 : Prop := ((k + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p129 : Prop := ((k + (-1 * r1) + (-2 * r0) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p130 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p131 : Prop := ((k + (-1 * r1) + r2 + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p132 : Prop := ((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 2)
  let p133 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p134 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p135 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p136 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 1)
  let p137 : Prop := ((r1 + k + (-1 * r2)) ≤ 0)
  let p138 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p139 : Prop := ((r1 + (-1 * r2) + r3) ≤ 2)
  let p140 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p141 : Prop := ((r1 + r2) ≥ 0)
  let p142 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 2)
  let p143 : Prop := ((r1 + r2) ≥ -2)
  let p144 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p145 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p146 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p147 : Prop := (r1 ≤ 1)
  let p148 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p149 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p150 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p151 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p152 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p153 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p154 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p155 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p156 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p157 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p158 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p159 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p160 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p161 : Prop := (r3 ≤ 0)
  let p162 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p163 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p164 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ 0)
  let p165 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -1)
  let p166 : Prop := ((r0 + (-1 * r2) + k) ≤ 1)
  let p167 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p168 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p169 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p170 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p171 : Prop := (((1 + r0 + r3 + k + r2) % 2) = 0)
  let p172 : Prop := ((r0 + (-1 * r3)) ≥ -2)
  let p173 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p174 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p175 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 0)
  let p176 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p177 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p178 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p179 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p180 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p181 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p182 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p183 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -2)
  let p184 : Prop := (((1 + r0 + r1 + r3 + k) % 2) = 0)
  let p185 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p186 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p187 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -5)
  let p188 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p189 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 0)
  let p190 : Prop := ((k + (2 * r0) + (-1 * r2) + r3 + (-1 * r1)) ≤ 1)
  let p191 : Prop := (((3 * r0) + r2 + (-1 * r1)) ≤ -2)
  let p192 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r1)) ≤ -2)
  let p193 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3) + r1) ≤ 2)
  let p194 : Prop := ((k + (-2 * r3) + r0 + (-1 * r1)) ≤ 0)
  let p195 : Prop := ((r2 + (-1 * r3) + r0 + (-1 * r1)) ≤ -1)
  let p196 : Prop := (r3 ≤ 1)
  let p197 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p198 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ -1)
  let p199 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p200 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p201 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0)
  let p202 : Prop := (((2 * r2) + (-1 * k)) ≤ 1)
  let p203 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -2)
  let p204 : Prop := (((2 * r1) + r2) ≤ 1)
  let p205 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p206 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p207 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p208 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p209 : Prop := (((2 * r3) + r1 + (-3 * r2)) ≤ -1)
  let p210 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let p211 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p212 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p213 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p214 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p215 : Prop := ((r0 + (-1 * r3)) ≥ -1)
  let p216 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p217 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p218 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p219 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p220 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p221 : Prop := ((r1 + (-1 * r2)) ≥ -1)
  let p222 : Prop := (((k + r1 + r3 + r2) % 2) = 0)
  let p223 : Prop := ((k + r1 + r3 + (-1 * r2)) ≤ -2)
  let p224 : Prop := ((k + (-1 * r2)) ≤ 1)
  let p225 : Prop := ((k + r1 + r3 + (-1 * r2)) ≤ 0)
  let p226 : Prop := ((k + r1 + (-1 * r3)) ≤ -1)
  let p227 : Prop := (((3 * k) + (-1 * r2)) ≤ 0)
  let p228 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p229 : Prop := ((k + (-1 * r3) + r2) ≤ 1)
  let p230 : Prop := (((r1 + r3 + r2 + k) % 2) = 0)
  let p231 : Prop := (((r1 + k + r3 + r2) % 2) = 0)
  let p232 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ -2)
  let p233 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p234 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ 0)
  let p235 : Prop := ((r1 + k + (-1 * r3)) ≤ -1)
  let p236 : Prop := (((2 * k) + (-1 * r3)) ≤ 2)
  let p237 : Prop := ((r1 + (-1 * r3) + r2) ≤ 1)
  let p238 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 1)
  let p239 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p240 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 9)
  let p241 : Prop := (((2 * r0) + r2 + (-1 * r1)) ≤ 3)
  let p242 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p243 : Prop := (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 4)
  let p244 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p245 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -3)
  let p246 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ 0)
  let p247 : Prop := ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p248 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 2)
  let p249 : Prop := (((r1 + r3 + k + r2) % 2) = 0)
  let p250 : Prop := ((r1 + r3 + k + (-1 * r2)) ≤ -2)
  let p251 : Prop := ((r1 + r3 + k + (-1 * r2)) ≤ 0)
  let p252 : Prop := ((r1 + r3 + (-1 * k)) ≤ -1)
  let p253 : Prop := (r3 ≤ 2)
  let p254 : Prop := ((r1 + (-1 * k) + r2) ≤ 1)
  let p255 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1)
  let p256 : Prop := ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p257 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -4)
  let p258 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 0)
  let p259 : Prop := ((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 2)
  let p260 : Prop := ((k + r0 + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p261 : Prop := ((k + (-1 * r0) + (-1 * r2)) ≤ -2)
  let p262 : Prop := (((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -1)
  let p263 : Prop := ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p264 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -5)
  let p265 : Prop := (((r0 + r3 + r2 + k) % 2) = 0)
  let p266 : Prop := (((r0 + k + r3 + r2) % 2) = 0)
  let p267 : Prop := ((r0 + k + r3 + (-1 * r2)) ≤ -2)
  let p268 : Prop := ((k + r0 + (-1 * r2)) ≤ 0)
  let p269 : Prop := ((r0 + k + r3 + (-1 * r2)) ≤ 0)
  let p270 : Prop := ((r0 + k + (-1 * r3)) ≤ -1)
  let p271 : Prop := ((r0 + (-1 * r3) + r2) ≤ 1)
  let p272 : Prop := ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -1)
  let p273 : Prop := ((r0 + (-1 * r2)) ≥ -1)
  let p274 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -4)
  let p275 : Prop := ((k + (-1 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 0)
  let p276 : Prop := ((r1 + (-1 * r0) + (2 * r3) + (-2 * r2)) ≤ 2)
  let p277 : Prop := ((k + r1 + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p278 : Prop := ((k + (-1 * r1) + (-1 * r2)) ≤ -2)
  let p279 : Prop := (((3 * r1) + (-2 * r3) + (-1 * r2)) ≤ -1)
  let p280 : Prop := ((k + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p281 : Prop := ((k + (-1 * r1) + (-2 * r0) + (-1 * r3) + (-1 * r2)) ≤ -5)
  let p282 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ -2)
  let p283 : Prop := ((r1 + (-1 * r0) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p284 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -3)
  let p285 : Prop := (((3 * r1) + (-2 * r2) + (-1 * r3)) ≤ 0)
  let p286 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p287 : Prop := ((r0 + (-1 * r1) + (2 * r3) + (-2 * r2)) ≤ 0)
  let p288 : Prop := ((k + (-1 * r0) + (-1 * r2)) ≤ -1)
  let p289 : Prop := (((3 * r0) + (-2 * r3) + (-1 * r2)) ≤ -4)
  let p290 : Prop := ((k + r1 + (-1 * r3) + (-1 * r2)) ≤ -1)
  let p291 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r3) + (-1 * r2)) ≤ -6)
  let p292 : Prop := (((1 + r1 + k + r3 + r2) % 2) = 0)
  let p293 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ -1)
  let p294 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 3)
  let p295 : Prop := (((2 * r1) + (-1 * k) + r3) ≤ 2)
  let p296 : Prop := (((2 * k) + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p297 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 2)
  let p298 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ 0)
  let p299 : Prop := ((k + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p300 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ 0)
  let p301 : Prop := ((r1 + (-1 * r2)) ≥ 0)
  let p302 : Prop := (((2 * k) + r0 + r2 + (-2 * r3)) ≤ 4)
  let p303 : Prop := ((k + (-1 * r1) + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)
  let p304 : Prop := (((2 * k) + (2 * r1) + (-1 * r0) + (-1 * r3)) ≤ 9)
  let p305 : Prop := (((2 * r1) + r2 + (-1 * r0)) ≤ 3)
  let p306 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 4)
  let p307 : Prop := (((r0 + r3 + k + r2) % 2) = 0)
  let p308 : Prop := ((r0 + r3 + k + (-1 * r2)) ≤ -2)
  let p309 : Prop := ((r0 + r3 + k + (-1 * r2)) ≤ 0)
  let p310 : Prop := ((r0 + r3 + (-1 * k)) ≤ -1)
  let p311 : Prop := ((r0 + (-1 * k) + r2) ≤ 1)
  let p312 : Prop := (((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1)
  let p313 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p314 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p315 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -1)
  let p316 : Prop := ((r0 + (-1 * r1) + r2) ≤ -1)
  let p317 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -1)
  let p318 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p319 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p320 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let p321 : Prop := ((k + (-1 * r1) + r3 + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p322 : Prop := ((k + (-1 * r1) + (-1 * r3) + r0 + (-1 * r2)) ≤ 2)
  let p323 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -4)
  let p324 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -3)
  let p325 : Prop := ((r1 + k + r3 + (-1 * r2)) ≤ 1)
  let p326 : Prop := ((r1 + k + (-1 * r3)) ≤ 0)
  let p327 : Prop := ((r1 + (-1 * r3) + r2) ≤ 2)
  let p328 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p329 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p330 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ 0)
  let p331 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -1)
  let p332 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p333 : Prop := ((r0 + (-1 * r2) + (-1 * k) + r3) ≤ -2)
  let p334 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p335 : Prop := ((r0 + (-1 * r2)) ≥ -2)
  let p336 : Prop := ((r1 + (-1 * r2) + (-1 * k) + r3) ≤ -2)
  let p337 : Prop := ((r1 + (-1 * r2)) ≥ -2)
  let p338 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p339 : Prop := (((2 * r0) + r1 + (-1 * r3)) ≤ -1)
  let p340 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p341 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -2)
  let p342 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p343 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p344 : Prop := ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p345 : Prop := (((2 * r2) + r1 + (-3 * r3)) ≤ -1)
  let p346 : Prop := ((r2 + r0 + r1 + (-1 * r3)) ≤ -1)
  let p347 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -2)
  let p348 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -3)
  let b349 : Prop := ((p5) ∧ (¬p6))
  let b350 : Prop := ((p4) ∧ (b349))
  let b351 : Prop := ((p8) ∧ (¬p9))
  let b352 : Prop := ((p5) ∧ (b351))
  let b353 : Prop := ((p10) ∧ (¬p11) ∨ ¬(p10) ∧ (¬p12))
  let b354 : Prop := ((¬p9) ∧ (b353))
  let b355 : Prop := ((p7) ∧ (b352) ∨ ¬(p7) ∧ (b354))
  let b356 : Prop := ((p3) ∧ (b350) ∨ ¬(p3) ∧ (b355))
  let b357 : Prop := ((p2) ∧ (b356))
  let b358 : Prop := ((p5) ∧ (¬p17))
  let b359 : Prop := ((p16) ∧ (b358))
  let b360 : Prop := ((p19) ∧ (¬p20))
  let b361 : Prop := ((p5) ∧ (b360))
  let b362 : Prop := ((p21) ∧ (¬p22) ∨ ¬(p21) ∧ (¬p12))
  let b363 : Prop := ((¬p20) ∧ (b362))
  let b364 : Prop := ((p18) ∧ (b361) ∨ ¬(p18) ∧ (b363))
  let b365 : Prop := ((p15) ∧ (b359) ∨ ¬(p15) ∧ (b364))
  let b366 : Prop := ((p14) ∧ (b365))
  let b367 : Prop := ((p13) ∧ (b366))
  let b368 : Prop := ((¬p28) ∧ (¬p29))
  let b369 : Prop := ((p5) ∧ (b368))
  let b370 : Prop := ((p30) ∧ (¬p31))
  let b371 : Prop := ((p27) ∧ (b369) ∨ ¬(p27) ∧ (b370))
  let b372 : Prop := ((p34) ∧ (¬p35))
  let b373 : Prop := ((p33) ∧ (b372))
  let b374 : Prop := ((p32) ∧ (b373))
  let b375 : Prop := ((p26) ∧ (b371) ∨ ¬(p26) ∧ (b374))
  let b376 : Prop := ((¬p36) ∧ (¬p20))
  let b377 : Prop := ((p25) ∧ (b375) ∨ ¬(p25) ∧ (b376))
  let b378 : Prop := ((p24) ∧ (b377))
  let b379 : Prop := ((p23) ∧ (b378))
  let b380 : Prop := ((¬p39) ∧ (¬p40))
  let b381 : Prop := ((p38) ∧ (b380))
  let b382 : Prop := ((p37) ∧ (b381))
  let b383 : Prop := ((b379) ∨ (b382))
  let b384 : Prop := ((b367) ∨ (b383))
  let b385 : Prop := ((b357) ∨ (b384))
  let b386 : Prop := ((¬p44) ∨ (¬p45))
  let b387 : Prop := ((p42) ∧ (¬p43) ∨ ¬(p42) ∧ (b386))
  let b388 : Prop := ((¬p47) ∨ (p48))
  let b389 : Prop := ((p46) ∧ (b388))
  let b390 : Prop := ((¬p51) ∨ (p52))
  let b391 : Prop := ((p50) ∧ (b390))
  let b392 : Prop := ((p49) ∧ (b391))
  let b393 : Prop := ((p57) ∧ (p58))
  let b394 : Prop := ((p55) ∧ (p56) ∨ ¬(p55) ∧ (b393))
  let b395 : Prop := ((¬p54) ∨ (b394))
  let b396 : Prop := ((p53) ∧ (b395))
  let b397 : Prop := ((¬p62) ∨ (¬p63))
  let b398 : Prop := ((p45) ∧ (¬p61) ∨ ¬(p45) ∧ (b397))
  let b399 : Prop := ((¬p66) ∨ (¬p67))
  let b400 : Prop := ((p64) ∧ (¬p65) ∨ ¬(p64) ∧ (b399))
  let b401 : Prop := ((p60) ∧ (b398) ∨ ¬(p60) ∧ (b400))
  let b402 : Prop := ((p59) ∧ (b401))
  let b403 : Prop := ((¬p69) ∧ (¬p70))
  let b404 : Prop := ((p68) ∧ (b403))
  let b405 : Prop := ((p72) ∧ (b358))
  let b406 : Prop := ((p73) ∧ (¬p20))
  let b407 : Prop := ((p5) ∧ (b406))
  let b408 : Prop := ((p74) ∧ (¬p75) ∨ ¬(p74) ∧ (¬p76))
  let b409 : Prop := ((¬p20) ∧ (b408))
  let b410 : Prop := ((p36) ∧ (b407) ∨ ¬(p36) ∧ (b409))
  let b411 : Prop := ((p25) ∧ (b405) ∨ ¬(p25) ∧ (b410))
  let b412 : Prop := ((p24) ∧ (b411))
  let b413 : Prop := ((p38) ∧ (¬p39))
  let b414 : Prop := ((p37) ∧ (b413))
  let b415 : Prop := ((b412) ∨ (b414))
  let b416 : Prop := ((p71) ∧ (b415))
  let b417 : Prop := ((p77) ∧ (¬p78))
  let b418 : Prop := ((¬p16) ∧ (¬p20))
  let b419 : Prop := ((p15) ∧ (b417) ∨ ¬(p15) ∧ (b418))
  let b420 : Prop := ((p14) ∧ (b419))
  let b421 : Prop := ((p79) ∧ (¬p80))
  let b422 : Prop := ((¬p72) ∧ (¬p20))
  let b423 : Prop := ((p25) ∧ (b421) ∨ ¬(p25) ∧ (b422))
  let b424 : Prop := ((p24) ∧ (b423))
  let b425 : Prop := ((p23) ∧ (b424))
  let b426 : Prop := ((p81) ∧ (¬p82))
  let b427 : Prop := ((¬p83) ∧ (¬p40))
  let b428 : Prop := ((p39) ∧ (b426) ∨ ¬(p39) ∧ (b427))
  let b429 : Prop := ((p37) ∧ (b428))
  let b430 : Prop := ((b425) ∨ (b429))
  let b431 : Prop := ((b420) ∨ (b430))
  let b432 : Prop := ((p71) ∧ (b431))
  let b433 : Prop := ((b416) ∨ (b432))
  let b434 : Prop := ((b404) ∨ (b433))
  let b435 : Prop := ((b402) ∨ (b434))
  let b436 : Prop := ((b396) ∨ (b435))
  let b437 : Prop := ((b392) ∨ (b436))
  let b438 : Prop := ((b389) ∨ (b437))
  let b439 : Prop := ((b387) ∨ (b438))
  let b440 : Prop := ((p41) ∨ (b439))
  let b441 : Prop := ((p1) ∧ (¬b385) ∨ ¬(p1) ∧ (b440))
  let b442 : Prop := ((p5) ∧ (¬p86))
  let b443 : Prop := ((p85) ∧ (b442))
  let b444 : Prop := ((p88) ∧ (¬p89))
  let b445 : Prop := ((p5) ∧ (b444))
  let b446 : Prop := ((p21) ∧ (¬p90) ∨ ¬(p21) ∧ (¬p91))
  let b447 : Prop := ((¬p89) ∧ (b446))
  let b448 : Prop := ((p87) ∧ (b445) ∨ ¬(p87) ∧ (b447))
  let b449 : Prop := ((p84) ∧ (b443) ∨ ¬(p84) ∧ (b448))
  let b450 : Prop := ((p14) ∧ (b449))
  let b451 : Prop := ((¬p94) ∧ (¬p95))
  let b452 : Prop := ((p5) ∧ (b451))
  let b453 : Prop := ((p30) ∧ (¬p96))
  let b454 : Prop := ((p93) ∧ (b452) ∨ ¬(p93) ∧ (b453))
  let b455 : Prop := ((p98) ∧ (¬p35))
  let b456 : Prop := ((p97) ∧ (b455))
  let b457 : Prop := ((p32) ∧ (b456))
  let b458 : Prop := ((p26) ∧ (b454) ∨ ¬(p26) ∧ (b457))
  let b459 : Prop := ((¬p99) ∧ (¬p89))
  let b460 : Prop := ((p92) ∧ (b458) ∨ ¬(p92) ∧ (b459))
  let b461 : Prop := ((p24) ∧ (b460))
  let b462 : Prop := ((p23) ∧ (b461))
  let b463 : Prop := ((¬p101) ∧ (¬p1))
  let b464 : Prop := ((p100) ∧ (b463))
  let b465 : Prop := ((p37) ∧ (b464))
  let b466 : Prop := ((b462) ∨ (b465))
  let b467 : Prop := ((b450) ∨ (b466))
  let b468 : Prop := ((p46) ∧ (p102))
  let b469 : Prop := ((p42) ∧ (b468))
  let b470 : Prop := ((¬p104) ∨ (p105))
  let b471 : Prop := ((p46) ∧ (b470))
  let b472 : Prop := ((p103) ∧ (b471))
  let b473 : Prop := ((¬p107) ∨ (p108))
  let b474 : Prop := ((p50) ∧ (b473))
  let b475 : Prop := ((p106) ∧ (b474))
  let b476 : Prop := ((p103) ∧ (b475))
  let b477 : Prop := ((p113) ∧ (p114))
  let b478 : Prop := ((p111) ∧ (p112) ∨ ¬(p111) ∧ (b477))
  let b479 : Prop := ((¬p110) ∨ (b478))
  let b480 : Prop := ((p109) ∧ (b479))
  let b481 : Prop := ((¬p63) ∨ (¬p117))
  let b482 : Prop := ((p45) ∧ (¬p116) ∨ ¬(p45) ∧ (b481))
  let b483 : Prop := ((¬p119) ∨ (¬p120))
  let b484 : Prop := ((p93) ∧ (¬p118) ∨ ¬(p93) ∧ (b483))
  let b485 : Prop := ((p115) ∧ (b482) ∨ ¬(p115) ∧ (b484))
  let b486 : Prop := ((p42) ∧ (b485))
  let b487 : Prop := ((¬p103) ∨ (¬p125))
  let b488 : Prop := ((p123) ∧ (¬p124) ∨ ¬(p123) ∧ (b487))
  let b489 : Prop := ((¬p128) ∨ (¬p129))
  let b490 : Prop := ((p126) ∧ (¬p127) ∨ ¬(p126) ∧ (b489))
  let b491 : Prop := ((p122) ∧ (b488) ∨ ¬(p122) ∧ (b490))
  let b492 : Prop := ((p121) ∧ (b491))
  let b493 : Prop := ((p103) ∧ (b492))
  let b494 : Prop := ((¬p131) ∧ (¬p132))
  let b495 : Prop := ((p130) ∧ (b494))
  let b496 : Prop := ((p5) ∧ (¬p135))
  let b497 : Prop := ((p134) ∧ (b496))
  let b498 : Prop := ((p137) ∧ (¬p138))
  let b499 : Prop := ((p5) ∧ (b498))
  let b500 : Prop := ((p21) ∧ (¬p139) ∨ ¬(p21) ∧ (¬p2))
  let b501 : Prop := ((¬p138) ∧ (b500))
  let b502 : Prop := ((p136) ∧ (b499) ∨ ¬(p136) ∧ (b501))
  let b503 : Prop := ((p133) ∧ (b497) ∨ ¬(p133) ∧ (b502))
  let b504 : Prop := ((p14) ∧ (b503))
  let b505 : Prop := ((¬p73) ∧ (¬p141))
  let b506 : Prop := ((p5) ∧ (b505))
  let b507 : Prop := ((p30) ∧ (¬p142))
  let b508 : Prop := ((p126) ∧ (b506) ∨ ¬(p126) ∧ (b507))
  let b509 : Prop := ((p36) ∧ (¬p35))
  let b510 : Prop := ((p143) ∧ (b509))
  let b511 : Prop := ((p32) ∧ (b510))
  let b512 : Prop := ((p26) ∧ (b508) ∨ ¬(p26) ∧ (b511))
  let b513 : Prop := ((¬p144) ∧ (¬p138))
  let b514 : Prop := ((p140) ∧ (b512) ∨ ¬(p140) ∧ (b513))
  let b515 : Prop := ((p24) ∧ (b514))
  let b516 : Prop := ((p23) ∧ (b515))
  let b517 : Prop := ((¬p146) ∧ (¬p147))
  let b518 : Prop := ((p145) ∧ (b517))
  let b519 : Prop := ((p37) ∧ (b518))
  let b520 : Prop := ((b516) ∨ (b519))
  let b521 : Prop := ((b504) ∨ (b520))
  let b522 : Prop := ((p103) ∧ (p41))
  let b523 : Prop := ((p1) ∧ (b521) ∨ ¬(p1) ∧ (b522))
  let b524 : Prop := ((¬p85) ∧ (¬p89))
  let b525 : Prop := ((p84) ∧ (b417) ∨ ¬(p84) ∧ (b524))
  let b526 : Prop := ((p14) ∧ (b525))
  let b527 : Prop := ((¬p148) ∧ (¬p89))
  let b528 : Prop := ((p92) ∧ (b421) ∨ ¬(p92) ∧ (b527))
  let b529 : Prop := ((p24) ∧ (b528))
  let b530 : Prop := ((p23) ∧ (b529))
  let b531 : Prop := ((¬p149) ∧ (¬p1))
  let b532 : Prop := ((p101) ∧ (b426) ∨ ¬(p101) ∧ (b531))
  let b533 : Prop := ((p37) ∧ (b532))
  let b534 : Prop := ((b530) ∨ (b533))
  let b535 : Prop := ((b526) ∨ (b534))
  let b536 : Prop := ((p147) ∧ (b535))
  let b537 : Prop := ((p148) ∧ (b442))
  let b538 : Prop := ((p150) ∧ (¬p89))
  let b539 : Prop := ((p5) ∧ (b538))
  let b540 : Prop := ((p74) ∧ (¬p151) ∨ ¬(p74) ∧ (¬p152))
  let b541 : Prop := ((¬p89) ∧ (b540))
  let b542 : Prop := ((p99) ∧ (b539) ∨ ¬(p99) ∧ (b541))
  let b543 : Prop := ((p92) ∧ (b537) ∨ ¬(p92) ∧ (b542))
  let b544 : Prop := ((p24) ∧ (b543))
  let b545 : Prop := ((p100) ∧ (¬p101))
  let b546 : Prop := ((p37) ∧ (b545))
  let b547 : Prop := ((b544) ∨ (b546))
  let b548 : Prop := ((¬p153) ∧ (¬p154))
  let b549 : Prop := ((p117) ∧ (b548))
  let b550 : Prop := ((p147) ∧ (b547) ∨ ¬(p147) ∧ (b549))
  let b551 : Prop := ((¬p138) ∧ (¬p21))
  let b552 : Prop := ((¬p134) ∧ (b551))
  let b553 : Prop := ((¬p133) ∧ (b552))
  let b554 : Prop := ((p14) ∧ (b553))
  let b555 : Prop := ((p146) ∧ (p155) ∨ ¬(p146) ∧ (¬p41))
  let b556 : Prop := ((p37) ∧ (b555))
  let b557 : Prop := ((¬p34) ∧ (¬p135))
  let b558 : Prop := ((¬p140) ∧ (b557))
  let b559 : Prop := ((p24) ∧ (b558))
  let b560 : Prop := ((p23) ∧ (b559))
  let b561 : Prop := ((b556) ∨ (b560))
  let b562 : Prop := ((b554) ∨ (b561))
  let b563 : Prop := ((p1) ∧ (b562) ∨ ¬(p1) ∧ (b387))
  let b564 : Prop := ((¬p5) ∨ (¬p158))
  let b565 : Prop := ((¬p19) ∨ (b564))
  let b566 : Prop := ((p156) ∧ (p157) ∨ ¬(p156) ∧ (b565))
  let b567 : Prop := ((p134) ∧ (b566))
  let b568 : Prop := ((p18) ∧ (¬p5) ∨ ¬(p18) ∧ (¬p12))
  let b569 : Prop := ((¬p138) ∧ (b568))
  let b570 : Prop := ((p133) ∧ (b567) ∨ ¬(p133) ∧ (b569))
  let b571 : Prop := ((p14) ∧ (b570))
  let b572 : Prop := ((¬p5) ∨ (¬p160))
  let b573 : Prop := ((¬p73) ∨ (b572))
  let b574 : Prop := ((p156) ∧ (p159) ∨ ¬(p156) ∧ (b573))
  let b575 : Prop := ((p34) ∧ (b574))
  let b576 : Prop := ((p36) ∧ (¬p5) ∨ ¬(p36) ∧ (¬p76))
  let b577 : Prop := ((¬p138) ∧ (b576))
  let b578 : Prop := ((p140) ∧ (b575) ∨ ¬(p140) ∧ (b577))
  let b579 : Prop := ((p24) ∧ (b578))
  let b580 : Prop := ((p23) ∧ (b579))
  let b581 : Prop := ((p145) ∧ (¬p146))
  let b582 : Prop := ((p37) ∧ (b581))
  let b583 : Prop := ((b580) ∨ (b582))
  let b584 : Prop := ((b571) ∨ (b583))
  let b585 : Prop := ((p1) ∧ (b584))
  let b586 : Prop := ((b563) ∨ (b585))
  let b587 : Prop := ((b550) ∨ (b586))
  let b588 : Prop := ((b536) ∨ (b587))
  let b589 : Prop := ((b523) ∨ (b588))
  let b590 : Prop := ((b495) ∨ (b589))
  let b591 : Prop := ((b493) ∨ (b590))
  let b592 : Prop := ((b486) ∨ (b591))
  let b593 : Prop := ((b480) ∨ (b592))
  let b594 : Prop := ((b476) ∨ (b593))
  let b595 : Prop := ((b472) ∨ (b594))
  let b596 : Prop := ((b469) ∨ (b595))
  let b597 : Prop := ((p40) ∧ (¬b467) ∨ ¬(p40) ∧ (b596))
  let b598 : Prop := ((p163) ∧ (¬p1))
  let b599 : Prop := ((p165) ∧ (¬p1))
  let b600 : Prop := ((p10) ∧ (¬p166) ∨ ¬(p10) ∧ (¬p167))
  let b601 : Prop := ((¬p1) ∧ (b600))
  let b602 : Prop := ((p164) ∧ (b599) ∨ ¬(p164) ∧ (b601))
  let b603 : Prop := ((p162) ∧ (b598) ∨ ¬(p162) ∧ (b602))
  let b604 : Prop := ((¬p169) ∧ (¬p1))
  let b605 : Prop := ((p168) ∧ (b604))
  let b606 : Prop := ((p46) ∧ (b605))
  let b607 : Prop := ((¬p172) ∧ (¬p1))
  let b608 : Prop := ((¬p171) ∧ (b607))
  let b609 : Prop := ((p170) ∧ (b608))
  let b610 : Prop := ((p14) ∧ (b609))
  let b611 : Prop := ((¬p174) ∧ (¬p1))
  let b612 : Prop := ((p173) ∧ (b611))
  let b613 : Prop := ((p23) ∧ (b612))
  let b614 : Prop := ((p50) ∧ (b613))
  let b615 : Prop := ((b610) ∨ (b614))
  let b616 : Prop := ((b606) ∨ (b615))
  let b617 : Prop := ((p46) ∧ (p175))
  let b618 : Prop := ((p42) ∧ (b617))
  let b619 : Prop := ((p40) ∧ (b616) ∨ ¬(p40) ∧ (b618))
  let b620 : Prop := ((¬p146) ∨ (¬p38))
  let b621 : Prop := ((p79) ∨ (b620))
  let b622 : Prop := ((p46) ∧ (b621))
  let b623 : Prop := ((¬p178) ∨ (¬p179))
  let b624 : Prop := ((p177) ∨ (b623))
  let b625 : Prop := ((p176) ∨ (b624))
  let b626 : Prop := ((p23) ∧ (b625))
  let b627 : Prop := ((p50) ∧ (b626))
  let b628 : Prop := ((p49) ∧ (b627))
  let b629 : Prop := ((p53) ∧ (p23))
  let b630 : Prop := ((¬p181) ∨ (p182))
  let b631 : Prop := ((¬p180) ∨ (b630))
  let b632 : Prop := ((p40) ∨ (b631))
  let b633 : Prop := ((p14) ∧ (b632))
  let b634 : Prop := ((p49) ∧ (b633))
  let b635 : Prop := ((b629) ∨ (b634))
  let b636 : Prop := ((b628) ∨ (b635))
  let b637 : Prop := ((b622) ∨ (b636))
  let b638 : Prop := ((p2) ∨ (b637))
  let b639 : Prop := ((b392) ∨ (b396))
  let b640 : Prop := ((b389) ∨ (b639))
  let b641 : Prop := ((p1) ∧ (b638) ∨ ¬(p1) ∧ (b640))
  let b642 : Prop := ((p183) ∧ (¬p184))
  let b643 : Prop := ((¬p186) ∨ (¬p42))
  let b644 : Prop := ((p45) ∧ (¬p185) ∨ ¬(p45) ∧ (b643))
  let b645 : Prop := ((¬p188) ∨ (¬p67))
  let b646 : Prop := ((p64) ∧ (¬p187) ∨ ¬(p64) ∧ (b645))
  let b647 : Prop := ((p60) ∧ (b644) ∨ ¬(p60) ∧ (b646))
  let b648 : Prop := ((p59) ∧ (b647))
  let b649 : Prop := ((p49) ∧ (b403))
  let b650 : Prop := ((p68) ∧ (b649))
  let b651 : Prop := ((p121) ∧ (b650))
  let b652 : Prop := ((p90) ∧ (p192))
  let b653 : Prop := ((p190) ∧ (p191) ∨ ¬(p190) ∧ (b652))
  let b654 : Prop := ((p189) ∧ (b653) ∨ ¬(p189) ∧ (¬p193))
  let b655 : Prop := ((p53) ∧ (b654))
  let b656 : Prop := ((p121) ∧ (b655))
  let b657 : Prop := ((¬p194) ∨ (¬p195))
  let b658 : Prop := ((¬p46) ∧ (b657))
  let b659 : Prop := ((p109) ∧ (b658))
  let b660 : Prop := ((b656) ∨ (b659))
  let b661 : Prop := ((b651) ∨ (b660))
  let b662 : Prop := ((b648) ∨ (b661))
  let b663 : Prop := ((p80) ∧ (b642) ∨ ¬(p80) ∧ (b662))
  let b664 : Prop := ((¬p199) ∧ (¬p200))
  let b665 : Prop := ((¬p198) ∧ (b664))
  let b666 : Prop := ((¬p198) ∧ (¬p163))
  let b667 : Prop := ((p164) ∧ (b666))
  let b668 : Prop := ((p202) ∧ (b667))
  let b669 : Prop := ((p201) ∨ (b668))
  let b670 : Prop := ((p197) ∧ (b665) ∨ ¬(p197) ∧ (b669))
  let b671 : Prop := ((¬p164) ∧ (¬p1))
  let b672 : Prop := ((p162) ∧ (b670) ∨ ¬(p162) ∧ (b671))
  let b673 : Prop := ((p205) ∧ (¬p206))
  let b674 : Prop := ((p203) ∧ (¬p204) ∨ ¬(p203) ∧ (b673))
  let b675 : Prop := ((p160) ∧ (b674))
  let b676 : Prop := ((p109) ∧ (¬p210))
  let b677 : Prop := ((p208) ∧ (¬p209) ∨ ¬(p208) ∧ (b676))
  let b678 : Prop := ((p207) ∧ (b677))
  let b679 : Prop := ((b675) ∨ (b678))
  let b680 : Prop := ((p196) ∧ (b672) ∨ ¬(p196) ∧ (b679))
  let b681 : Prop := ((¬p169) ∨ (¬p100))
  let b682 : Prop := ((p79) ∨ (b681))
  let b683 : Prop := ((p46) ∧ (b682))
  let b684 : Prop := ((¬p174) ∨ (¬p213))
  let b685 : Prop := ((p212) ∨ (b684))
  let b686 : Prop := ((p211) ∨ (b685))
  let b687 : Prop := ((p23) ∧ (b686))
  let b688 : Prop := ((p50) ∧ (b687))
  let b689 : Prop := ((¬p214) ∨ (p215))
  let b690 : Prop := ((¬p171) ∨ (b689))
  let b691 : Prop := ((p1) ∨ (b690))
  let b692 : Prop := ((p14) ∧ (b691))
  let b693 : Prop := ((b688) ∨ (b692))
  let b694 : Prop := ((b683) ∨ (b693))
  let b695 : Prop := ((b476) ∨ (b480))
  let b696 : Prop := ((b472) ∨ (b695))
  let b697 : Prop := ((b469) ∨ (b696))
  let b698 : Prop := ((p40) ∧ (b694) ∨ ¬(p40) ∧ (b697))
  let b699 : Prop := ((¬p146) ∧ (¬p40))
  let b700 : Prop := ((p216) ∧ (b699))
  let b701 : Prop := ((p46) ∧ (b700))
  let b702 : Prop := ((¬p218) ∧ (¬p40))
  let b703 : Prop := ((¬p180) ∧ (b702))
  let b704 : Prop := ((p217) ∧ (b703))
  let b705 : Prop := ((p14) ∧ (b704))
  let b706 : Prop := ((p49) ∧ (b705))
  let b707 : Prop := ((¬p178) ∧ (¬p40))
  let b708 : Prop := ((p219) ∧ (b707))
  let b709 : Prop := ((p23) ∧ (b708))
  let b710 : Prop := ((p50) ∧ (b709))
  let b711 : Prop := ((p49) ∧ (b710))
  let b712 : Prop := ((b706) ∨ (b711))
  let b713 : Prop := ((b701) ∨ (b712))
  let b714 : Prop := ((p1) ∧ (b713))
  let b715 : Prop := ((b698) ∨ (b714))
  let b716 : Prop := ((b680) ∨ (b715))
  let b717 : Prop := ((b663) ∨ (b716))
  let b718 : Prop := ((b641) ∨ (b717))
  let b719 : Prop := ((b619) ∨ (b718))
  let b720 : Prop := ((p161) ∧ (¬b603) ∨ ¬(p161) ∧ (b719))
  let b721 : Prop := ((¬p221) ∧ (¬p40))
  let b722 : Prop := ((¬p25) ∧ (b721))
  let b723 : Prop := ((p220) ∧ (b722))
  let b724 : Prop := ((p24) ∧ (b723))
  let b725 : Prop := ((p23) ∧ (b724))
  let b726 : Prop := ((p224) ∧ (¬p78))
  let b727 : Prop := ((p223) ∧ (b726))
  let b728 : Prop := ((p226) ∧ (¬p227))
  let b729 : Prop := ((p224) ∧ (b728))
  let b730 : Prop := ((p228) ∧ (¬p229) ∨ ¬(p228) ∧ (¬p12))
  let b731 : Prop := ((¬p227) ∧ (b730))
  let b732 : Prop := ((p225) ∧ (b729) ∨ ¬(p225) ∧ (b731))
  let b733 : Prop := ((p222) ∧ (b727) ∨ ¬(p222) ∧ (b732))
  let b734 : Prop := ((p2) ∧ (b733))
  let b735 : Prop := ((¬p230) ∧ (¬p40))
  let b736 : Prop := ((p179) ∧ (b735))
  let b737 : Prop := ((p23) ∧ (b736))
  let b738 : Prop := ((p50) ∧ (b737))
  let b739 : Prop := ((p224) ∧ (¬p233))
  let b740 : Prop := ((p232) ∧ (b739))
  let b741 : Prop := ((p235) ∧ (¬p176))
  let b742 : Prop := ((p224) ∧ (b741))
  let b743 : Prop := ((p236) ∧ (¬p237) ∨ ¬(p236) ∧ (¬p12))
  let b744 : Prop := ((¬p176) ∧ (b743))
  let b745 : Prop := ((p234) ∧ (b742) ∨ ¬(p234) ∧ (b744))
  let b746 : Prop := ((p231) ∧ (b740) ∨ ¬(p231) ∧ (b745))
  let b747 : Prop := ((p50) ∧ (b746))
  let b748 : Prop := ((p24) ∧ (b747))
  let b749 : Prop := ((p13) ∧ (b748))
  let b750 : Prop := ((p46) ∧ (b382))
  let b751 : Prop := ((b749) ∨ (b750))
  let b752 : Prop := ((b738) ∨ (b751))
  let b753 : Prop := ((b734) ∨ (b752))
  let b754 : Prop := ((b725) ∨ (b753))
  let b755 : Prop := ((p50) ∧ (p238))
  let b756 : Prop := ((p242) ∧ (p58))
  let b757 : Prop := ((p240) ∧ (p241) ∨ ¬(p240) ∧ (b756))
  let b758 : Prop := ((¬p239) ∨ (b757))
  let b759 : Prop := ((p68) ∧ (b758))
  let b760 : Prop := ((¬p47) ∨ (p243))
  let b761 : Prop := ((p59) ∧ (b760))
  let b762 : Prop := ((p244) ∧ (¬p44) ∨ ¬(p244) ∧ (b397))
  let b763 : Prop := ((p245) ∧ (¬p246) ∨ ¬(p245) ∧ (b399))
  let b764 : Prop := ((p60) ∧ (b762) ∨ ¬(p60) ∧ (b763))
  let b765 : Prop := ((p46) ∧ (b764))
  let b766 : Prop := ((¬p247) ∧ (¬p248))
  let b767 : Prop := ((p53) ∧ (b766))
  let b768 : Prop := ((p250) ∧ (b739))
  let b769 : Prop := ((p252) ∧ (¬p176))
  let b770 : Prop := ((p224) ∧ (b769))
  let b771 : Prop := ((p253) ∧ (¬p254) ∨ ¬(p253) ∧ (¬p255))
  let b772 : Prop := ((¬p176) ∧ (b771))
  let b773 : Prop := ((p251) ∧ (b770) ∨ ¬(p251) ∧ (b772))
  let b774 : Prop := ((p249) ∧ (b768) ∨ ¬(p249) ∧ (b773))
  let b775 : Prop := ((p14) ∧ (b774))
  let b776 : Prop := ((p179) ∧ (¬p230))
  let b777 : Prop := ((p23) ∧ (b776))
  let b778 : Prop := ((p50) ∧ (b777))
  let b779 : Prop := ((¬p256) ∧ (¬p20))
  let b780 : Prop := ((¬p39) ∧ (b779))
  let b781 : Prop := ((p38) ∧ (b780))
  let b782 : Prop := ((p46) ∧ (b781))
  let b783 : Prop := ((b778) ∨ (b782))
  let b784 : Prop := ((b775) ∨ (b783))
  let b785 : Prop := ((p71) ∧ (b784))
  let b786 : Prop := ((¬p62) ∨ (¬p260))
  let b787 : Prop := ((p258) ∧ (¬p259) ∨ ¬(p258) ∧ (b786))
  let b788 : Prop := ((¬p263) ∨ (¬p264))
  let b789 : Prop := ((p261) ∧ (¬p262) ∨ ¬(p261) ∧ (b788))
  let b790 : Prop := ((p257) ∧ (b787) ∨ ¬(p257) ∧ (b789))
  let b791 : Prop := ((p50) ∧ (b790))
  let b792 : Prop := ((p49) ∧ (b791))
  let b793 : Prop := ((b785) ∨ (b792))
  let b794 : Prop := ((b432) ∨ (b793))
  let b795 : Prop := ((b767) ∨ (b794))
  let b796 : Prop := ((b765) ∨ (b795))
  let b797 : Prop := ((b761) ∨ (b796))
  let b798 : Prop := ((b759) ∨ (b797))
  let b799 : Prop := ((b755) ∨ (b798))
  let b800 : Prop := ((b387) ∨ (b799))
  let b801 : Prop := ((p1) ∧ (¬b754) ∨ ¬(p1) ∧ (b800))
  let b802 : Prop := ((¬p265) ∧ (¬p1))
  let b803 : Prop := ((p213) ∧ (b802))
  let b804 : Prop := ((p23) ∧ (b803))
  let b805 : Prop := ((p50) ∧ (b804))
  let b806 : Prop := ((p224) ∧ (¬p268))
  let b807 : Prop := ((p267) ∧ (b806))
  let b808 : Prop := ((p270) ∧ (¬p211))
  let b809 : Prop := ((p224) ∧ (b808))
  let b810 : Prop := ((p236) ∧ (¬p271) ∨ ¬(p236) ∧ (¬p91))
  let b811 : Prop := ((¬p211) ∧ (b810))
  let b812 : Prop := ((p269) ∧ (b809) ∨ ¬(p269) ∧ (b811))
  let b813 : Prop := ((p266) ∧ (b807) ∨ ¬(p266) ∧ (b812))
  let b814 : Prop := ((p50) ∧ (b813))
  let b815 : Prop := ((p24) ∧ (b814))
  let b816 : Prop := ((p46) ∧ (b465))
  let b817 : Prop := ((¬p273) ∧ (¬p1))
  let b818 : Prop := ((¬p92) ∧ (b817))
  let b819 : Prop := ((p272) ∧ (b818))
  let b820 : Prop := ((p24) ∧ (b819))
  let b821 : Prop := ((p23) ∧ (b820))
  let b822 : Prop := ((b816) ∨ (b821))
  let b823 : Prop := ((b815) ∨ (b822))
  let b824 : Prop := ((b805) ∨ (b823))
  let b825 : Prop := ((¬p103) ∨ (¬p277))
  let b826 : Prop := ((p275) ∧ (¬p276) ∨ ¬(p275) ∧ (b825))
  let b827 : Prop := ((¬p280) ∨ (¬p281))
  let b828 : Prop := ((p278) ∧ (¬p279) ∨ ¬(p278) ∧ (b827))
  let b829 : Prop := ((p274) ∧ (b826) ∨ ¬(p274) ∧ (b828))
  let b830 : Prop := ((p50) ∧ (b829))
  let b831 : Prop := ((p106) ∧ (b830))
  let b832 : Prop := ((p103) ∧ (b831))
  let b833 : Prop := ((p282) ∧ (¬p283) ∨ ¬(p282) ∧ (b487))
  let b834 : Prop := ((p284) ∧ (¬p285) ∨ ¬(p284) ∧ (b489))
  let b835 : Prop := ((p122) ∧ (b833) ∨ ¬(p122) ∧ (b834))
  let b836 : Prop := ((p46) ∧ (b835))
  let b837 : Prop := ((p103) ∧ (b836))
  let b838 : Prop := ((¬p117) ∨ (¬p260))
  let b839 : Prop := ((p258) ∧ (¬p287) ∨ ¬(p258) ∧ (b838))
  let b840 : Prop := ((¬p290) ∨ (¬p291))
  let b841 : Prop := ((p288) ∧ (¬p289) ∨ ¬(p288) ∧ (b840))
  let b842 : Prop := ((p286) ∧ (b839) ∨ ¬(p286) ∧ (b841))
  let b843 : Prop := ((p50) ∧ (b842))
  let b844 : Prop := ((p42) ∧ (b843))
  let b845 : Prop := ((¬p235) ∨ (¬p296))
  let b846 : Prop := ((¬p224) ∨ (b845))
  let b847 : Prop := ((p294) ∧ (p295) ∨ ¬(p294) ∧ (b846))
  let b848 : Prop := ((p293) ∧ (b847))
  let b849 : Prop := ((p234) ∧ (¬p224) ∨ ¬(p234) ∧ (¬p12))
  let b850 : Prop := ((¬p297) ∧ (b849))
  let b851 : Prop := ((p292) ∧ (b848) ∨ ¬(p292) ∧ (b850))
  let b852 : Prop := ((p50) ∧ (b851))
  let b853 : Prop := ((p24) ∧ (b852))
  let b854 : Prop := ((p298) ∧ (¬p178))
  let b855 : Prop := ((p23) ∧ (b854))
  let b856 : Prop := ((p50) ∧ (b855))
  let b857 : Prop := ((¬p299) ∧ (¬p138))
  let b858 : Prop := ((¬p146) ∧ (b857))
  let b859 : Prop := ((p145) ∧ (b858))
  let b860 : Prop := ((p37) ∧ (b859))
  let b861 : Prop := ((p46) ∧ (b860))
  let b862 : Prop := ((¬p301) ∧ (¬p147))
  let b863 : Prop := ((¬p140) ∧ (b862))
  let b864 : Prop := ((p300) ∧ (b863))
  let b865 : Prop := ((p24) ∧ (b864))
  let b866 : Prop := ((p23) ∧ (b865))
  let b867 : Prop := ((b861) ∨ (b866))
  let b868 : Prop := ((b856) ∨ (b867))
  let b869 : Prop := ((b853) ∨ (b868))
  let b870 : Prop := ((p1) ∧ (b869))
  let b871 : Prop := ((¬p104) ∨ (p302))
  let b872 : Prop := ((p121) ∧ (b871))
  let b873 : Prop := ((p103) ∧ (b872))
  let b874 : Prop := ((p306) ∧ (p114))
  let b875 : Prop := ((p304) ∧ (p305) ∨ ¬(p304) ∧ (b874))
  let b876 : Prop := ((¬p303) ∨ (b875))
  let b877 : Prop := ((p130) ∧ (b876))
  let b878 : Prop := ((p213) ∧ (¬p265))
  let b879 : Prop := ((p23) ∧ (b878))
  let b880 : Prop := ((p50) ∧ (b879))
  let b881 : Prop := ((p308) ∧ (b806))
  let b882 : Prop := ((p310) ∧ (¬p211))
  let b883 : Prop := ((p224) ∧ (b882))
  let b884 : Prop := ((p253) ∧ (¬p311) ∨ ¬(p253) ∧ (¬p312))
  let b885 : Prop := ((¬p211) ∧ (b884))
  let b886 : Prop := ((p309) ∧ (b883) ∨ ¬(p309) ∧ (b885))
  let b887 : Prop := ((p307) ∧ (b881) ∨ ¬(p307) ∧ (b886))
  let b888 : Prop := ((p14) ∧ (b887))
  let b889 : Prop := ((¬p313) ∧ (¬p89))
  let b890 : Prop := ((¬p101) ∧ (b889))
  let b891 : Prop := ((p100) ∧ (b890))
  let b892 : Prop := ((p46) ∧ (b891))
  let b893 : Prop := ((b888) ∨ (b892))
  let b894 : Prop := ((b880) ∨ (b893))
  let b895 : Prop := ((p316) ∧ (p317))
  let b896 : Prop := ((p314) ∧ (p315) ∨ ¬(p314) ∧ (b895))
  let b897 : Prop := ((p153) ∧ (b896) ∨ ¬(p153) ∧ (¬p318))
  let b898 : Prop := ((p46) ∧ (b897))
  let b899 : Prop := ((p117) ∧ (b898))
  let b900 : Prop := ((¬p319) ∧ (¬p320))
  let b901 : Prop := ((p50) ∧ (b900))
  let b902 : Prop := ((p117) ∧ (b901))
  let b903 : Prop := ((b899) ∨ (b902))
  let b904 : Prop := ((p147) ∧ (b894) ∨ ¬(p147) ∧ (b903))
  let b905 : Prop := ((¬p321) ∧ (¬p322))
  let b906 : Prop := ((p109) ∧ (b905))
  let b907 : Prop := ((p244) ∧ (¬p323) ∨ ¬(p244) ∧ (b481))
  let b908 : Prop := ((p64) ∧ (¬p324) ∨ ¬(p64) ∧ (b483))
  let b909 : Prop := ((p115) ∧ (b907) ∨ ¬(p115) ∧ (b908))
  let b910 : Prop := ((p46) ∧ (b909))
  let b911 : Prop := ((p42) ∧ (b910))
  let b912 : Prop := ((¬p178) ∧ (¬p147))
  let b913 : Prop := ((p298) ∧ (b912))
  let b914 : Prop := ((p23) ∧ (b913))
  let b915 : Prop := ((p50) ∧ (b914))
  let b916 : Prop := ((p224) ∧ (¬p205))
  let b917 : Prop := ((p293) ∧ (b916))
  let b918 : Prop := ((p326) ∧ (¬p297))
  let b919 : Prop := ((p224) ∧ (b918))
  let b920 : Prop := ((p236) ∧ (¬p327) ∨ ¬(p236) ∧ (¬p2))
  let b921 : Prop := ((¬p297) ∧ (b920))
  let b922 : Prop := ((p325) ∧ (b919) ∨ ¬(p325) ∧ (b921))
  let b923 : Prop := ((p292) ∧ (b917) ∨ ¬(p292) ∧ (b922))
  let b924 : Prop := ((p50) ∧ (b923))
  let b925 : Prop := ((p24) ∧ (b924))
  let b926 : Prop := ((p46) ∧ (b519))
  let b927 : Prop := ((b926) ∨ (b866))
  let b928 : Prop := ((b925) ∨ (b927))
  let b929 : Prop := ((b915) ∨ (b928))
  let b930 : Prop := ((p103) ∧ (b755))
  let b931 : Prop := ((p1) ∧ (b929) ∨ ¬(p1) ∧ (b930))
  let b932 : Prop := ((b911) ∨ (b931))
  let b933 : Prop := ((b563) ∨ (b932))
  let b934 : Prop := ((b536) ∨ (b933))
  let b935 : Prop := ((b618) ∨ (b934))
  let b936 : Prop := ((b906) ∨ (b935))
  let b937 : Prop := ((b904) ∨ (b936))
  let b938 : Prop := ((b877) ∨ (b937))
  let b939 : Prop := ((b873) ∨ (b938))
  let b940 : Prop := ((b870) ∨ (b939))
  let b941 : Prop := ((b844) ∨ (b940))
  let b942 : Prop := ((b837) ∨ (b941))
  let b943 : Prop := ((b832) ∨ (b942))
  let b944 : Prop := ((p40) ∧ (¬b824) ∨ ¬(p40) ∧ (b943))
  let b945 : Prop := ((p329) ∧ (¬p1))
  let b946 : Prop := ((p331) ∧ (¬p1))
  let b947 : Prop := ((p228) ∧ (¬p332) ∨ ¬(p228) ∧ (¬p167))
  let b948 : Prop := ((¬p1) ∧ (b947))
  let b949 : Prop := ((p330) ∧ (b946) ∨ ¬(p330) ∧ (b948))
  let b950 : Prop := ((p328) ∧ (b945) ∨ ¬(p328) ∧ (b949))
  let b951 : Prop := ((¬p38) ∨ (p256))
  let b952 : Prop := ((¬p146) ∨ (b951))
  let b953 : Prop := ((p20) ∨ (b952))
  let b954 : Prop := ((p37) ∧ (b953))
  let b955 : Prop := ((p59) ∧ (b954))
  let b956 : Prop := ((p68) ∧ (p37))
  let b957 : Prop := ((¬p220) ∨ (p221))
  let b958 : Prop := ((p40) ∨ (b957))
  let b959 : Prop := ((¬p140) ∨ (b958))
  let b960 : Prop := ((p24) ∧ (b959))
  let b961 : Prop := ((p59) ∧ (b960))
  let b962 : Prop := ((p13) ∧ (p24))
  let b963 : Prop := ((p68) ∧ (b962))
  let b964 : Prop := ((b961) ∨ (b963))
  let b965 : Prop := ((b956) ∨ (b964))
  let b966 : Prop := ((b955) ∨ (b965))
  let b967 : Prop := ((p2) ∨ (b966))
  let b968 : Prop := ((b761) ∨ (b759))
  let b969 : Prop := ((p1) ∧ (b967) ∨ ¬(p1) ∧ (b968))
  let b970 : Prop := ((p37) ∧ (b605))
  let b971 : Prop := ((¬p335) ∧ (¬p1))
  let b972 : Prop := ((¬p334) ∧ (b971))
  let b973 : Prop := ((p333) ∧ (b972))
  let b974 : Prop := ((p24) ∧ (b973))
  let b975 : Prop := ((b970) ∨ (b974))
  let b976 : Prop := ((p40) ∧ (b975))
  let b977 : Prop := ((¬p272) ∨ (p273))
  let b978 : Prop := ((¬p334) ∨ (b977))
  let b979 : Prop := ((p1) ∨ (b978))
  let b980 : Prop := ((p24) ∧ (b979))
  let b981 : Prop := ((¬p100) ∨ (p313))
  let b982 : Prop := ((¬p169) ∨ (b981))
  let b983 : Prop := ((p89) ∨ (b982))
  let b984 : Prop := ((p37) ∧ (b983))
  let b985 : Prop := ((b980) ∨ (b984))
  let b986 : Prop := ((b873) ∨ (b877))
  let b987 : Prop := ((p40) ∧ (b985) ∨ ¬(p40) ∧ (b986))
  let b988 : Prop := ((p37) ∧ (b700))
  let b989 : Prop := ((p59) ∧ (b988))
  let b990 : Prop := ((¬p337) ∧ (¬p40))
  let b991 : Prop := ((¬p140) ∧ (b990))
  let b992 : Prop := ((p336) ∧ (b991))
  let b993 : Prop := ((p24) ∧ (b992))
  let b994 : Prop := ((p59) ∧ (b993))
  let b995 : Prop := ((b989) ∨ (b994))
  let b996 : Prop := ((p1) ∧ (b995))
  let b997 : Prop := ((¬p340) ∧ (¬p341))
  let b998 : Prop := ((¬p339) ∧ (b997))
  let b999 : Prop := ((¬p339) ∧ (¬p329))
  let b1000 : Prop := ((p330) ∧ (b999))
  let b1001 : Prop := ((p342) ∧ (b1000))
  let b1002 : Prop := ((p201) ∨ (b1001))
  let b1003 : Prop := ((p338) ∧ (b998) ∨ ¬(p338) ∧ (b1002))
  let b1004 : Prop := ((¬p330) ∧ (¬p1))
  let b1005 : Prop := ((p328) ∧ (b1003) ∨ ¬(p328) ∧ (b1004))
  let b1006 : Prop := ((p130) ∧ (¬p346))
  let b1007 : Prop := ((p344) ∧ (¬p345) ∨ ¬(p344) ∧ (b1006))
  let b1008 : Prop := ((p343) ∧ (b1007))
  let b1009 : Prop := ((p79) ∧ (b1005) ∨ ¬(p79) ∧ (b1008))
  let b1010 : Prop := ((b996) ∨ (b1009))
  let b1011 : Prop := ((b987) ∨ (b1010))
  let b1012 : Prop := ((b659) ∨ (b1011))
  let b1013 : Prop := ((b656) ∨ (b1012))
  let b1014 : Prop := ((b976) ∨ (b1013))
  let b1015 : Prop := ((b651) ∨ (b1014))
  let b1016 : Prop := ((b969) ∨ (b1015))
  let b1017 : Prop := ((b648) ∨ (b1016))
  let b1018 : Prop := ((p80) ∧ (¬b950) ∨ ¬(p80) ∧ (b1017))
  let b1019 : Prop := ((b944) ∧ (b1018))
  let b1020 : Prop := ((b801) ∧ (b1019))
  let b1021 : Prop := ((b720) ∧ (b1020))
  let b1022 : Prop := ((b597) ∧ (b1021))
  let b1023 : Prop := ((b441) ∧ (b1022))
  let b1024 : Prop := ((¬p63) ∨ (¬p42))
  let b1025 : Prop := ((p45) ∧ (¬p185) ∨ ¬(p45) ∧ (b1024))
  let b1026 : Prop := ((¬p119) ∨ (¬p348))
  let b1027 : Prop := ((p93) ∧ (¬p347) ∨ ¬(p93) ∧ (b1026))
  let b1028 : Prop := ((p115) ∧ (b1025) ∨ ¬(p115) ∧ (b1027))
  let b1029 : Prop := ((¬b1023) ∨ (b1028))
  simp only [ite_prop_iff_or]
  change b1029
  apply Classical.byContradiction
  intro bad
  have c45 : ¬p21 → ¬p12 → ¬b362 → False := gateRule26 p21 p22 p12
  have c49 : ¬b363 → ¬p20 → b362 → False := gateRule23 p20 b362
  have c52 : ¬p18 → b363 → ¬b364 → False := gateRule17 p18 b361 b363
  have c56 : ¬p15 → b364 → ¬b365 → False := gateRule17 p15 b359 b364
  have c60 : ¬b366 → p14 → b365 → False := gateRule15 p14 b365
  have c63 : ¬b367 → p13 → b366 → False := gateRule15 p13 b366
  have c92 : ¬b376 → ¬p36 → ¬p20 → False := gateRule27 p36 p20
  have c95 : ¬p25 → b376 → ¬b377 → False := gateRule17 p25 b375 b376
  have c99 : ¬b378 → p24 → b377 → False := gateRule15 p24 b377
  have c102 : ¬b379 → p23 → b378 → False := gateRule15 p23 b378
  have c105 : ¬b380 → ¬p39 → ¬p40 → False := gateRule27 p39 p40
  have c108 : ¬b381 → p38 → b380 → False := gateRule15 p38 b380
  have c111 : ¬b382 → p37 → b381 → False := gateRule15 p37 b381
  have c112 : ¬b383 → b379 → False := gateRule18 b379 b382
  have c113 : ¬b383 → b382 → False := gateRule19 b379 b382
  have c115 : ¬b384 → b367 → False := gateRule18 b367 b383
  have c116 : ¬b384 → b383 → False := gateRule19 b367 b383
  have c119 : ¬b385 → b384 → False := gateRule19 b357 b384
  have c123 : b386 → p44 → p45 → False := gateRule0 p44 p45
  have c125 : p42 → p43 → b387 → False := gateRule1 p42 p43 b386
  have c127 : ¬p42 → ¬b386 → b387 → False := gateRule2 p42 p43 b386
  have c130 : b388 → p47 → ¬p48 → False := gateRule28 p47 p48
  have c131 : b389 → ¬p46 → False := gateRule5 p46 b388
  have c132 : b389 → ¬b388 → False := gateRule7 p46 b388
  have c136 : b390 → p51 → ¬p52 → False := gateRule28 p51 p52
  have c138 : b391 → ¬b390 → False := gateRule7 p50 b390
  have c141 : b392 → ¬b391 → False := gateRule7 p49 b391
  have c143 : b393 → ¬p57 → False := gateRule5 p57 p58
  have c149 : ¬p55 → ¬b393 → b394 → False := gateRule4 p55 p56 b393
  have c152 : b395 → p54 → ¬b394 → False := gateRule28 p54 b394
  have c153 : b396 → ¬p53 → False := gateRule5 p53 b395
  have c154 : b396 → ¬b395 → False := gateRule7 p53 b395
  have c158 : b397 → p62 → p63 → False := gateRule0 p62 p63
  have c160 : p45 → p61 → b398 → False := gateRule1 p45 p61 b397
  have c162 : ¬p45 → ¬b397 → b398 → False := gateRule2 p45 p61 b397
  have c165 : b399 → p66 → p67 → False := gateRule0 p66 p67
  have c167 : p64 → p65 → b400 → False := gateRule1 p64 p65 b399
  have c169 : ¬p64 → ¬b399 → b400 → False := gateRule2 p64 p65 b399
  have c171 : p60 → ¬b398 → b401 → False := gateRule3 p60 b398 b400
  have c173 : ¬p60 → ¬b400 → b401 → False := gateRule4 p60 b398 b400
  have c174 : b402 → ¬p59 → False := gateRule5 p59 b401
  have c175 : b402 → ¬b401 → False := gateRule7 p59 b401
  have c177 : b403 → p69 → False := gateRule24 p69 p70
  have c178 : b403 → p70 → False := gateRule9 p69 p70
  have c181 : b404 → ¬b403 → False := gateRule7 p68 b403
  have c183 : b405 → ¬p72 → False := gateRule5 p72 b358
  have c204 : p25 → ¬b405 → b411 → False := gateRule3 p25 b405 b410
  have c208 : b412 → ¬b411 → False := gateRule7 p24 b411
  have c211 : b413 → p39 → False := gateRule22 p38 p39
  have c213 : b414 → ¬p37 → False := gateRule5 p37 b413
  have c214 : b414 → ¬b413 → False := gateRule7 p37 b413
  have c218 : b415 → ¬b412 → ¬b414 → False := gateRule10 b412 b414
  have c219 : b416 → ¬p71 → False := gateRule5 p71 b415
  have c220 : b416 → ¬b415 → False := gateRule7 p71 b415
  have c222 : b417 → ¬p77 → False := gateRule6 p77 p78
  have c229 : p15 → ¬b417 → b419 → False := gateRule3 p15 b417 b418
  have c233 : b420 → ¬b419 → False := gateRule7 p14 b419
  have c235 : b421 → ¬p79 → False := gateRule6 p79 p80
  have c242 : p25 → ¬b421 → b423 → False := gateRule3 p25 b421 b422
  have c246 : b424 → ¬b423 → False := gateRule7 p24 b423
  have c249 : b425 → ¬b424 → False := gateRule7 p23 b424
  have c251 : b426 → ¬p81 → False := gateRule6 p81 p82
  have c258 : p39 → ¬b426 → b428 → False := gateRule3 p39 b426 b427
  have c261 : b429 → ¬p37 → False := gateRule5 p37 b428
  have c262 : b429 → ¬b428 → False := gateRule7 p37 b428
  have c266 : b430 → ¬b425 → ¬b429 → False := gateRule10 b425 b429
  have c269 : b431 → ¬b420 → ¬b430 → False := gateRule10 b420 b430
  have c270 : b432 → ¬p71 → False := gateRule5 p71 b431
  have c271 : b432 → ¬b431 → False := gateRule7 p71 b431
  have c275 : b433 → ¬b416 → ¬b432 → False := gateRule10 b416 b432
  have c278 : b434 → ¬b404 → ¬b433 → False := gateRule10 b404 b433
  have c281 : b435 → ¬b402 → ¬b434 → False := gateRule10 b402 b434
  have c284 : b436 → ¬b396 → ¬b435 → False := gateRule10 b396 b435
  have c287 : b437 → ¬b392 → ¬b436 → False := gateRule10 b392 b436
  have c290 : b438 → ¬b389 → ¬b437 → False := gateRule10 b389 b437
  have c293 : b439 → ¬b387 → ¬b438 → False := gateRule10 b387 b438
  have c296 : b440 → ¬p41 → ¬b439 → False := gateRule10 p41 b439
  have c298 : p1 → b385 → b441 → False := gateRule1 p1 b385 b440
  have c300 : ¬p1 → ¬b440 → b441 → False := gateRule2 p1 b385 b440
  have c385 : b468 → ¬p46 → False := gateRule5 p46 p102
  have c386 : b468 → ¬p102 → False := gateRule7 p46 p102
  have c388 : b469 → ¬p42 → False := gateRule5 p42 b468
  have c389 : b469 → ¬b468 → False := gateRule7 p42 b468
  have c397 : b472 → ¬p103 → False := gateRule5 p103 b471
  have c402 : b473 → p107 → ¬p108 → False := gateRule28 p107 p108
  have c404 : b474 → ¬b473 → False := gateRule7 p50 b473
  have c407 : b475 → ¬b474 → False := gateRule7 p106 b474
  have c409 : b476 → ¬p103 → False := gateRule5 p103 b475
  have c410 : b476 → ¬b475 → False := gateRule7 p103 b475
  have c422 : b480 → ¬p109 → False := gateRule5 p109 b479
  have c427 : b481 → p63 → p117 → False := gateRule0 p63 p117
  have c431 : ¬p45 → ¬b481 → b482 → False := gateRule2 p45 p116 b481
  have c440 : p115 → ¬b482 → b485 → False := gateRule3 p115 b482 b484
  have c443 : b486 → ¬p42 → False := gateRule5 p42 b485
  have c444 : b486 → ¬b485 → False := gateRule7 p42 b485
  have c464 : b492 → ¬p121 → False := gateRule5 p121 b491
  have c467 : b493 → ¬p103 → False := gateRule5 p103 b492
  have c468 : b493 → ¬b492 → False := gateRule7 p103 b492
  have c470 : b494 → p131 → False := gateRule24 p131 p132
  have c471 : b494 → p132 → False := gateRule9 p131 p132
  have c474 : b495 → ¬b494 → False := gateRule7 p130 b494
  have c479 : b497 → ¬p134 → False := gateRule5 p134 b496
  have c500 : p133 → ¬b497 → b503 → False := gateRule3 p133 b497 b502
  have c504 : b504 → ¬b503 → False := gateRule7 p14 b503
  have c542 : b516 → ¬p23 → False := gateRule5 p23 b515
  have c545 : b517 → p146 → False := gateRule24 p146 p147
  have c549 : b518 → ¬b517 → False := gateRule7 p145 b517
  have c552 : b519 → ¬b518 → False := gateRule7 p37 b518
  have c556 : b520 → ¬b516 → ¬b519 → False := gateRule10 b516 b519
  have c559 : b521 → ¬b504 → ¬b520 → False := gateRule10 b504 b520
  have c561 : b522 → ¬p41 → False := gateRule7 p103 p41
  have c564 : p1 → ¬b521 → b523 → False := gateRule3 p1 b521 b522
  have c566 : ¬p1 → ¬b522 → b523 → False := gateRule4 p1 b521 b522
  have c606 : b536 → ¬p147 → False := gateRule5 p147 b535
  have c645 : b548 → p153 → False := gateRule24 p153 p154
  have c649 : b549 → ¬b548 → False := gateRule7 p117 b548
  have c654 : ¬p147 → ¬b549 → b550 → False := gateRule4 p147 b547 b549
  have c661 : b553 → p133 → False := gateRule8 p133 b552
  have c665 : b554 → ¬b553 → False := gateRule7 p14 b553
  have c671 : b556 → ¬p37 → False := gateRule5 p37 b555
  have c683 : b560 → ¬p23 → False := gateRule5 p23 b559
  have c688 : b561 → ¬b556 → ¬b560 → False := gateRule10 b556 b560
  have c691 : b562 → ¬b554 → ¬b561 → False := gateRule10 b554 b561
  have c693 : p1 → ¬b562 → b563 → False := gateRule3 p1 b562 b387
  have c695 : ¬p1 → ¬b387 → b563 → False := gateRule4 p1 b562 b387
  have c706 : b567 → ¬p134 → False := gateRule5 p134 b566
  have c717 : p133 → ¬b567 → b570 → False := gateRule3 p133 b567 b569
  have c721 : b571 → ¬b570 → False := gateRule7 p14 b570
  have c750 : b580 → ¬p23 → False := gateRule5 p23 b579
  have c754 : b581 → p146 → False := gateRule22 p145 p146
  have c757 : b582 → ¬b581 → False := gateRule7 p37 b581
  have c761 : b583 → ¬b580 → ¬b582 → False := gateRule10 b580 b582
  have c764 : b584 → ¬b571 → ¬b583 → False := gateRule10 b571 b583
  have c765 : b585 → ¬p1 → False := gateRule5 p1 b584
  have c766 : b585 → ¬b584 → False := gateRule7 p1 b584
  have c770 : b586 → ¬b563 → ¬b585 → False := gateRule10 b563 b585
  have c773 : b587 → ¬b550 → ¬b586 → False := gateRule10 b550 b586
  have c776 : b588 → ¬b536 → ¬b587 → False := gateRule10 b536 b587
  have c779 : b589 → ¬b523 → ¬b588 → False := gateRule10 b523 b588
  have c782 : b590 → ¬b495 → ¬b589 → False := gateRule10 b495 b589
  have c785 : b591 → ¬b493 → ¬b590 → False := gateRule10 b493 b590
  have c788 : b592 → ¬b486 → ¬b591 → False := gateRule10 b486 b591
  have c791 : b593 → ¬b480 → ¬b592 → False := gateRule10 b480 b592
  have c794 : b594 → ¬b476 → ¬b593 → False := gateRule10 b476 b593
  have c797 : b595 → ¬b472 → ¬b594 → False := gateRule10 b472 b594
  have c800 : b596 → ¬b469 → ¬b595 → False := gateRule10 b469 b595
  have c804 : ¬p40 → ¬b596 → b597 → False := gateRule2 p40 b467 b596
  have c866 : b617 → ¬p175 → False := gateRule7 p46 p175
  have c869 : b618 → ¬b617 → False := gateRule7 p42 b617
  have c874 : ¬p40 → ¬b618 → b619 → False := gateRule4 p40 b616 b618
  have c934 : b639 → ¬b392 → ¬b396 → False := gateRule10 b392 b396
  have c937 : b640 → ¬b389 → ¬b639 → False := gateRule10 b389 b639
  have c941 : ¬p1 → ¬b640 → b641 → False := gateRule4 p1 b638 b640
  have c963 : b648 → ¬p59 → False := gateRule5 p59 b647
  have c967 : b649 → ¬b403 → False := gateRule7 p49 b403
  have c970 : b650 → ¬b649 → False := gateRule7 p68 b649
  have c973 : b651 → ¬b650 → False := gateRule7 p121 b650
  have c986 : b655 → ¬p53 → False := gateRule5 p53 b654
  have c989 : b656 → ¬p121 → False := gateRule5 p121 b655
  have c990 : b656 → ¬b655 → False := gateRule7 p121 b655
  have c995 : b658 → p46 → False := gateRule8 p46 b657
  have c998 : b659 → ¬p109 → False := gateRule5 p109 b658
  have c999 : b659 → ¬b658 → False := gateRule7 p109 b658
  have c1003 : b660 → ¬b656 → ¬b659 → False := gateRule10 b656 b659
  have c1006 : b661 → ¬b651 → ¬b660 → False := gateRule10 b651 b660
  have c1009 : b662 → ¬b648 → ¬b661 → False := gateRule10 b648 b661
  have c1013 : ¬p80 → ¬b662 → b663 → False := gateRule4 p80 b642 b662
  have c1043 : b673 → ¬p205 → False := gateRule6 p205 p206
  have c1049 : ¬p203 → ¬b673 → b674 → False := gateRule2 p203 p204 b673
  have c1051 : b675 → ¬b674 → False := gateRule7 p160 b674
  have c1060 : b678 → ¬p207 → False := gateRule5 p207 b677
  have c1065 : b679 → ¬b675 → ¬b678 → False := gateRule10 b675 b678
  have c1069 : ¬p196 → ¬b679 → b680 → False := gateRule4 p196 b672 b679
  have c1114 : b695 → ¬b476 → ¬b480 → False := gateRule10 b476 b480
  have c1117 : b696 → ¬b472 → ¬b695 → False := gateRule10 b472 b695
  have c1120 : b697 → ¬b469 → ¬b696 → False := gateRule10 b469 b696
  have c1124 : ¬p40 → ¬b697 → b698 → False := gateRule4 p40 b694 b697
  have c1170 : b714 → ¬p1 → False := gateRule5 p1 b713
  have c1175 : b715 → ¬b698 → ¬b714 → False := gateRule10 b698 b714
  have c1178 : b716 → ¬b680 → ¬b715 → False := gateRule10 b680 b715
  have c1181 : b717 → ¬b663 → ¬b716 → False := gateRule10 b663 b716
  have c1184 : b718 → ¬b641 → ¬b717 → False := gateRule10 b641 b717
  have c1187 : b719 → ¬b619 → ¬b718 → False := gateRule10 b619 b718
  have c1191 : ¬p161 → ¬b719 → b720 → False := gateRule2 p161 b603 b719
  have c1301 : b755 → ¬p238 → False := gateRule7 p50 p238
  have c1304 : b756 → ¬p58 → False := gateRule7 p242 p58
  have c1309 : ¬p240 → ¬b756 → b757 → False := gateRule4 p240 p241 b756
  have c1312 : b758 → p239 → ¬b757 → False := gateRule28 p239 b757
  have c1314 : b759 → ¬b758 → False := gateRule7 p68 b758
  have c1319 : b761 → ¬p59 → False := gateRule5 p59 b760
  have c1548 : b832 → ¬p103 → False := gateRule5 p103 b831
  have c1566 : b837 → ¬p103 → False := gateRule5 p103 b836
  have c1587 : b843 → ¬p50 → False := gateRule5 p50 b842
  have c1591 : b844 → ¬b843 → False := gateRule7 p42 b843
  have c1671 : b870 → ¬p1 → False := gateRule5 p1 b869
  have c1677 : b872 → ¬p121 → False := gateRule5 p121 b871
  have c1680 : b873 → ¬p103 → False := gateRule5 p103 b872
  have c1681 : b873 → ¬b872 → False := gateRule7 p103 b872
  have c1684 : b874 → ¬p114 → False := gateRule7 p306 p114
  have c1689 : ¬p304 → ¬b874 → b875 → False := gateRule4 p304 p305 b874
  have c1692 : b876 → p303 → ¬b875 → False := gateRule28 p303 b875
  have c1694 : b877 → ¬b876 → False := gateRule7 p130 b876
  have c1750 : b895 → ¬p316 → False := gateRule5 p316 p317
  have c1756 : ¬p314 → ¬b895 → b896 → False := gateRule4 p314 p315 b895
  have c1758 : p153 → ¬b896 → b897 → False := gateRule29 p153 b896 p318
  have c1762 : b898 → ¬b897 → False := gateRule7 p46 b897
  have c1765 : b899 → ¬b898 → False := gateRule7 p117 b898
  have c1770 : b901 → ¬p50 → False := gateRule5 p50 b900
  have c1774 : b902 → ¬b901 → False := gateRule7 p117 b901
  have c1778 : b903 → ¬b899 → ¬b902 → False := gateRule10 b899 b902
  have c1782 : ¬p147 → ¬b903 → b904 → False := gateRule4 p147 b894 b903
  have c1784 : b905 → p322 → False := gateRule9 p321 p322
  have c1787 : b906 → ¬b905 → False := gateRule7 p109 b905
  have c1804 : b911 → ¬p42 → False := gateRule5 p42 b910
  have c1865 : b930 → ¬b755 → False := gateRule7 p103 b755
  have c1870 : ¬p1 → ¬b930 → b931 → False := gateRule4 p1 b929 b930
  have c1873 : b932 → ¬b911 → ¬b931 → False := gateRule10 b911 b931
  have c1876 : b933 → ¬b563 → ¬b932 → False := gateRule10 b563 b932
  have c1879 : b934 → ¬b536 → ¬b933 → False := gateRule10 b536 b933
  have c1882 : b935 → ¬b618 → ¬b934 → False := gateRule10 b618 b934
  have c1885 : b936 → ¬b906 → ¬b935 → False := gateRule10 b906 b935
  have c1888 : b937 → ¬b904 → ¬b936 → False := gateRule10 b904 b936
  have c1891 : b938 → ¬b877 → ¬b937 → False := gateRule10 b877 b937
  have c1894 : b939 → ¬b873 → ¬b938 → False := gateRule10 b873 b938
  have c1897 : b940 → ¬b870 → ¬b939 → False := gateRule10 b870 b939
  have c1900 : b941 → ¬b844 → ¬b940 → False := gateRule10 b844 b940
  have c1903 : b942 → ¬b837 → ¬b941 → False := gateRule10 b837 b941
  have c1906 : b943 → ¬b832 → ¬b942 → False := gateRule10 b832 b942
  have c1910 : ¬p40 → ¬b943 → b944 → False := gateRule2 p40 b824 b943
  have c1985 : b968 → ¬b761 → ¬b759 → False := gateRule10 b761 b759
  have c1989 : ¬p1 → ¬b968 → b969 → False := gateRule4 p1 b967 b968
  have c2008 : b976 → ¬p40 → False := gateRule5 p40 b975
  have c2040 : b986 → ¬b873 → ¬b877 → False := gateRule10 b873 b877
  have c2044 : ¬p40 → ¬b986 → b987 → False := gateRule4 p40 b985 b986
  have c2069 : b996 → ¬p1 → False := gateRule5 p1 b995
  have c2072 : b997 → p340 → False := gateRule24 p340 p341
  have c2076 : b998 → ¬b997 → False := gateRule25 p339 b997
  have c2081 : b1000 → ¬p330 → False := gateRule5 p330 b999
  have c2085 : b1001 → ¬b1000 → False := gateRule7 p342 b1000
  have c2089 : b1002 → ¬p201 → ¬b1001 → False := gateRule10 p201 b1001
  have c2091 : p338 → ¬b998 → b1003 → False := gateRule3 p338 b998 b1002
  have c2093 : ¬p338 → ¬b1002 → b1003 → False := gateRule4 p338 b998 b1002
  have c2098 : p328 → ¬b1003 → b1005 → False := gateRule3 p328 b1003 b1004
  have c2112 : p79 → ¬b1005 → b1009 → False := gateRule3 p79 b1005 b1008
  have c2117 : b1010 → ¬b996 → ¬b1009 → False := gateRule10 b996 b1009
  have c2120 : b1011 → ¬b987 → ¬b1010 → False := gateRule10 b987 b1010
  have c2123 : b1012 → ¬b659 → ¬b1011 → False := gateRule10 b659 b1011
  have c2126 : b1013 → ¬b656 → ¬b1012 → False := gateRule10 b656 b1012
  have c2129 : b1014 → ¬b976 → ¬b1013 → False := gateRule10 b976 b1013
  have c2132 : b1015 → ¬b651 → ¬b1014 → False := gateRule10 b651 b1014
  have c2135 : b1016 → ¬b969 → ¬b1015 → False := gateRule10 b969 b1015
  have c2138 : b1017 → ¬b648 → ¬b1016 → False := gateRule10 b648 b1016
  have c2142 : ¬p80 → ¬b1017 → b1018 → False := gateRule2 p80 b950 b1017
  have c2143 : b1019 → ¬b944 → False := gateRule5 b944 b1018
  have c2144 : b1019 → ¬b1018 → False := gateRule7 b944 b1018
  have c2147 : b1020 → ¬b1019 → False := gateRule7 b801 b1019
  have c2149 : b1021 → ¬b720 → False := gateRule5 b720 b1020
  have c2150 : b1021 → ¬b1020 → False := gateRule7 b720 b1020
  have c2152 : b1022 → ¬b597 → False := gateRule5 b597 b1021
  have c2153 : b1022 → ¬b1021 → False := gateRule7 b597 b1021
  have c2155 : b1023 → ¬b441 → False := gateRule5 b441 b1022
  have c2156 : b1023 → ¬b1022 → False := gateRule7 b441 b1022
  have c2158 : ¬b1024 → ¬p63 → False := gateRule11 p63 p42
  have c2159 : ¬b1024 → ¬p42 → False := gateRule12 p63 p42
  have c2161 : p45 → ¬p185 → ¬b1025 → False := gateRule20 p45 p185 b1024
  have c2163 : ¬p45 → b1024 → ¬b1025 → False := gateRule13 p45 p185 b1024
  have c2165 : ¬b1026 → ¬p119 → False := gateRule11 p119 p348
  have c2166 : ¬b1026 → ¬p348 → False := gateRule12 p119 p348
  have c2168 : p93 → ¬p347 → ¬b1027 → False := gateRule20 p93 p347 b1026
  have c2170 : ¬p93 → b1026 → ¬b1027 → False := gateRule13 p93 p347 b1026
  have c2172 : p115 → b1025 → ¬b1028 → False := gateRule16 p115 b1025 b1027
  have c2174 : ¬p115 → b1027 → ¬b1028 → False := gateRule17 p115 b1025 b1027
  have c2176 : ¬b1029 → ¬b1023 → False := gateRule14 b1023 b1028
  have c2177 : ¬b1029 → b1028 → False := gateRule21 b1023 b1028
  have c2179 : b1029 → False := bad
  have c2180 : p45 → ¬p131 → False := ar2_6_2180 k r0 r1 r2 r3 dom
  have c2182 : ¬p61 → False := ar2_6_2182 k r0 r1 r2 r3 dom
  have c2187 : ¬p1 → p80 → False := ar2_6_2187 k r0 r1 r2 r3 dom
  have c2188 : ¬p13 → False := ar2_6_2188 k r0 r1 r2 r3 dom
  have c2189 : ¬p37 → ¬p24 → False := ar2_6_2189 k r0 r1 r2 r3 dom
  have c2192 : ¬p62 → False := ar2_6_2192 k r0 r1 r2 r3 dom
  have c2193 : p50 → p46 → False := ar2_6_2193 k r0 r1 r2 r3 dom
  have c2198 : ¬p1 → p119 → ¬p115 → False := ar2_6_2198 k r0 r1 r2 r3 dom
  have c2205 : p108 → False := ar2_6_2205 k r0 r1 r2 r3 dom
  have c2206 : p93 → ¬p107 → False := ar2_6_2206 k r0 r1 r2 r3 dom
  have c2207 : ¬p322 → p45 → False := ar2_6_2207 k r0 r1 r2 r3 dom
  have c2208 : p59 → p45 → ¬p64 → False := ar2_6_2208 k r0 r1 r2 r3 dom
  have c2210 : p59 → ¬p65 → False := ar2_6_2210 k r0 r1 r2 r3 dom
  have c2211 : p41 → ¬p1 → False := ar2_6_2211 k r0 r1 r2 r3 dom
  have c2212 : p72 → False := ar2_6_2212 k r0 r1 r2 r3 dom
  have c2213 : p71 → ¬p1 → ¬p25 → False := ar2_6_2213 k r0 r1 r2 r3 dom
  have c2214 : p71 → ¬p1 → ¬p39 → False := ar2_6_2214 k r0 r1 r2 r3 dom
  have c2215 : ¬p47 → p115 → False := ar2_6_2215 k r0 r1 r2 r3 dom
  have c2217 : p115 → p48 → False := ar2_6_2217 k r0 r1 r2 r3 dom
  have c2218 : p53 → p46 → False := ar2_6_2218 k r0 r1 r2 r3 dom
  have c2219 : ¬p47 → p93 → False := ar2_6_2219 k r0 r1 r2 r3 dom
  have c2222 : p121 → ¬p1 → p48 → False := ar2_6_2222 k r0 r1 r2 r3 dom
  have c2223 : ¬p303 → p93 → False := ar2_6_2223 k r0 r1 r2 r3 dom
  have c2224 : p304 → ¬p1 → False := ar2_6_2224 k r0 r1 r2 r3 dom
  have c2225 : ¬p79 → p48 → False := ar2_6_2225 k r0 r1 r2 r3 dom
  have c2226 : p114 → ¬p1 → False := ar2_6_2226 k r0 r1 r2 r3 dom
  have c2228 : p93 → ¬p340 → False := ar2_6_2228 k r0 r1 r2 r3 dom
  have c2229 : p330 → p93 → False := ar2_6_2229 k r0 r1 r2 r3 dom
  have c2230 : p201 → False := ar2_6_2230 k r0 r1 r2 r3 dom
  have c2231 : ¬p1 → p48 → ¬p328 → False := ar2_6_2231 k r0 r1 r2 r3 dom
  have c2232 : p93 → ¬p239 → False := ar2_6_2232 k r0 r1 r2 r3 dom
  have c2233 : p58 → p93 → p103 → False := ar2_6_2233 k r0 r1 r2 r3 dom
  have c2234 : p103 → ¬p1 → p240 → False := ar2_6_2234 k r0 r1 r2 r3 dom
  have c2235 : p77 → False := ar2_6_2235 k r0 r1 r2 r3 dom
  have c2237 : p147 → ¬p1 → p240 → False := ar2_6_2237 k r0 r1 r2 r3 dom
  have c2239 : ¬p153 → p93 → False := ar2_6_2239 k r0 r1 r2 r3 dom
  have c2240 : p42 → ¬p1 → p48 → False := ar2_6_2240 k r0 r1 r2 r3 dom
  have c2241 : p58 → p147 → ¬p1 → False := ar2_6_2241 k r0 r1 r2 r3 dom
  have c2242 : p52 → False := ar2_6_2242 k r0 r1 r2 r3 dom
  have c2248 : p93 → ¬p51 → False := ar2_6_2248 k r0 r1 r2 r3 dom
  have c2251 : p57 → p115 → p53 → False := ar2_6_2251 k r0 r1 r2 r3 dom
  have c2252 : p115 → ¬p54 → False := ar2_6_2252 k r0 r1 r2 r3 dom
  have c2253 : p115 → p55 → p53 → False := ar2_6_2253 k r0 r1 r2 r3 dom
  have c2254 : p93 → ¬p54 → False := ar2_6_2254 k r0 r1 r2 r3 dom
  have c2255 : p55 → p93 → ¬p46 → ¬p115 → False := ar2_6_2255 k r0 r1 r2 r3 dom
  have c2256 : p57 → p93 → ¬p46 → ¬p115 → False := ar2_6_2256 k r0 r1 r2 r3 dom
  have c2258 : p103 → p42 → False := ar2_6_2258 k r0 r1 r2 r3 dom
  have c2260 : p314 → False := ar2_6_2260 k r0 r1 r2 r3 dom
  have c2261 : p316 → False := ar2_6_2261 k r0 r1 r2 r3 dom
  have c2264 : p175 → False := ar2_6_2264 k r0 r1 r2 r3 dom
  have c2265 : p115 → ¬p67 → ¬p1 → False := ar2_6_2265 k r0 r1 r2 r3 dom
  have c2266 : p102 → p46 → False := ar2_6_2266 k r0 r1 r2 r3 dom
  have c2267 : p109 → p46 → False := ar2_6_2267 k r0 r1 r2 r3 dom
  have c2268 : ¬p66 → ¬p1 → p63 → False := ar2_6_2268 k r0 r1 r2 r3 dom
  have c2269 : p59 → p93 → ¬p115 → False := ar2_6_2269 k r0 r1 r2 r3 dom
  have c2273 : p79 → p42 → ¬p1 → False := ar2_6_2273 k r0 r1 r2 r3 dom
  have c2274 : p161 → ¬p1 → False := ar2_6_2274 k r0 r1 r2 r3 dom
  have c2275 : p40 → ¬p1 → False := ar2_6_2275 k r0 r1 r2 r3 dom
  have c2276 : ¬p117 → p42 → ¬p46 → False := ar2_6_2276 k r0 r1 r2 r3 dom
  have c2278 : p81 → p42 → False := ar2_6_2278 k r0 r1 r2 r3 dom
  have c2279 : p71 → ¬p1 → ¬p15 → False := ar2_6_2279 k r0 r1 r2 r3 dom
  have c2282 : p79 → p115 → False := ar2_6_2282 k r0 r1 r2 r3 dom
  have c2283 : p71 → p37 → p45 → False := ar2_6_2283 k r0 r1 r2 r3 dom
  have c2285 : p203 → False := ar2_6_2285 k r0 r1 r2 r3 dom
  have c2288 : p79 → p121 → ¬p1 → False := ar2_6_2288 k r0 r1 r2 r3 dom
  have c2289 : p79 → ¬p328 → ¬p40 → False := ar2_6_2289 k r0 r1 r2 r3 dom
  have c2290 : p238 → False := ar2_6_2290 k r0 r1 r2 r3 dom
  have c2292 : p109 → p24 → False := ar2_6_2292 k r0 r1 r2 r3 dom
  have c2295 : p115 → ¬p51 → False := ar2_6_2295 k r0 r1 r2 r3 dom
  have c2296 : p45 → ¬p69 → False := ar2_6_2296 k r0 r1 r2 r3 dom
  have c2298 : p115 → ¬p132 → False := ar2_6_2298 k r0 r1 r2 r3 dom
  have c2300 : p115 → ¬p70 → False := ar2_6_2300 k r0 r1 r2 r3 dom
  have c2301 : ¬p44 → p46 → False := ar2_6_2301 k r0 r1 r2 r3 dom
  have c2302 : p93 → p196 → False := ar2_6_2302 k r0 r1 r2 r3 dom
  have c2303 : p205 → ¬p115 → False := ar2_6_2303 k r0 r1 r2 r3 dom
  have c2304 : p93 → p347 → ¬p115 → p207 → False := ar2_6_2304 k r0 r1 r2 r3 dom
  have c2305 : p93 → ¬p45 → ¬p115 → False := ar2_6_2305 k r0 r1 r2 r3 dom
  have c2306 : ¬p43 → p115 → False := ar2_6_2306 k r0 r1 r2 r3 dom
  have c2309 : ¬p42 → p93 → p347 → ¬p46 → ¬p115 → False := ar2_6_2309 k r0 r1 r2 r3 dom
  have c2310 : ¬p43 → p93 → False := ar2_6_2310 k r0 r1 r2 r3 dom
  have c2311 : ¬p42 → p185 → ¬p46 → False := ar2_6_2311 k r0 r1 r2 r3 dom
  have c2314 : p39 → ¬p15 → False := ar2_6_2314 k r0 r1 r2 r3 dom
  have c2315 : ¬p146 → p1 → False := ar2_6_2315 k r0 r1 r2 r3 dom
  have c2316 : p15 → p1 → False := ar2_6_2316 k r0 r1 r2 r3 dom
  have c2319 : ¬p14 → ¬p23 → False := ar2_6_2319 k r0 r1 r2 r3 dom
  have c2321 : p25 → p1 → False := ar2_6_2321 k r0 r1 r2 r3 dom
  have c2322 : p36 → False := ar2_6_2322 k r0 r1 r2 r3 dom
  have c2323 : p20 → p42 → False := ar2_6_2323 k r0 r1 r2 r3 dom
  have c2325 : p40 → p42 → False := ar2_6_2325 k r0 r1 r2 r3 dom
  have c2326 : p18 → False := ar2_6_2326 k r0 r1 r2 r3 dom
  have c2327 : p21 → False := ar2_6_2327 k r0 r1 r2 r3 dom
  have c2330 : p147 → p12 → False := ar2_6_2330 k r0 r1 r2 r3 dom
  have c2331 : ¬p133 → p1 → False := ar2_6_2331 k r0 r1 r2 r3 dom
  have c2333 : p115 → p1 → ¬p38 → False := ar2_6_2333 k r0 r1 r2 r3 dom
  have c2334 : p134 → False := ar2_6_2334 k r0 r1 r2 r3 dom
  have c2336 : p115 → ¬p153 → False := ar2_6_2336 k r0 r1 r2 r3 dom
  have c2338 : ¬p46 → ¬p115 → ¬p37 → False := ar2_6_2338 k r0 r1 r2 r3 dom
  have c2339 : ¬p38 → p119 → False := ar2_6_2339 k r0 r1 r2 r3 dom
  have c2349 : p40 → p348 → ¬p115 → False := ar2_6_2349 k r0 r1 r2 r3 dom
  have c2351 : p46 → p14 → False := ar2_6_2351 k r0 r1 r2 r3 dom
  have c2356 : p20 → ¬p40 → False := ar2_6_2356 k r0 r1 r2 r3 dom
  have c2357 : p93 → p1 → False := ar2_6_2357 k r0 r1 r2 r3 dom
  have c2359 : p45 → p1 → False := ar2_6_2359 k r0 r1 r2 r3 dom
  have c2360 : ¬b1023 → False := by
    intro h0
    have w0 : ¬b1029 := fun hh => c2179 hh
    exact c2176 w0 h0
  have c2361 : b1028 → False := by
    intro h0
    have w0 : ¬b1029 := fun hh => c2179 hh
    exact c2177 w0 h0
  have c2362 : ¬b441 → False := by
    intro h0
    have w0 : b1023 := Classical.byContradiction (fun hh => c2360 hh)
    exact c2155 w0 h0
  have c2363 : ¬b1022 → False := by
    intro h0
    have w0 : b1023 := Classical.byContradiction (fun hh => c2360 hh)
    exact c2156 w0 h0
  have c2364 : ¬b597 → False := by
    intro h0
    have w0 : b1022 := Classical.byContradiction (fun hh => c2363 hh)
    exact c2152 w0 h0
  have c2365 : ¬b1021 → False := by
    intro h0
    have w0 : b1022 := Classical.byContradiction (fun hh => c2363 hh)
    exact c2153 w0 h0
  have c2366 : ¬b720 → False := by
    intro h0
    have w0 : b1021 := Classical.byContradiction (fun hh => c2365 hh)
    exact c2149 w0 h0
  have c2367 : ¬b1020 → False := by
    intro h0
    have w0 : b1021 := Classical.byContradiction (fun hh => c2365 hh)
    exact c2150 w0 h0
  have c2369 : ¬b1019 → False := by
    intro h0
    have w0 : b1020 := Classical.byContradiction (fun hh => c2367 hh)
    exact c2147 w0 h0
  have c2370 : ¬b944 → False := by
    intro h0
    have w0 : b1019 := Classical.byContradiction (fun hh => c2369 hh)
    exact c2143 w0 h0
  have c2371 : ¬b1018 → False := by
    intro h0
    have w0 : b1019 := Classical.byContradiction (fun hh => c2369 hh)
    exact c2144 w0 h0
  have c2372 : b405 → False := by
    intro h0
    have w0 : ¬p72 := fun hh => c2212 hh
    exact c183 h0 w0
  have c2373 : b417 → False := by
    intro h0
    have w0 : ¬p77 := fun hh => c2235 hh
    exact c222 h0 w0
  have c2374 : b895 → False := by
    intro h0
    have w0 : ¬p316 := fun hh => c2261 hh
    exact c1750 h0 w0
  have c2375 : b896 → False := by
    intro h0
    have w0 : ¬b895 := fun hh => c2374 hh
    have w1 : ¬p314 := fun hh => c2260 hh
    exact c1756 w1 w0 h0
  have c2376 : b617 → False := by
    intro h0
    have w0 : ¬p175 := fun hh => c2264 hh
    exact c866 h0 w0
  have c2377 : b618 → False := by
    intro h0
    have w0 : ¬b617 := fun hh => c2376 hh
    exact c869 h0 w0
  have c2378 : b755 → False := by
    intro h0
    have w0 : ¬p238 := fun hh => c2290 hh
    exact c1301 h0 w0
  have c2379 : b930 → False := by
    intro h0
    have w0 : ¬b755 := fun hh => c2378 hh
    exact c1865 h0 w0
  have c2388 : b497 → False := by
    intro h0
    have w0 : ¬p134 := fun hh => c2334 hh
    exact c479 h0 w0
  have c2389 : b567 → False := by
    intro h0
    have w0 : ¬p134 := fun hh => c2334 hh
    exact c706 h0 w0
  have c2398 : b387 → p185 → p45 → p43 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬p42 := fun hh => c125 hh h3 h0
    have w1 : b386 := Classical.byContradiction (fun hh => c127 w0 hh h0)
    have w2 : p46 := Classical.byContradiction (fun hh => c2311 w0 h1 hh)
    have w3 : ¬p44 := fun hh => c123 w1 hh h2
    exact c2301 w3 w2
  have c2399 : p147 → b757 → ¬p1 → False := by
    intro h0 h1 h2
    have w0 : ¬p240 := fun hh => c2237 h0 h2 hh
    have w1 : ¬p58 := fun hh => c2241 hh h0 h2
    have w2 : b756 := Classical.byContradiction (fun hh => c1309 w0 hh h1)
    exact c1304 w2 w1
  have c2400 : b396 → p115 → False := by
    intro h0 h1
    have w0 : p54 := Classical.byContradiction (fun hh => c2252 h1 hh)
    have w1 : p53 := Classical.byContradiction (fun hh => c153 h0 hh)
    have w2 : b395 := Classical.byContradiction (fun hh => c154 h0 hh)
    have w3 : ¬p57 := fun hh => c2251 hh h1 w1
    have w4 : ¬p55 := fun hh => c2253 h1 hh w1
    have w5 : b394 := Classical.byContradiction (fun hh => c152 w2 w0 hh)
    have w6 : ¬b393 := fun hh => c143 hh w3
    exact c149 w4 w6 w5
  have c2401 : ¬p71 → b433 → False := by
    intro h0 h1
    have w0 : ¬b416 := fun hh => c219 hh h0
    have w1 : ¬b432 := fun hh => c270 hh h0
    exact c275 h1 w0 w1
  have c2402 : b433 → p45 → ¬b421 → False := by
    intro h0 h1 h2
    have w0 : ¬b405 := fun hh => c2372 hh
    have w1 : ¬b417 := fun hh => c2373 hh
    have w2 : ¬p1 := fun hh => c2359 h1 hh
    have w3 : p71 := Classical.byContradiction (fun hh => c2401 hh h0)
    have w4 : p25 := Classical.byContradiction (fun hh => c2213 w3 w2 hh)
    have w5 : p15 := Classical.byContradiction (fun hh => c2279 w3 w2 hh)
    have w6 : ¬p37 := fun hh => c2283 w3 hh h1
    have w7 : ¬b411 := fun hh => c204 w4 w0 hh
    have w8 : ¬b423 := fun hh => c242 w4 h2 hh
    have w9 : ¬b419 := fun hh => c229 w5 w1 hh
    have w10 : ¬b414 := fun hh => c213 hh w6
    have w11 : ¬b429 := fun hh => c261 hh w6
    have w12 : ¬b412 := fun hh => c208 hh w7
    have w13 : ¬b424 := fun hh => c246 hh w8
    have w14 : ¬b420 := fun hh => c233 hh w9
    have w15 : ¬b415 := fun hh => c218 hh w12 w10
    have w16 : ¬b425 := fun hh => c249 hh w13
    have w17 : ¬b416 := fun hh => c220 hh w15
    have w18 : ¬b430 := fun hh => c266 hh w16 w11
    have w19 : b432 := Classical.byContradiction (fun hh => c275 h0 w17 hh)
    have w20 : ¬b431 := fun hh => c269 hh w14 w18
    exact c271 w19 w20
  have c2403 : p45 → p115 → False := by
    intro h0 h1
    have w0 : ¬b1028 := fun hh => c2361 hh
    have w1 : ¬p52 := fun hh => c2242 hh
    have w2 : p61 := Classical.byContradiction (fun hh => c2182 hh)
    have w3 : b441 := Classical.byContradiction (fun hh => c2362 hh)
    have w4 : ¬b396 := fun hh => c2400 hh h1
    have w5 : p51 := Classical.byContradiction (fun hh => c2295 h1 hh)
    have w6 : ¬b390 := fun hh => c136 hh w5 w1
    have w7 : ¬b391 := fun hh => c138 hh w6
    have w8 : ¬b392 := fun hh => c141 hh w7
    have w9 : p70 := Classical.byContradiction (fun hh => c2300 h1 hh)
    have w10 : ¬b403 := fun hh => c178 hh w9
    have w11 : ¬b404 := fun hh => c181 hh w10
    have w12 : ¬p48 := fun hh => c2217 h1 hh
    have w13 : p47 := Classical.byContradiction (fun hh => c2215 hh h1)
    have w14 : ¬b388 := fun hh => c130 hh w13 w12
    have w15 : ¬b389 := fun hh => c132 hh w14
    have w16 : ¬p79 := fun hh => c2282 hh h1
    have w17 : ¬b421 := fun hh => c235 hh w16
    have w18 : p43 := Classical.byContradiction (fun hh => c2306 hh h1)
    have w19 : ¬b1025 := fun hh => c2172 h1 hh w0
    have w20 : ¬b398 := fun hh => c160 h0 w2 hh
    have w21 : p185 := Classical.byContradiction (fun hh => c2161 h0 hh w19)
    have w22 : ¬p1 := fun hh => c2359 h0 hh
    have w23 : b440 := Classical.byContradiction (fun hh => c300 w22 hh w3)
    have w24 : ¬p41 := fun hh => c2211 hh w22
    have w25 : b439 := Classical.byContradiction (fun hh => c296 w23 w24 hh)
    have w26 : ¬b387 := fun hh => c2398 hh w21 h0 w18
    have w27 : b438 := Classical.byContradiction (fun hh => c293 w25 w26 hh)
    have w28 : b437 := Classical.byContradiction (fun hh => c290 w27 w15 hh)
    have w29 : b436 := Classical.byContradiction (fun hh => c287 w28 w8 hh)
    have w30 : b435 := Classical.byContradiction (fun hh => c284 w29 w4 hh)
    have w31 : ¬b433 := fun hh => c2402 hh h0 w17
    have w32 : ¬b434 := fun hh => c278 hh w11 w31
    have w33 : b402 := Classical.byContradiction (fun hh => c281 w30 hh w32)
    have w34 : p59 := Classical.byContradiction (fun hh => c174 w33 hh)
    have w35 : b401 := Classical.byContradiction (fun hh => c175 w33 hh)
    have w36 : p65 := Classical.byContradiction (fun hh => c2210 w34 hh)
    have w37 : p64 := Classical.byContradiction (fun hh => c2208 w34 h0 hh)
    have w38 : ¬p60 := fun hh => c171 hh w20 w35
    have w39 : ¬b400 := fun hh => c167 w37 w36 hh
    exact c173 w38 w39 w35
  have c2404 : ¬p1 → ¬b434 → p115 → False := by
    intro h0 h1 h2
    have w0 : ¬p52 := fun hh => c2242 hh
    have w1 : ¬b1028 := fun hh => c2361 hh
    have w2 : p62 := Classical.byContradiction (fun hh => c2192 hh)
    have w3 : b441 := Classical.byContradiction (fun hh => c2362 hh)
    have w4 : ¬p45 := fun hh => c2403 hh h2
    have w5 : ¬b1025 := fun hh => c2172 h2 hh w1
    have w6 : ¬b1024 := fun hh => c2163 w4 hh w5
    have w7 : p63 := Classical.byContradiction (fun hh => c2158 w6 hh)
    have w8 : ¬b397 := fun hh => c158 hh w2 w7
    have w9 : ¬b398 := fun hh => c162 w4 w8 hh
    have w10 : p43 := Classical.byContradiction (fun hh => c2306 hh h2)
    have w11 : p42 := Classical.byContradiction (fun hh => c2159 w6 hh)
    have w12 : ¬b387 := fun hh => c125 w11 w10 hh
    have w13 : ¬b396 := fun hh => c2400 hh h2
    have w14 : p51 := Classical.byContradiction (fun hh => c2295 h2 hh)
    have w15 : ¬b390 := fun hh => c136 hh w14 w0
    have w16 : ¬b391 := fun hh => c138 hh w15
    have w17 : ¬b392 := fun hh => c141 hh w16
    have w18 : ¬p48 := fun hh => c2217 h2 hh
    have w19 : p47 := Classical.byContradiction (fun hh => c2215 hh h2)
    have w20 : ¬b388 := fun hh => c130 hh w19 w18
    have w21 : ¬b389 := fun hh => c132 hh w20
    have w22 : b440 := Classical.byContradiction (fun hh => c300 h0 hh w3)
    have w23 : ¬p41 := fun hh => c2211 hh h0
    have w24 : p67 := Classical.byContradiction (fun hh => c2265 h2 hh h0)
    have w25 : p66 := Classical.byContradiction (fun hh => c2268 hh h0 w7)
    have w26 : b439 := Classical.byContradiction (fun hh => c296 w22 w23 hh)
    have w27 : ¬b399 := fun hh => c165 hh w25 w24
    have w28 : b438 := Classical.byContradiction (fun hh => c293 w26 w12 hh)
    have w29 : b437 := Classical.byContradiction (fun hh => c290 w28 w21 hh)
    have w30 : b436 := Classical.byContradiction (fun hh => c287 w29 w17 hh)
    have w31 : b435 := Classical.byContradiction (fun hh => c284 w30 w13 hh)
    have w32 : b402 := Classical.byContradiction (fun hh => c281 w31 hh h1)
    have w33 : p59 := Classical.byContradiction (fun hh => c174 w32 hh)
    have w34 : b401 := Classical.byContradiction (fun hh => c175 w32 hh)
    have w35 : p65 := Classical.byContradiction (fun hh => c2210 w33 hh)
    have w36 : ¬p60 := fun hh => c171 hh w9 w34
    have w37 : b400 := Classical.byContradiction (fun hh => c173 w36 hh w34)
    have w38 : p64 := Classical.byContradiction (fun hh => c169 hh w27 w37)
    exact c167 w38 w35 w37
  have c2405 : p1 → p115 → False := by
    intro h0 h1
    have w0 : ¬p36 := fun hh => c2322 hh
    have w1 : ¬b1028 := fun hh => c2361 hh
    have w2 : b597 := Classical.byContradiction (fun hh => c2364 hh)
    have w3 : b441 := Classical.byContradiction (fun hh => c2362 hh)
    have w4 : ¬b497 := fun hh => c2388 hh
    have w5 : ¬b567 := fun hh => c2389 hh
    have w6 : p13 := Classical.byContradiction (fun hh => c2188 hh)
    have w7 : ¬p18 := fun hh => c2326 hh
    have w8 : ¬p21 := fun hh => c2327 hh
    have w9 : ¬b1025 := fun hh => c2172 h1 hh w1
    have w10 : ¬p45 := fun hh => c2403 hh h1
    have w11 : ¬b1024 := fun hh => c2163 w10 hh w9
    have w12 : p42 := Classical.byContradiction (fun hh => c2159 w11 hh)
    have w13 : ¬p40 := fun hh => c2325 hh w12
    have w14 : b596 := Classical.byContradiction (fun hh => c804 w13 hh w2)
    have w15 : ¬p20 := fun hh => c2323 hh w12
    have w16 : b376 := Classical.byContradiction (fun hh => c92 hh w0 w15)
    have w17 : ¬p103 := fun hh => c2258 hh w12
    have w18 : ¬b493 := fun hh => c467 hh w17
    have w19 : ¬b476 := fun hh => c409 hh w17
    have w20 : ¬b472 := fun hh => c397 hh w17
    have w21 : p63 := Classical.byContradiction (fun hh => c2158 w11 hh)
    have w22 : p153 := Classical.byContradiction (fun hh => c2336 h1 hh)
    have w23 : ¬b548 := fun hh => c645 hh w22
    have w24 : ¬b549 := fun hh => c649 hh w23
    have w25 : p132 := Classical.byContradiction (fun hh => c2298 h1 hh)
    have w26 : ¬b494 := fun hh => c471 hh w25
    have w27 : ¬b495 := fun hh => c474 hh w26
    have w28 : ¬b385 := fun hh => c298 h0 hh w3
    have w29 : p146 := Classical.byContradiction (fun hh => c2315 hh h0)
    have w30 : ¬p15 := fun hh => c2316 hh h0
    have w31 : ¬p25 := fun hh => c2321 hh h0
    have w32 : p133 := Classical.byContradiction (fun hh => c2331 hh h0)
    have w33 : p38 := Classical.byContradiction (fun hh => c2333 h1 h0 hh)
    have w34 : ¬b384 := fun hh => c119 w28 hh
    have w35 : ¬b517 := fun hh => c545 hh w29
    have w36 : ¬b581 := fun hh => c754 hh w29
    have w37 : ¬p39 := fun hh => c2314 hh w30
    have w38 : b377 := Classical.byContradiction (fun hh => c95 w31 w16 hh)
    have w39 : ¬b503 := fun hh => c500 w32 w4 hh
    have w40 : ¬b553 := fun hh => c661 hh w32
    have w41 : ¬b570 := fun hh => c717 w32 w5 hh
    have w42 : ¬b367 := fun hh => c115 w34 hh
    have w43 : ¬b383 := fun hh => c116 w34 hh
    have w44 : ¬b518 := fun hh => c549 hh w35
    have w45 : ¬b582 := fun hh => c757 hh w36
    have w46 : b380 := Classical.byContradiction (fun hh => c105 hh w37 w13)
    have w47 : ¬b504 := fun hh => c504 hh w39
    have w48 : ¬b554 := fun hh => c665 hh w40
    have w49 : ¬b571 := fun hh => c721 hh w41
    have w50 : ¬b366 := fun hh => c63 w42 w6 hh
    have w51 : ¬b379 := fun hh => c112 w43 hh
    have w52 : ¬b382 := fun hh => c113 w43 hh
    have w53 : ¬b519 := fun hh => c552 hh w44
    have w54 : b381 := Classical.byContradiction (fun hh => c108 hh w33 w46)
    have w55 : ¬p37 := fun hh => c111 w52 hh w54
    have w56 : ¬b556 := fun hh => c671 hh w55
    have w57 : p24 := Classical.byContradiction (fun hh => c2189 w55 hh)
    have w58 : ¬p109 := fun hh => c2292 hh w57
    have w59 : b378 := Classical.byContradiction (fun hh => c99 hh w57 w38)
    have w60 : ¬b480 := fun hh => c422 hh w58
    have w61 : ¬p23 := fun hh => c102 w51 hh w59
    have w62 : ¬b516 := fun hh => c542 hh w61
    have w63 : ¬b560 := fun hh => c683 hh w61
    have w64 : ¬b580 := fun hh => c750 hh w61
    have w65 : p14 := Classical.byContradiction (fun hh => c2319 hh w61)
    have w66 : ¬b520 := fun hh => c556 hh w62 w53
    have w67 : ¬b561 := fun hh => c688 hh w56 w63
    have w68 : ¬b583 := fun hh => c761 hh w64 w45
    have w69 : ¬b365 := fun hh => c60 w50 w65 hh
    have w70 : ¬p46 := fun hh => c2351 hh w65
    have w71 : ¬b521 := fun hh => c559 hh w47 w66
    have w72 : ¬b562 := fun hh => c691 hh w48 w67
    have w73 : ¬b584 := fun hh => c764 hh w49 w68
    have w74 : ¬b364 := fun hh => c56 w30 hh w69
    have w75 : ¬b468 := fun hh => c385 hh w70
    have w76 : p117 := Classical.byContradiction (fun hh => c2276 hh w12 w70)
    have w77 : ¬b523 := fun hh => c564 h0 w71 hh
    have w78 : ¬b563 := fun hh => c693 h0 w72 hh
    have w79 : ¬b585 := fun hh => c766 hh w73
    have w80 : ¬b363 := fun hh => c52 w7 hh w74
    have w81 : ¬b469 := fun hh => c389 hh w75
    have w82 : ¬b481 := fun hh => c427 hh w21 w76
    have w83 : ¬b586 := fun hh => c770 hh w78 w79
    have w84 : ¬b362 := fun hh => c49 w80 w15 hh
    have w85 : b595 := Classical.byContradiction (fun hh => c800 w14 w81 hh)
    have w86 : ¬b482 := fun hh => c431 w10 w82 hh
    have w87 : p12 := Classical.byContradiction (fun hh => c45 w8 hh w84)
    have w88 : b594 := Classical.byContradiction (fun hh => c797 w85 w20 hh)
    have w89 : ¬b485 := fun hh => c440 h1 w86 hh
    have w90 : ¬p147 := fun hh => c2330 hh w87
    have w91 : b593 := Classical.byContradiction (fun hh => c794 w88 w19 hh)
    have w92 : ¬b486 := fun hh => c444 hh w89
    have w93 : ¬b536 := fun hh => c606 hh w90
    have w94 : ¬b550 := fun hh => c654 w90 w24 hh
    have w95 : b592 := Classical.byContradiction (fun hh => c791 w91 w60 hh)
    have w96 : ¬b587 := fun hh => c773 hh w94 w83
    have w97 : b591 := Classical.byContradiction (fun hh => c788 w95 w92 hh)
    have w98 : ¬b588 := fun hh => c776 hh w93 w96
    have w99 : b590 := Classical.byContradiction (fun hh => c785 w97 w18 hh)
    have w100 : ¬b589 := fun hh => c779 hh w77 w98
    exact c782 w99 w27 w100
  have c2406 : p115 → False := by
    intro h0
    have w0 : ¬b1028 := fun hh => c2361 hh
    have w1 : ¬b405 := fun hh => c2372 hh
    have w2 : ¬b417 := fun hh => c2373 hh
    have w3 : ¬b1025 := fun hh => c2172 h0 hh w0
    have w4 : ¬p79 := fun hh => c2282 hh h0
    have w5 : p70 := Classical.byContradiction (fun hh => c2300 h0 hh)
    have w6 : ¬b421 := fun hh => c235 hh w4
    have w7 : ¬b403 := fun hh => c178 hh w5
    have w8 : ¬b404 := fun hh => c181 hh w7
    have w9 : ¬p45 := fun hh => c2403 hh h0
    have w10 : ¬b1024 := fun hh => c2163 w9 hh w3
    have w11 : p42 := Classical.byContradiction (fun hh => c2159 w10 hh)
    have w12 : ¬p81 := fun hh => c2278 hh w11
    have w13 : ¬b426 := fun hh => c251 hh w12
    have w14 : ¬p1 := fun hh => c2405 hh h0
    have w15 : b434 := Classical.byContradiction (fun hh => c2404 w14 hh h0)
    have w16 : b433 := Classical.byContradiction (fun hh => c278 w15 w8 hh)
    have w17 : p71 := Classical.byContradiction (fun hh => c2401 hh w16)
    have w18 : p25 := Classical.byContradiction (fun hh => c2213 w17 w14 hh)
    have w19 : p39 := Classical.byContradiction (fun hh => c2214 w17 w14 hh)
    have w20 : p15 := Classical.byContradiction (fun hh => c2279 w17 w14 hh)
    have w21 : ¬b411 := fun hh => c204 w18 w1 hh
    have w22 : ¬b423 := fun hh => c242 w18 w6 hh
    have w23 : ¬b413 := fun hh => c211 hh w19
    have w24 : ¬b428 := fun hh => c258 w19 w13 hh
    have w25 : ¬b419 := fun hh => c229 w20 w2 hh
    have w26 : ¬b412 := fun hh => c208 hh w21
    have w27 : ¬b424 := fun hh => c246 hh w22
    have w28 : ¬b414 := fun hh => c214 hh w23
    have w29 : ¬b429 := fun hh => c262 hh w24
    have w30 : ¬b420 := fun hh => c233 hh w25
    have w31 : ¬b415 := fun hh => c218 hh w26 w28
    have w32 : ¬b425 := fun hh => c249 hh w27
    have w33 : ¬b416 := fun hh => c220 hh w31
    have w34 : ¬b430 := fun hh => c266 hh w32 w29
    have w35 : b432 := Classical.byContradiction (fun hh => c275 w16 w33 hh)
    have w36 : ¬b431 := fun hh => c269 hh w30 w34
    exact c271 w35 w36
  have c2407 : b1027 → False := by
    intro h0
    have w0 : ¬p115 := fun hh => c2406 hh
    have w1 : ¬b1028 := fun hh => c2361 hh
    exact c2174 w0 h0 w1
  have c2410 : p205 → False := by
    intro h0
    have w0 : ¬p115 := fun hh => c2406 hh
    exact c2303 h0 w0
  have c2411 : b673 → False := by
    intro h0
    have w0 : ¬p205 := fun hh => c2410 hh
    exact c1043 h0 w0
  have c2412 : b674 → False := by
    intro h0
    have w0 : ¬b673 := fun hh => c2411 hh
    have w1 : ¬p203 := fun hh => c2285 hh
    exact c1049 w1 w0 h0
  have c2413 : b675 → False := by
    intro h0
    have w0 : ¬b674 := fun hh => c2412 hh
    exact c1051 h0 w0
  have c2414 : b1003 → p93 → False := by
    intro h0 h1
    have w0 : ¬p201 := fun hh => c2230 hh
    have w1 : ¬p330 := fun hh => c2229 hh h1
    have w2 : ¬b1000 := fun hh => c2081 hh w1
    have w3 : ¬b1001 := fun hh => c2085 hh w2
    have w4 : ¬b1002 := fun hh => c2089 hh w0 w3
    have w5 : p340 := Classical.byContradiction (fun hh => c2228 h1 hh)
    have w6 : ¬b997 := fun hh => c2072 hh w5
    have w7 : ¬b998 := fun hh => c2076 hh w6
    have w8 : p338 := Classical.byContradiction (fun hh => c2093 hh w4 h0)
    exact c2091 w8 w7 h0
  have c2415 : p103 → b757 → ¬p1 → False := by
    intro h0 h1 h2
    have w0 : ¬p115 := fun hh => c2406 hh
    have w1 : ¬b1027 := fun hh => c2407 hh
    have w2 : ¬p119 := fun hh => c2198 h2 hh w0
    have w3 : b1026 := Classical.byContradiction (fun hh => c2165 hh w2)
    have w4 : p93 := Classical.byContradiction (fun hh => c2170 hh w3 w1)
    have w5 : ¬p240 := fun hh => c2234 h0 h2 hh
    have w6 : ¬p58 := fun hh => c2233 hh w4 h0
    have w7 : b756 := Classical.byContradiction (fun hh => c1309 w5 hh h1)
    exact c1304 w7 w6
  have c2416 : ¬p1 → b434 → False := by
    intro h0 h1
    have w0 : b1018 := Classical.byContradiction (fun hh => c2371 hh)
    have w1 : b597 := Classical.byContradiction (fun hh => c2364 hh)
    have w2 : ¬b1027 := fun hh => c2407 hh
    have w3 : ¬p108 := fun hh => c2205 hh
    have w4 : ¬p115 := fun hh => c2406 hh
    have w5 : ¬b585 := fun hh => c765 hh h0
    have w6 : ¬b996 := fun hh => c2069 hh h0
    have w7 : ¬p80 := fun hh => c2187 h0 hh
    have w8 : ¬p41 := fun hh => c2211 hh h0
    have w9 : ¬p304 := fun hh => c2224 hh h0
    have w10 : ¬p114 := fun hh => c2226 hh h0
    have w11 : ¬p40 := fun hh => c2275 hh h0
    have w12 : ¬p119 := fun hh => c2198 h0 hh w4
    have w13 : b1017 := Classical.byContradiction (fun hh => c2142 w7 hh w0)
    have w14 : ¬b522 := fun hh => c561 hh w8
    have w15 : ¬b874 := fun hh => c1684 hh w10
    have w16 : b596 := Classical.byContradiction (fun hh => c804 w11 hh w1)
    have w17 : ¬b976 := fun hh => c2008 hh w11
    have w18 : b1026 := Classical.byContradiction (fun hh => c2165 hh w12)
    have w19 : ¬b523 := fun hh => c566 h0 w14 hh
    have w20 : ¬b875 := fun hh => c1689 w9 w15 hh
    have w21 : p93 := Classical.byContradiction (fun hh => c2170 hh w18 w2)
    have w22 : p107 := Classical.byContradiction (fun hh => c2206 w21 hh)
    have w23 : p303 := Classical.byContradiction (fun hh => c2223 hh w21)
    have w24 : p239 := Classical.byContradiction (fun hh => c2232 w21 hh)
    have w25 : p153 := Classical.byContradiction (fun hh => c2239 hh w21)
    have w26 : ¬p59 := fun hh => c2269 hh w21 w4
    have w27 : p45 := Classical.byContradiction (fun hh => c2305 w21 hh w4)
    have w28 : ¬b473 := fun hh => c402 hh w22 w3
    have w29 : ¬b876 := fun hh => c1692 hh w23 w20
    have w30 : ¬b548 := fun hh => c645 hh w25
    have w31 : ¬b648 := fun hh => c963 hh w26
    have w32 : ¬b761 := fun hh => c1319 hh w26
    have w33 : p131 := Classical.byContradiction (fun hh => c2180 w27 hh)
    have w34 : p69 := Classical.byContradiction (fun hh => c2296 w27 hh)
    have w35 : ¬b474 := fun hh => c404 hh w28
    have w36 : ¬b877 := fun hh => c1694 hh w29
    have w37 : ¬b549 := fun hh => c649 hh w30
    have w38 : b1016 := Classical.byContradiction (fun hh => c2138 w13 w31 hh)
    have w39 : ¬b494 := fun hh => c470 hh w33
    have w40 : ¬b403 := fun hh => c177 hh w34
    have w41 : ¬b475 := fun hh => c407 hh w35
    have w42 : ¬b495 := fun hh => c474 hh w39
    have w43 : ¬b404 := fun hh => c181 hh w40
    have w44 : ¬b649 := fun hh => c967 hh w40
    have w45 : ¬b476 := fun hh => c410 hh w41
    have w46 : b433 := Classical.byContradiction (fun hh => c278 h1 w43 hh)
    have w47 : ¬b650 := fun hh => c970 hh w44
    have w48 : p71 := Classical.byContradiction (fun hh => c2401 hh w46)
    have w49 : b421 := Classical.byContradiction (fun hh => c2402 w46 w27 hh)
    have w50 : ¬b651 := fun hh => c973 hh w47
    have w51 : ¬p37 := fun hh => c2283 w48 hh w27
    have w52 : p79 := Classical.byContradiction (fun hh => c235 w49 hh)
    have w53 : p24 := Classical.byContradiction (fun hh => c2189 w51 hh)
    have w54 : p46 := Classical.byContradiction (fun hh => c2338 hh w4 w51)
    have w55 : ¬p42 := fun hh => c2273 w52 hh h0
    have w56 : ¬p121 := fun hh => c2288 w52 hh h0
    have w57 : p328 := Classical.byContradiction (fun hh => c2289 w52 hh w11)
    have w58 : ¬p109 := fun hh => c2292 hh w53
    have w59 : p44 := Classical.byContradiction (fun hh => c2301 hh w54)
    have w60 : ¬b469 := fun hh => c388 hh w55
    have w61 : ¬b486 := fun hh => c443 hh w55
    have w62 : ¬b492 := fun hh => c464 hh w56
    have w63 : ¬b656 := fun hh => c989 hh w56
    have w64 : ¬b872 := fun hh => c1677 hh w56
    have w65 : ¬b480 := fun hh => c422 hh w58
    have w66 : ¬b659 := fun hh => c998 hh w58
    have w67 : ¬b386 := fun hh => c123 hh w59 w27
    have w68 : b595 := Classical.byContradiction (fun hh => c800 w16 w60 hh)
    have w69 : ¬b493 := fun hh => c468 hh w62
    have w70 : ¬b873 := fun hh => c1681 hh w64
    have w71 : ¬b387 := fun hh => c127 w55 w67 hh
    have w72 : ¬b986 := fun hh => c2040 hh w70 w36
    have w73 : ¬b563 := fun hh => c695 h0 w71 hh
    have w74 : ¬b987 := fun hh => c2044 w11 w72 hh
    have w75 : ¬b586 := fun hh => c770 hh w73 w5
    have w76 : ¬b1003 := fun hh => c2414 hh w21
    have w77 : ¬b1005 := fun hh => c2098 w57 w76 hh
    have w78 : ¬b1009 := fun hh => c2112 w52 w77 hh
    have w79 : ¬b1010 := fun hh => c2117 hh w6 w78
    have w80 : ¬b1011 := fun hh => c2120 hh w74 w79
    have w81 : ¬b1012 := fun hh => c2123 hh w66 w80
    have w82 : ¬b1013 := fun hh => c2126 hh w63 w81
    have w83 : ¬b1014 := fun hh => c2129 hh w17 w82
    have w84 : ¬b1015 := fun hh => c2132 hh w50 w83
    have w85 : b969 := Classical.byContradiction (fun hh => c2135 w38 hh w84)
    have w86 : b968 := Classical.byContradiction (fun hh => c1989 h0 hh w85)
    have w87 : b759 := Classical.byContradiction (fun hh => c1985 w86 w32 hh)
    have w88 : b758 := Classical.byContradiction (fun hh => c1314 w87 hh)
    have w89 : b757 := Classical.byContradiction (fun hh => c1312 w88 w24 hh)
    have w90 : ¬p147 := fun hh => c2399 hh w89 h0
    have w91 : ¬b550 := fun hh => c654 w90 w37 hh
    have w92 : ¬b587 := fun hh => c773 hh w91 w75
    have w93 : ¬p103 := fun hh => c2415 hh w89 h0
    have w94 : ¬b536 := fun hh => c606 hh w90
    have w95 : ¬b588 := fun hh => c776 hh w94 w92
    have w96 : ¬b472 := fun hh => c397 hh w93
    have w97 : ¬b589 := fun hh => c779 hh w19 w95
    have w98 : b594 := Classical.byContradiction (fun hh => c797 w68 w96 hh)
    have w99 : ¬b590 := fun hh => c782 hh w42 w97
    have w100 : b593 := Classical.byContradiction (fun hh => c794 w98 w45 hh)
    have w101 : ¬b591 := fun hh => c785 hh w69 w99
    have w102 : b592 := Classical.byContradiction (fun hh => c791 w100 w65 hh)
    exact c788 w102 w61 w101
  have c2417 : p1 → False := by
    intro h0
    have w0 : b441 := Classical.byContradiction (fun hh => c2362 hh)
    have w1 : ¬b1027 := fun hh => c2407 hh
    have w2 : ¬p36 := fun hh => c2322 hh
    have w3 : ¬p115 := fun hh => c2406 hh
    have w4 : ¬b385 := fun hh => c298 h0 hh w0
    have w5 : ¬p15 := fun hh => c2316 hh h0
    have w6 : ¬p25 := fun hh => c2321 hh h0
    have w7 : ¬p93 := fun hh => c2357 hh h0
    have w8 : ¬b384 := fun hh => c119 w4 hh
    have w9 : ¬p39 := fun hh => c2314 hh w5
    have w10 : ¬b1026 := fun hh => c2170 w7 hh w1
    have w11 : ¬b383 := fun hh => c116 w8 hh
    have w12 : p119 := Classical.byContradiction (fun hh => c2165 w10 hh)
    have w13 : p348 := Classical.byContradiction (fun hh => c2166 w10 hh)
    have w14 : ¬b379 := fun hh => c112 w11 hh
    have w15 : ¬b382 := fun hh => c113 w11 hh
    have w16 : p38 := Classical.byContradiction (fun hh => c2339 hh w12)
    have w17 : ¬p40 := fun hh => c2349 hh w13 w3
    have w18 : ¬p20 := fun hh => c2356 hh w17
    have w19 : b380 := Classical.byContradiction (fun hh => c105 hh w9 w17)
    have w20 : b376 := Classical.byContradiction (fun hh => c92 hh w2 w18)
    have w21 : b381 := Classical.byContradiction (fun hh => c108 hh w16 w19)
    have w22 : b377 := Classical.byContradiction (fun hh => c95 w6 w20 hh)
    have w23 : ¬p37 := fun hh => c111 w15 hh w21
    have w24 : p24 := Classical.byContradiction (fun hh => c2189 w23 hh)
    have w25 : p46 := Classical.byContradiction (fun hh => c2338 hh w3 w23)
    have w26 : b378 := Classical.byContradiction (fun hh => c99 hh w24 w22)
    have w27 : ¬p14 := fun hh => c2351 w25 hh
    have w28 : ¬p23 := fun hh => c102 w14 hh w26
    exact c2319 w27 w28
  have c2418 : ¬b440 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    have w1 : b441 := Classical.byContradiction (fun hh => c2362 hh)
    exact c300 w0 h0 w1
  have c2420 : b714 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c1170 h0 w0
  have c2422 : b870 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c1671 h0 w0
  have c2423 : b931 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    have w1 : ¬b930 := fun hh => c2379 hh
    exact c1870 w0 w1 h0
  have c2424 : b996 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2069 h0 w0
  have c2425 : p80 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2187 w0 h0
  have c2426 : p41 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2211 h0 w0
  have c2427 : p304 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2224 h0 w0
  have c2428 : p114 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2226 h0 w0
  have c2429 : p161 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2274 h0 w0
  have c2430 : p40 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2275 h0 w0
  have c2431 : p119 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    have w1 : ¬p115 := fun hh => c2406 hh
    exact c2198 w0 h0 w1
  have c2432 : b434 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c2417 hh
    exact c2416 w0 h0
  have c2433 : ¬b1017 → False := by
    intro h0
    have w0 : ¬p80 := fun hh => c2425 hh
    have w1 : b1018 := Classical.byContradiction (fun hh => c2371 hh)
    exact c2142 w0 h0 w1
  have c2434 : ¬b439 → False := by
    intro h0
    have w0 : ¬p41 := fun hh => c2426 hh
    have w1 : b440 := Classical.byContradiction (fun hh => c2418 hh)
    exact c296 w1 w0 h0
  have c2437 : b874 → False := by
    intro h0
    have w0 : ¬p114 := fun hh => c2428 hh
    exact c1684 h0 w0
  have c2438 : ¬b719 → False := by
    intro h0
    have w0 : ¬p161 := fun hh => c2429 hh
    have w1 : b720 := Classical.byContradiction (fun hh => c2366 hh)
    exact c1191 w0 h0 w1
  have c2440 : b619 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c2430 hh
    have w1 : ¬b618 := fun hh => c2377 hh
    exact c874 w0 w1 h0
  have c2441 : ¬b943 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c2430 hh
    have w1 : b944 := Classical.byContradiction (fun hh => c2370 hh)
    exact c1910 w0 h0 w1
  have c2442 : b976 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c2430 hh
    exact c2008 h0 w0
  have c2445 : ¬b1026 → False := by
    intro h0
    have w0 : ¬p119 := fun hh => c2431 hh
    exact c2165 h0 w0
  have c2449 : b875 → False := by
    intro h0
    have w0 : ¬b874 := fun hh => c2437 hh
    have w1 : ¬p304 := fun hh => c2427 hh
    exact c1689 w1 w0 h0
  have c2450 : ¬b718 → False := by
    intro h0
    have w0 : b719 := Classical.byContradiction (fun hh => c2438 hh)
    have w1 : ¬b619 := fun hh => c2440 hh
    exact c1187 w0 w1 h0
  have c2453 : ¬p93 → False := by
    intro h0
    have w0 : b1026 := Classical.byContradiction (fun hh => c2445 hh)
    have w1 : ¬b1027 := fun hh => c2407 hh
    exact c2170 h0 w0 w1
  have c2456 : ¬p347 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    have w1 : ¬b1027 := fun hh => c2407 hh
    exact c2168 w0 h0 w1
  have c2457 : ¬p107 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2206 w0 h0
  have c2458 : ¬p47 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2219 h0 w0
  have c2460 : ¬p303 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2223 h0 w0
  have c2463 : ¬p239 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2232 w0 h0
  have c2464 : ¬p153 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2239 h0 w0
  have c2466 : ¬p51 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2248 w0 h0
  have c2467 : ¬p54 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2254 w0 h0
  have c2468 : p59 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    have w1 : ¬p115 := fun hh => c2406 hh
    exact c2269 h0 w0 w1
  have c2469 : p196 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2302 w0 h0
  have c2470 : ¬p45 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    have w1 : ¬p115 := fun hh => c2406 hh
    exact c2305 w0 h0 w1
  have c2471 : ¬p43 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2310 h0 w0
  have c2472 : b1003 → False := by
    intro h0
    have w0 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2414 h0 w0
  have c2474 : p207 → False := by
    intro h0
    have w0 : p347 := Classical.byContradiction (fun hh => c2456 hh)
    have w1 : ¬p115 := fun hh => c2406 hh
    have w2 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    exact c2304 w2 w0 w1 h0
  have c2475 : b473 → False := by
    intro h0
    have w0 : p107 := Classical.byContradiction (fun hh => c2457 hh)
    have w1 : ¬p108 := fun hh => c2205 hh
    exact c402 h0 w0 w1
  have c2476 : b876 → False := by
    intro h0
    have w0 : p303 := Classical.byContradiction (fun hh => c2460 hh)
    have w1 : ¬b875 := fun hh => c2449 hh
    exact c1692 h0 w0 w1
  have c2481 : b897 → False := by
    intro h0
    have w0 : p153 := Classical.byContradiction (fun hh => c2464 hh)
    have w1 : ¬b896 := fun hh => c2375 hh
    exact c1758 w0 w1 h0
  have c2482 : b390 → False := by
    intro h0
    have w0 : p51 := Classical.byContradiction (fun hh => c2466 hh)
    have w1 : ¬p52 := fun hh => c2242 hh
    exact c136 h0 w0 w1
  have c2483 : b402 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c2468 hh
    exact c174 h0 w0
  have c2484 : b648 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c2468 hh
    exact c963 h0 w0
  have c2485 : b761 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c2468 hh
    exact c1319 h0 w0
  have c2495 : ¬p322 → False := by
    intro h0
    have w0 : p45 := Classical.byContradiction (fun hh => c2470 hh)
    exact c2207 h0 w0
  have c2497 : ¬p69 → False := by
    intro h0
    have w0 : p45 := Classical.byContradiction (fun hh => c2470 hh)
    exact c2296 w0 h0
  have c2498 : b678 → False := by
    intro h0
    have w0 : ¬p207 := fun hh => c2474 hh
    exact c1060 h0 w0
  have c2499 : b474 → False := by
    intro h0
    have w0 : ¬b473 := fun hh => c2475 hh
    exact c404 h0 w0
  have c2500 : b877 → False := by
    intro h0
    have w0 : ¬b876 := fun hh => c2476 hh
    exact c1694 h0 w0
  have c2504 : b898 → False := by
    intro h0
    have w0 : ¬b897 := fun hh => c2481 hh
    exact c1762 h0 w0
  have c2505 : b391 → False := by
    intro h0
    have w0 : ¬b390 := fun hh => c2482 hh
    exact c138 h0 w0
  have c2506 : b435 → False := by
    intro h0
    have w0 : ¬b402 := fun hh => c2483 hh
    have w1 : ¬b434 := fun hh => c2432 hh
    exact c281 h0 w0 w1
  have c2507 : ¬b1016 → False := by
    intro h0
    have w0 : ¬b648 := fun hh => c2484 hh
    have w1 : b1017 := Classical.byContradiction (fun hh => c2433 hh)
    exact c2138 w1 w0 h0
  have c2510 : b905 → False := by
    intro h0
    have w0 : p322 := Classical.byContradiction (fun hh => c2495 hh)
    exact c1784 h0 w0
  have c2511 : b403 → False := by
    intro h0
    have w0 : p69 := Classical.byContradiction (fun hh => c2497 hh)
    exact c177 h0 w0
  have c2512 : b679 → False := by
    intro h0
    have w0 : ¬b678 := fun hh => c2498 hh
    have w1 : ¬b675 := fun hh => c2413 hh
    exact c1065 h0 w1 w0
  have c2513 : b475 → False := by
    intro h0
    have w0 : ¬b474 := fun hh => c2499 hh
    exact c407 h0 w0
  have c2515 : b899 → False := by
    intro h0
    have w0 : ¬b898 := fun hh => c2504 hh
    exact c1765 h0 w0
  have c2516 : b392 → False := by
    intro h0
    have w0 : ¬b391 := fun hh => c2505 hh
    exact c141 h0 w0
  have c2518 : b906 → False := by
    intro h0
    have w0 : ¬b905 := fun hh => c2510 hh
    exact c1787 h0 w0
  have c2519 : b649 → False := by
    intro h0
    have w0 : ¬b403 := fun hh => c2511 hh
    exact c967 h0 w0
  have c2520 : b680 → False := by
    intro h0
    have w0 : ¬b679 := fun hh => c2512 hh
    have w1 : ¬p196 := fun hh => c2469 hh
    exact c1069 w1 w0 h0
  have c2521 : b476 → False := by
    intro h0
    have w0 : ¬b475 := fun hh => c2513 hh
    exact c410 h0 w0
  have c2522 : b650 → False := by
    intro h0
    have w0 : ¬b649 := fun hh => c2519 hh
    exact c970 h0 w0
  have c2523 : b651 → False := by
    intro h0
    have w0 : ¬b650 := fun hh => c2522 hh
    exact c973 h0 w0
  have c2525 : p46 → b757 → False := by
    intro h0 h1
    have w0 : b943 := Classical.byContradiction (fun hh => c2441 hh)
    have w1 : p45 := Classical.byContradiction (fun hh => c2470 hh)
    have w2 : ¬b392 := fun hh => c2516 hh
    have w3 : ¬b476 := fun hh => c2521 hh
    have w4 : ¬b899 := fun hh => c2515 hh
    have w5 : ¬b870 := fun hh => c2422 hh
    have w6 : ¬b651 := fun hh => c2523 hh
    have w7 : ¬b648 := fun hh => c2484 hh
    have w8 : ¬p40 := fun hh => c2430 hh
    have w9 : ¬b877 := fun hh => c2500 hh
    have w10 : ¬p80 := fun hh => c2425 hh
    have w11 : ¬b714 := fun hh => c2420 hh
    have w12 : ¬b680 := fun hh => c2520 hh
    have w13 : ¬b906 := fun hh => c2518 hh
    have w14 : ¬b618 := fun hh => c2377 hh
    have w15 : b718 := Classical.byContradiction (fun hh => c2450 hh)
    have w16 : p47 := Classical.byContradiction (fun hh => c2458 hh)
    have w17 : ¬b931 := fun hh => c2423 hh
    have w18 : ¬p1 := fun hh => c2417 hh
    have w19 : ¬p103 := fun hh => c2415 hh h1 w18
    have w20 : ¬b832 := fun hh => c1548 hh w19
    have w21 : b942 := Classical.byContradiction (fun hh => c1906 w0 w20 hh)
    have w22 : ¬b837 := fun hh => c1566 hh w19
    have w23 : b941 := Classical.byContradiction (fun hh => c1903 w21 w22 hh)
    have w24 : ¬b873 := fun hh => c1680 hh w19
    have w25 : ¬b472 := fun hh => c397 hh w19
    have w26 : ¬p147 := fun hh => c2399 hh h1 w18
    have w27 : ¬b536 := fun hh => c606 hh w26
    have w28 : ¬b658 := fun hh => c995 hh h0
    have w29 : ¬p50 := fun hh => c2193 hh h0
    have w30 : ¬p53 := fun hh => c2218 hh h0
    have w31 : ¬p102 := fun hh => c2266 hh h0
    have w32 : ¬p109 := fun hh => c2267 hh h0
    have w33 : p44 := Classical.byContradiction (fun hh => c2301 hh h0)
    have w34 : ¬b659 := fun hh => c999 hh w28
    have w35 : ¬b843 := fun hh => c1587 hh w29
    have w36 : ¬b901 := fun hh => c1770 hh w29
    have w37 : ¬b396 := fun hh => c153 hh w30
    have w38 : ¬b655 := fun hh => c986 hh w30
    have w39 : ¬b468 := fun hh => c386 hh w31
    have w40 : ¬b480 := fun hh => c422 hh w32
    have w41 : ¬b386 := fun hh => c123 hh w33 w1
    have w42 : ¬b844 := fun hh => c1591 hh w35
    have w43 : ¬b902 := fun hh => c1774 hh w36
    have w44 : ¬b639 := fun hh => c934 hh w2 w37
    have w45 : ¬b656 := fun hh => c990 hh w38
    have w46 : ¬b469 := fun hh => c389 hh w39
    have w47 : ¬b695 := fun hh => c1114 hh w3 w40
    have w48 : b940 := Classical.byContradiction (fun hh => c1900 w23 w42 hh)
    have w49 : ¬b903 := fun hh => c1778 hh w4 w43
    have w50 : ¬b660 := fun hh => c1003 hh w45 w34
    have w51 : ¬b696 := fun hh => c1117 hh w25 w47
    have w52 : b939 := Classical.byContradiction (fun hh => c1897 w48 w5 hh)
    have w53 : ¬b904 := fun hh => c1782 w26 w49 hh
    have w54 : ¬b661 := fun hh => c1006 hh w6 w50
    have w55 : ¬b697 := fun hh => c1120 hh w46 w51
    have w56 : b938 := Classical.byContradiction (fun hh => c1894 w52 w24 hh)
    have w57 : ¬b662 := fun hh => c1009 hh w7 w54
    have w58 : ¬b698 := fun hh => c1124 w8 w55 hh
    have w59 : b937 := Classical.byContradiction (fun hh => c1891 w56 w9 hh)
    have w60 : ¬b663 := fun hh => c1013 w10 w57 hh
    have w61 : ¬b715 := fun hh => c1175 hh w58 w11
    have w62 : b936 := Classical.byContradiction (fun hh => c1888 w59 w53 hh)
    have w63 : ¬b716 := fun hh => c1178 hh w12 w61
    have w64 : b935 := Classical.byContradiction (fun hh => c1885 w62 w13 hh)
    have w65 : ¬b717 := fun hh => c1181 hh w60 w63
    have w66 : b934 := Classical.byContradiction (fun hh => c1882 w64 w14 hh)
    have w67 : b641 := Classical.byContradiction (fun hh => c1184 w15 hh w65)
    have w68 : b933 := Classical.byContradiction (fun hh => c1879 w66 w27 hh)
    have w69 : b640 := Classical.byContradiction (fun hh => c941 w18 hh w67)
    have w70 : b389 := Classical.byContradiction (fun hh => c937 w69 hh w44)
    have w71 : b388 := Classical.byContradiction (fun hh => c132 w70 hh)
    have w72 : p48 := Classical.byContradiction (fun hh => c130 w71 w16 hh)
    have w73 : ¬p42 := fun hh => c2240 hh w18 w72
    have w74 : ¬b911 := fun hh => c1804 hh w73
    have w75 : ¬b387 := fun hh => c127 w73 w41 hh
    have w76 : ¬b932 := fun hh => c1873 hh w74 w17
    have w77 : ¬b563 := fun hh => c695 w18 w75 hh
    exact c1876 w68 w77 w76
  have c2526 : ¬p46 → False := by
    intro h0
    have w0 : ¬p115 := fun hh => c2406 hh
    have w1 : p347 := Classical.byContradiction (fun hh => c2456 hh)
    have w2 : p93 := Classical.byContradiction (fun hh => c2453 hh)
    have w3 : p43 := Classical.byContradiction (fun hh => c2471 hh)
    have w4 : b439 := Classical.byContradiction (fun hh => c2434 hh)
    have w5 : p54 := Classical.byContradiction (fun hh => c2467 hh)
    have w6 : ¬b392 := fun hh => c2516 hh
    have w7 : ¬b435 := fun hh => c2506 hh
    have w8 : ¬b389 := fun hh => c131 hh h0
    have w9 : ¬p55 := fun hh => c2255 hh w2 h0 w0
    have w10 : ¬p57 := fun hh => c2256 hh w2 h0 w0
    have w11 : p42 := Classical.byContradiction (fun hh => c2309 hh w2 w1 h0 w0)
    have w12 : ¬b393 := fun hh => c143 hh w10
    have w13 : ¬b387 := fun hh => c125 w11 w3 hh
    have w14 : ¬b394 := fun hh => c149 w9 w12 hh
    have w15 : b438 := Classical.byContradiction (fun hh => c293 w4 w13 hh)
    have w16 : ¬b395 := fun hh => c152 hh w5 w14
    have w17 : b437 := Classical.byContradiction (fun hh => c290 w15 w8 hh)
    have w18 : ¬b396 := fun hh => c154 hh w16
    have w19 : b436 := Classical.byContradiction (fun hh => c287 w17 w6 hh)
    exact c284 w19 w18 w7
  have c2527 : b658 → False := by
    intro h0
    have w0 : p46 := Classical.byContradiction (fun hh => c2526 hh)
    exact c995 h0 w0
  have c2529 : p53 → False := by
    intro h0
    have w0 : p46 := Classical.byContradiction (fun hh => c2526 hh)
    exact c2218 h0 w0
  have c2532 : ¬p44 → False := by
    intro h0
    have w0 : p46 := Classical.byContradiction (fun hh => c2526 hh)
    exact c2301 h0 w0
  have c2535 : b757 → False := by
    intro h0
    have w0 : p46 := Classical.byContradiction (fun hh => c2526 hh)
    exact c2525 w0 h0
  have c2536 : b659 → False := by
    intro h0
    have w0 : ¬b658 := fun hh => c2527 hh
    exact c999 h0 w0
  have c2555 : b396 → False := by
    intro h0
    have w0 : ¬p53 := fun hh => c2529 hh
    exact c153 h0 w0
  have c2557 : b655 → False := by
    intro h0
    have w0 : ¬p53 := fun hh => c2529 hh
    exact c986 h0 w0
  have c2562 : b386 → False := by
    intro h0
    have w0 : p44 := Classical.byContradiction (fun hh => c2532 hh)
    have w1 : p45 := Classical.byContradiction (fun hh => c2470 hh)
    exact c123 h0 w0 w1
  have c2580 : b758 → False := by
    intro h0
    have w0 : ¬b757 := fun hh => c2535 hh
    have w1 : p239 := Classical.byContradiction (fun hh => c2463 hh)
    exact c1312 h0 w1 w0
  have c2594 : b436 → False := by
    intro h0
    have w0 : ¬b396 := fun hh => c2555 hh
    have w1 : ¬b435 := fun hh => c2506 hh
    exact c284 h0 w0 w1
  have c2595 : b656 → False := by
    intro h0
    have w0 : ¬b655 := fun hh => c2557 hh
    exact c990 h0 w0
  have c2602 : b759 → False := by
    intro h0
    have w0 : ¬b758 := fun hh => c2580 hh
    exact c1314 h0 w0
  have c2607 : b437 → False := by
    intro h0
    have w0 : ¬b436 := fun hh => c2594 hh
    have w1 : ¬b392 := fun hh => c2516 hh
    exact c287 h0 w1 w0
  have c2612 : b968 → False := by
    intro h0
    have w0 : ¬b759 := fun hh => c2602 hh
    have w1 : ¬b761 := fun hh => c2485 hh
    exact c1985 h0 w1 w0
  have c2616 : b969 → False := by
    intro h0
    have w0 : ¬b968 := fun hh => c2612 hh
    have w1 : ¬p1 := fun hh => c2417 hh
    exact c1989 w1 w0 h0
  have c2618 : ¬b1015 → False := by
    intro h0
    have w0 : ¬b969 := fun hh => c2616 hh
    have w1 : b1016 := Classical.byContradiction (fun hh => c2507 hh)
    exact c2135 w1 w0 h0
  have c2620 : ¬b1014 → False := by
    intro h0
    have w0 : b1015 := Classical.byContradiction (fun hh => c2618 hh)
    have w1 : ¬b651 := fun hh => c2523 hh
    exact c2132 w0 w1 h0
  have c2621 : ¬b1013 → False := by
    intro h0
    have w0 : b1014 := Classical.byContradiction (fun hh => c2620 hh)
    have w1 : ¬b976 := fun hh => c2442 hh
    exact c2129 w0 w1 h0
  have c2622 : ¬b1012 → False := by
    intro h0
    have w0 : b1013 := Classical.byContradiction (fun hh => c2621 hh)
    have w1 : ¬b656 := fun hh => c2595 hh
    exact c2126 w0 w1 h0
  have c2623 : ¬b1011 → False := by
    intro h0
    have w0 : b1012 := Classical.byContradiction (fun hh => c2622 hh)
    have w1 : ¬b659 := fun hh => c2536 hh
    exact c2123 w0 w1 h0
  have c2624 : p42 → False := by
    intro h0
    have w0 : p43 := Classical.byContradiction (fun hh => c2471 hh)
    have w1 : ¬p1 := fun hh => c2417 hh
    have w2 : b439 := Classical.byContradiction (fun hh => c2434 hh)
    have w3 : p47 := Classical.byContradiction (fun hh => c2458 hh)
    have w4 : ¬b437 := fun hh => c2607 hh
    have w5 : ¬b387 := fun hh => c125 h0 w0 hh
    have w6 : ¬p48 := fun hh => c2240 h0 w1 hh
    have w7 : b438 := Classical.byContradiction (fun hh => c293 w2 w5 hh)
    have w8 : ¬b388 := fun hh => c130 hh w3 w6
    have w9 : b389 := Classical.byContradiction (fun hh => c290 w7 hh w4)
    exact c132 w9 w8
  have c2629 : b387 → False := by
    intro h0
    have w0 : ¬p42 := fun hh => c2624 hh
    have w1 : ¬b386 := fun hh => c2562 hh
    exact c127 w0 w1 h0
  have c2633 : ¬b438 → False := by
    intro h0
    have w0 : ¬b387 := fun hh => c2629 hh
    have w1 : b439 := Classical.byContradiction (fun hh => c2434 hh)
    exact c293 w1 w0 h0
  have c2637 : ¬b389 → False := by
    intro h0
    have w0 : b438 := Classical.byContradiction (fun hh => c2633 hh)
    have w1 : ¬b437 := fun hh => c2607 hh
    exact c290 w0 h0 w1
  have c2639 : ¬b388 → False := by
    intro h0
    have w0 : b389 := Classical.byContradiction (fun hh => c2637 hh)
    exact c132 w0 h0
  have c2642 : ¬p48 → False := by
    intro h0
    have w0 : b388 := Classical.byContradiction (fun hh => c2639 hh)
    have w1 : p47 := Classical.byContradiction (fun hh => c2458 hh)
    exact c130 w0 w1 h0
  have c2644 : ¬p79 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c2642 hh)
    exact c2225 h0 w0
  have c2645 : ¬p328 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c2642 hh)
    have w1 : ¬p1 := fun hh => c2417 hh
    exact c2231 w1 w0 h0
  have c2646 : p121 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c2642 hh)
    have w1 : ¬p1 := fun hh => c2417 hh
    exact c2222 h0 w1 w0
  have c2651 : b1005 → False := by
    intro h0
    have w0 : p328 := Classical.byContradiction (fun hh => c2645 hh)
    have w1 : ¬b1003 := fun hh => c2472 hh
    exact c2098 w0 w1 h0
  have c2653 : b872 → False := by
    intro h0
    have w0 : ¬p121 := fun hh => c2646 hh
    exact c1677 h0 w0
  have c2656 : b1009 → False := by
    intro h0
    have w0 : ¬b1005 := fun hh => c2651 hh
    have w1 : p79 := Classical.byContradiction (fun hh => c2644 hh)
    exact c2112 w1 w0 h0
  have c2658 : b873 → False := by
    intro h0
    have w0 : ¬b872 := fun hh => c2653 hh
    exact c1681 h0 w0
  have c2661 : b1010 → False := by
    intro h0
    have w0 : ¬b1009 := fun hh => c2656 hh
    have w1 : ¬b996 := fun hh => c2424 hh
    exact c2117 h0 w1 w0
  have c2662 : b986 → False := by
    intro h0
    have w0 : ¬b873 := fun hh => c2658 hh
    have w1 : ¬b877 := fun hh => c2500 hh
    exact c2040 h0 w0 w1
  have c2664 : ¬b987 → False := by
    intro h0
    have w0 : ¬b1010 := fun hh => c2661 hh
    have w1 : b1011 := Classical.byContradiction (fun hh => c2623 hh)
    exact c2120 w1 h0 w0
  have c2665 : False := by
    have w0 : ¬b986 := fun hh => c2662 hh
    have w1 : b987 := Classical.byContradiction (fun hh => c2664 hh)
    have w2 : ¬p40 := fun hh => c2430 hh
    exact c2044 w2 w0 w1
  exact c2665

end DirectQ4_2
#print axioms DirectQ4_2.u2_6
