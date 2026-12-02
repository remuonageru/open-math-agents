import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_15
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y : Prop) : ((¬x) ∨ (y)) → x → ¬y → False := by tauto

private theorem gateRule1 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule2 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule3 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule4 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule5 (x y : Prop) : ¬((x) ∨ (¬y)) → x → False := by tauto

private theorem gateRule6 (x y : Prop) : ¬((x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule7 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule8 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule9 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule10 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule12 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule13 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule14 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule15 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule16 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule17 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule18 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule19 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule20 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule21 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule22 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule23 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule24 (x y : Prop) : ((¬x) ∨ (¬y)) → x → y → False := by tauto

private theorem gateRule25 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule26 (x y : Prop) : ((x) ∨ (¬y)) → ¬x → y → False := by tauto

private theorem gateRule27 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule28 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule29 (x y z : Prop) : ¬x → ¬z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule30 (x y : Prop) : ¬((¬x) ∧ (y)) → ¬x → y → False := by tauto

private theorem gateRule31 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule32 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto
private theorem ar15_0_256 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_0_257 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_0_258 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (3 * r2)) ≤ 5) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
private theorem ar15_0_259 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
private theorem ar15_0_260 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
theorem u15_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (¬(((2 * r1) + r2) ≤ 3)) else (((k + r1 + (-1 * r2)) ≤ 2) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (if (((2 * r2) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ 1)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + k + (-1 * r2)) ≤ -1))) else (((k + (-1 * r1)) ≤ -1) ∨ ((((2 * r2) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + r2 + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ 1)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1))))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)))))) else (((r0 + (3 * r2)) ≤ 5) ∨ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p2 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p3 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p4 : Prop := (((2 * r1) + r2) ≤ 3)
  let p5 : Prop := ((k + r1 + (-1 * r2)) ≤ 2)
  let p6 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p7 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p8 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p9 : Prop := (r0 ≤ 0)
  let p10 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p11 : Prop := (r2 ≤ 1)
  let p12 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p13 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1)
  let p14 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p15 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p16 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p17 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p19 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p20 : Prop := ((r1 + r2) ≥ 2)
  let p21 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p22 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p23 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p24 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p25 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p26 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p27 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p28 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p29 : Prop := (((2 * r2) + (-1 * r3)) ≤ -1)
  let p30 : Prop := (((2 * r1) + k + (-1 * r2)) ≤ 1)
  let p31 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p32 : Prop := ((k + (-1 * r1)) ≤ -1)
  let p33 : Prop := (((2 * r2) + (-1 * r3)) ≤ 1)
  let p34 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 1)
  let p35 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p36 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p37 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p38 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p39 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p40 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p41 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p42 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p43 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p44 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p45 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p46 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p47 : Prop := (r1 ≤ 1)
  let p48 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p49 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p50 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p51 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p52 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p53 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p54 : Prop := (r2 ≤ 2)
  let p55 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p56 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p57 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p58 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p59 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p60 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let b61 : Prop := ((p5) ∧ (¬p6))
  let b62 : Prop := ((p3) ∧ (¬p4) ∨ ¬(p3) ∧ (b61))
  let b63 : Prop := ((p2) ∧ (b62))
  let b64 : Prop := ((¬p7) ∨ (p8))
  let b65 : Prop := ((¬p12) ∨ (¬p13))
  let b66 : Prop := ((p11) ∨ (b65))
  let b67 : Prop := ((p10) ∧ (b66))
  let b68 : Prop := ((¬p20) ∧ (¬p21))
  let b69 : Prop := ((¬p19) ∧ (b68))
  let b70 : Prop := ((p18) ∧ (b69))
  let b71 : Prop := ((¬p19) ∧ (¬p25))
  let b72 : Prop := ((p24) ∧ (b71))
  let b73 : Prop := ((p18) ∧ (b72))
  let b74 : Prop := ((p23) ∧ (b73))
  let b75 : Prop := ((p22) ∨ (b74))
  let b76 : Prop := ((p17) ∧ (b70) ∨ ¬(p17) ∧ (b75))
  let b77 : Prop := ((¬p24) ∧ (¬p26))
  let b78 : Prop := ((p16) ∧ (b76) ∨ ¬(p16) ∧ (b77))
  let b79 : Prop := ((p15) ∧ (b78))
  let b80 : Prop := ((p14) ∧ (b79))
  let b81 : Prop := ((¬p20) ∧ (¬p31))
  let b82 : Prop := ((¬p30) ∧ (b81))
  let b83 : Prop := ((p18) ∧ (b82))
  let b84 : Prop := ((¬p30) ∧ (¬p35))
  let b85 : Prop := ((p34) ∧ (b84))
  let b86 : Prop := ((p18) ∧ (b85))
  let b87 : Prop := ((p33) ∧ (b86))
  let b88 : Prop := ((p32) ∨ (b87))
  let b89 : Prop := ((p29) ∧ (b83) ∨ ¬(p29) ∧ (b88))
  let b90 : Prop := ((¬p34) ∧ (¬p26))
  let b91 : Prop := ((p28) ∧ (b89) ∨ ¬(p28) ∧ (b90))
  let b92 : Prop := ((p27) ∧ (b91))
  let b93 : Prop := ((b80) ∨ (b92))
  let b94 : Prop := ((b67) ∨ (b93))
  let b95 : Prop := ((p36) ∨ (¬p7))
  let b96 : Prop := ((p9) ∧ (b94) ∨ ¬(p9) ∧ (b95))
  let b97 : Prop := ((¬p18) ∨ (¬p39))
  let b98 : Prop := ((¬p31) ∨ (b97))
  let b99 : Prop := ((p37) ∧ (p38) ∨ ¬(p37) ∧ (b98))
  let b100 : Prop := ((p35) ∧ (b99))
  let b101 : Prop := ((p40) ∧ (¬p18) ∨ ¬(p40) ∧ (¬p41))
  let b102 : Prop := ((¬p26) ∧ (b101))
  let b103 : Prop := ((p28) ∧ (b100) ∨ ¬(p28) ∧ (b102))
  let b104 : Prop := ((p27) ∧ (b103))
  let b105 : Prop := ((¬p18) ∨ (¬p43))
  let b106 : Prop := ((¬p21) ∨ (b105))
  let b107 : Prop := ((p37) ∧ (p42) ∨ ¬(p37) ∧ (b106))
  let b108 : Prop := ((p25) ∧ (b107))
  let b109 : Prop := ((p44) ∧ (¬p18) ∨ ¬(p44) ∧ (¬p45))
  let b110 : Prop := ((¬p26) ∧ (b109))
  let b111 : Prop := ((p16) ∧ (b108) ∨ ¬(p16) ∧ (b110))
  let b112 : Prop := ((p15) ∧ (b111))
  let b113 : Prop := ((p14) ∧ (b112))
  let b114 : Prop := ((p46) ∧ (¬p12))
  let b115 : Prop := ((p10) ∧ (b114))
  let b116 : Prop := ((b113) ∨ (b115))
  let b117 : Prop := ((b104) ∨ (b116))
  let b118 : Prop := ((p9) ∧ (b117))
  let b119 : Prop := ((p18) ∧ (¬p50))
  let b120 : Prop := ((p49) ∧ (b119))
  let b121 : Prop := ((p52) ∧ (¬p53))
  let b122 : Prop := ((p18) ∧ (b121))
  let b123 : Prop := ((p54) ∧ (¬p55) ∨ ¬(p54) ∧ (¬p56))
  let b124 : Prop := ((¬p53) ∧ (b123))
  let b125 : Prop := ((p51) ∧ (b122) ∨ ¬(p51) ∧ (b124))
  let b126 : Prop := ((p48) ∧ (b120) ∨ ¬(p48) ∧ (b125))
  let b127 : Prop := ((p15) ∧ (b126))
  let b128 : Prop := ((p57) ∧ (¬p58))
  let b129 : Prop := ((p10) ∧ (b128))
  let b130 : Prop := ((b127) ∨ (b129))
  let b131 : Prop := ((¬p7) ∧ (¬p60))
  let b132 : Prop := ((p59) ∧ (b131))
  let b133 : Prop := ((p47) ∧ (b130) ∨ ¬(p47) ∧ (b132))
  let b134 : Prop := ((b118) ∨ (b133))
  let b135 : Prop := ((b96) ∨ (b134))
  let b136 : Prop := ((¬b64) ∨ (b135))
  let b137 : Prop := ((b63) ∨ (b136))
  let b138 : Prop := ((p1) ∨ (b137))
  simp only [ite_prop_iff_or]
  change b138
  apply Classical.byContradiction
  intro bad
  have c13 : b64 → p7 → ¬p8 → False := gateRule0 p7 p8
  have c15 : ¬b65 → ¬p13 → False := gateRule1 p12 p13
  have c17 : ¬b66 → p11 → False := gateRule2 p11 b65
  have c18 : ¬b66 → b65 → False := gateRule3 p11 b65
  have c22 : ¬b67 → p10 → b66 → False := gateRule4 p10 b66
  have c105 : ¬b94 → b67 → False := gateRule2 b67 b93
  have c108 : ¬b95 → p36 → False := gateRule5 p36 p7
  have c109 : ¬b95 → ¬p7 → False := gateRule6 p36 p7
  have c111 : p9 → b94 → ¬b96 → False := gateRule7 p9 b94 b95
  have c113 : ¬p9 → b95 → ¬b96 → False := gateRule8 p9 b94 b95
  have c239 : ¬b135 → b96 → False := gateRule2 b96 b134
  have c242 : ¬b136 → ¬b64 → False := gateRule9 b64 b135
  have c243 : ¬b136 → b135 → False := gateRule10 b64 b135
  have c246 : ¬b137 → b136 → False := gateRule3 b63 b136
  have c249 : ¬b138 → b137 → False := gateRule3 p1 b137
  have c251 : b138 → False := bad
  have c256 : ¬p10 → ¬p7 → False := ar15_0_256 k r0 r1 r2 r3 dom
  have c257 : p13 → ¬p7 → False := ar15_0_257 k r0 r1 r2 r3 dom
  have c258 : ¬p36 → p8 → False := ar15_0_258 k r0 r1 r2 r3 dom
  have c259 : ¬p11 → p8 → False := ar15_0_259 k r0 r1 r2 r3 dom
  have c260 : ¬p10 → p8 → False := ar15_0_260 k r0 r1 r2 r3 dom
  have c262 : b137 → False := by
    intro h0
    have w0 : ¬b138 := fun hh => c251 hh
    exact c249 w0 h0
  have c264 : b136 → False := by
    intro h0
    have w0 : ¬b137 := fun hh => c262 hh
    exact c246 w0 h0
  have c265 : ¬b64 → False := by
    intro h0
    have w0 : ¬b136 := fun hh => c264 hh
    exact c242 w0 h0
  have c266 : b135 → False := by
    intro h0
    have w0 : ¬b136 := fun hh => c264 hh
    exact c243 w0 h0
  have c267 : b96 → False := by
    intro h0
    have w0 : ¬b135 := fun hh => c266 hh
    exact c239 w0 h0
  have c271 : ¬p7 → False := by
    intro h0
    have w0 : ¬b96 := fun hh => c267 hh
    have w1 : b95 := Classical.byContradiction (fun hh => c109 hh h0)
    have w2 : p10 := Classical.byContradiction (fun hh => c256 hh h0)
    have w3 : ¬p13 := fun hh => c257 hh h0
    have w4 : p9 := Classical.byContradiction (fun hh => c113 hh w1 w0)
    have w5 : b65 := Classical.byContradiction (fun hh => c15 hh w3)
    have w6 : ¬b94 := fun hh => c111 w4 hh w0
    have w7 : b66 := Classical.byContradiction (fun hh => c18 hh w5)
    have w8 : ¬b67 := fun hh => c105 w6 hh
    exact c22 w8 w2 w7
  have c272 : ¬p8 → False := by
    intro h0
    have w0 : p7 := Classical.byContradiction (fun hh => c271 hh)
    have w1 : b64 := Classical.byContradiction (fun hh => c265 hh)
    exact c13 w1 w0 h0
  have c275 : ¬p36 → False := by
    intro h0
    have w0 : p8 := Classical.byContradiction (fun hh => c272 hh)
    exact c258 h0 w0
  have c276 : ¬p11 → False := by
    intro h0
    have w0 : p8 := Classical.byContradiction (fun hh => c272 hh)
    exact c259 h0 w0
  have c277 : ¬p10 → False := by
    intro h0
    have w0 : p8 := Classical.byContradiction (fun hh => c272 hh)
    exact c260 h0 w0
  have c280 : ¬b95 → False := by
    intro h0
    have w0 : p36 := Classical.byContradiction (fun hh => c275 hh)
    exact c108 h0 w0
  have c281 : ¬b66 → False := by
    intro h0
    have w0 : p11 := Classical.byContradiction (fun hh => c276 hh)
    exact c17 h0 w0
  have c282 : ¬p9 → False := by
    intro h0
    have w0 : b95 := Classical.byContradiction (fun hh => c280 hh)
    have w1 : ¬b96 := fun hh => c267 hh
    exact c113 h0 w0 w1
  have c283 : ¬b67 → False := by
    intro h0
    have w0 : b66 := Classical.byContradiction (fun hh => c281 hh)
    have w1 : p10 := Classical.byContradiction (fun hh => c277 hh)
    exact c22 h0 w1 w0
  have c284 : b94 → False := by
    intro h0
    have w0 : p9 := Classical.byContradiction (fun hh => c282 hh)
    have w1 : ¬b96 := fun hh => c267 hh
    exact c111 w0 h0 w1
  have c286 : False := by
    have w0 : ¬b94 := fun hh => c284 hh
    have w1 : b67 := Classical.byContradiction (fun hh => c283 hh)
    exact c105 w0 w1
  exact c286

private theorem ar15_1_438 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -1) → ¬((r2 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar15_1_439 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_1_440 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
private theorem ar15_1_443 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r1 ≤ 1) → False := by omega
private theorem ar15_1_447 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_1_457 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar15_1_458 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_1_459 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_1_462 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar15_1_464 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -2) → ¬((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar15_1_465 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_1_466 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar15_1_468 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 2) → (r2 ≤ 1) → False := by omega
private theorem ar15_1_469 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≤ 0) → ¬((r0 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar15_1_470 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_1_472 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r2 ≤ 2) → False := by omega
theorem u15_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 1) then (¬(((2 * r2) + r1) ≤ 3)) else (((k + r2 + (-1 * r1)) ≤ 2) ∧ (¬((k + (2 * r0) + (-1 * r1)) ≤ 1))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 2)) else (((k + r1 + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 ≤ 1) ∨ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∨ (¬((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 1)))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 1)) ∧ (¬((r2 + r1) ≥ 2)) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 1)) ∧ (¬((r2 + r1 + k + (-1 * r3)) ≤ -1))))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + k + r1 + r3) % 2) = 0) then (if (((2 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + k + (-1 * r1)) ≤ 1)) ∧ (¬((r2 + r1) ≥ 2)) ∧ (¬((r2 + k + (-1 * r1)) ≤ -1))) else (((k + (-1 * r2)) ≤ -1) ∨ ((((2 * r1) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r2 + k + r1 + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + k + (-1 * r1)) ≤ 1)) ∧ (¬((r2 + k + r1 + (-1 * r3)) ≤ -1))))) else ((¬((r2 + k + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 8))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r1)) ≤ 5))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + k + r1 + r3) % 2) = 0) then (((r2 + k + r1 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 3) then (((2 * r2) + (-1 * k) + r1) ≤ 2) else ((¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + k + (-1 * r1)) ≤ -1)) ∨ (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if ((r2 + k + r1 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (((r2 + r1 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 3) then (((2 * r2) + (-1 * r1) + k) ≤ 2) else ((¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∨ (¬((r1 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if ((r2 + r1 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p2 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p3 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p4 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p5 : Prop := (((2 * r2) + r1) ≤ 3)
  let p6 : Prop := ((k + r2 + (-1 * r1)) ≤ 2)
  let p7 : Prop := ((k + (2 * r0) + (-1 * r1)) ≤ 1)
  let p8 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p9 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -1)
  let p10 : Prop := (((2 * r1) + r2) ≤ 2)
  let p11 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p12 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p13 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p14 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p15 : Prop := (r0 ≤ 0)
  let p16 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p17 : Prop := (r1 ≤ 1)
  let p18 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p19 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 1)
  let p20 : Prop := (r2 ≤ 2)
  let p21 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p22 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p23 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p24 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p25 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p26 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p27 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p28 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 1)
  let p29 : Prop := ((r2 + r1) ≥ 2)
  let p30 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p31 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1)
  let p32 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p33 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p34 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ -1)
  let p35 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p36 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p37 : Prop := (((1 + r2 + k + r1 + r3) % 2) = 0)
  let p38 : Prop := (((2 * r1) + (-1 * r3)) ≤ -1)
  let p39 : Prop := (((2 * r2) + k + (-1 * r1)) ≤ 1)
  let p40 : Prop := ((r2 + k + (-1 * r1)) ≤ -1)
  let p41 : Prop := ((k + (-1 * r2)) ≤ -1)
  let p42 : Prop := (((2 * r1) + (-1 * r3)) ≤ 1)
  let p43 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ 1)
  let p44 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ -1)
  let p45 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p46 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p47 : Prop := ((r1 + r2) ≥ 2)
  let p48 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p49 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p50 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p51 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p52 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p53 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p54 : Prop := ((r0 + (3 * r2)) ≤ 8)
  let p55 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p56 : Prop := ((r0 + (3 * r1)) ≤ 5)
  let p57 : Prop := (r2 ≤ 1)
  let p58 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p59 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p60 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p61 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p62 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p63 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p64 : Prop := (r1 ≤ 2)
  let p65 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p66 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p67 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p68 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p69 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p70 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p71 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p72 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p73 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p74 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p75 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p76 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p77 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p78 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p79 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p80 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p81 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p82 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p83 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p84 : Prop := (r1 ≤ 0)
  let p85 : Prop := (((2 * r2) + (-1 * k) + r1) ≤ 2)
  let p86 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p87 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ 0)
  let p88 : Prop := ((k + (-1 * r2)) ≤ 1)
  let p89 : Prop := (((2 * r2) + (-1 * r1) + k) ≤ 2)
  let p90 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p91 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p92 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p93 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p94 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p95 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p96 : Prop := ((r1 + r2) ≥ 0)
  let p97 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p98 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p99 : Prop := ((r1 + r2) ≥ -2)
  let p100 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p101 : Prop := ((k + (-2 * r2)) ≤ 1)
  let b102 : Prop := ((p6) ∧ (¬p7))
  let b103 : Prop := ((p4) ∧ (¬p5) ∨ ¬(p4) ∧ (b102))
  let b104 : Prop := ((p3) ∧ (b103))
  let b105 : Prop := ((p2) ∧ (b104))
  let b106 : Prop := ((p11) ∧ (¬p12))
  let b107 : Prop := ((p9) ∧ (¬p10) ∨ ¬(p9) ∧ (b106))
  let b108 : Prop := ((p8) ∧ (b107))
  let b109 : Prop := ((¬p13) ∨ (p14))
  let b110 : Prop := ((¬p18) ∨ (¬p19))
  let b111 : Prop := ((p17) ∨ (b110))
  let b112 : Prop := ((p16) ∧ (b111))
  let b113 : Prop := ((p2) ∧ (b112))
  let b114 : Prop := ((¬p21) ∨ (¬p22))
  let b115 : Prop := ((p20) ∨ (b114))
  let b116 : Prop := ((p16) ∧ (b115))
  let b117 : Prop := ((p8) ∧ (b116))
  let b118 : Prop := ((¬p29) ∧ (¬p30))
  let b119 : Prop := ((¬p28) ∧ (b118))
  let b120 : Prop := ((p27) ∧ (b119))
  let b121 : Prop := ((¬p28) ∧ (¬p34))
  let b122 : Prop := ((p33) ∧ (b121))
  let b123 : Prop := ((p27) ∧ (b122))
  let b124 : Prop := ((p32) ∧ (b123))
  let b125 : Prop := ((p31) ∨ (b124))
  let b126 : Prop := ((p26) ∧ (b120) ∨ ¬(p26) ∧ (b125))
  let b127 : Prop := ((¬p33) ∧ (¬p35))
  let b128 : Prop := ((p25) ∧ (b126) ∨ ¬(p25) ∧ (b127))
  let b129 : Prop := ((p24) ∧ (b128))
  let b130 : Prop := ((p23) ∧ (b129))
  let b131 : Prop := ((p2) ∧ (b130))
  let b132 : Prop := ((¬p29) ∧ (¬p40))
  let b133 : Prop := ((¬p39) ∧ (b132))
  let b134 : Prop := ((p27) ∧ (b133))
  let b135 : Prop := ((¬p39) ∧ (¬p44))
  let b136 : Prop := ((p43) ∧ (b135))
  let b137 : Prop := ((p27) ∧ (b136))
  let b138 : Prop := ((p42) ∧ (b137))
  let b139 : Prop := ((p41) ∨ (b138))
  let b140 : Prop := ((p38) ∧ (b134) ∨ ¬(p38) ∧ (b139))
  let b141 : Prop := ((¬p43) ∧ (¬p35))
  let b142 : Prop := ((p37) ∧ (b140) ∨ ¬(p37) ∧ (b141))
  let b143 : Prop := ((p36) ∧ (b142))
  let b144 : Prop := ((¬p47) ∧ (¬p48))
  let b145 : Prop := ((¬p46) ∧ (b144))
  let b146 : Prop := ((p27) ∧ (b145))
  let b147 : Prop := ((¬p46) ∧ (¬p51))
  let b148 : Prop := ((p50) ∧ (b147))
  let b149 : Prop := ((p27) ∧ (b148))
  let b150 : Prop := ((p32) ∧ (b149))
  let b151 : Prop := ((p49) ∨ (b150))
  let b152 : Prop := ((p26) ∧ (b146) ∨ ¬(p26) ∧ (b151))
  let b153 : Prop := ((¬p50) ∧ (¬p52))
  let b154 : Prop := ((p45) ∧ (b152) ∨ ¬(p45) ∧ (b153))
  let b155 : Prop := ((p24) ∧ (b154))
  let b156 : Prop := ((p8) ∧ (b155))
  let b157 : Prop := ((b143) ∨ (b156))
  let b158 : Prop := ((b131) ∨ (b157))
  let b159 : Prop := ((b117) ∨ (b158))
  let b160 : Prop := ((b113) ∨ (b159))
  let b161 : Prop := ((¬p53) ∨ (p54))
  let b162 : Prop := ((p8) ∧ (b161))
  let b163 : Prop := ((¬p55) ∨ (p56))
  let b164 : Prop := ((p2) ∧ (b163))
  let b165 : Prop := ((b162) ∨ (b164))
  let b166 : Prop := ((p15) ∧ (b160) ∨ ¬(p15) ∧ (b165))
  let b167 : Prop := ((p27) ∧ (¬p60))
  let b168 : Prop := ((p59) ∧ (b167))
  let b169 : Prop := ((p62) ∧ (¬p63))
  let b170 : Prop := ((p27) ∧ (b169))
  let b171 : Prop := ((p64) ∧ (¬p65) ∨ ¬(p64) ∧ (¬p66))
  let b172 : Prop := ((¬p63) ∧ (b171))
  let b173 : Prop := ((p61) ∧ (b170) ∨ ¬(p61) ∧ (b172))
  let b174 : Prop := ((p58) ∧ (b168) ∨ ¬(p58) ∧ (b173))
  let b175 : Prop := ((p24) ∧ (b174))
  let b176 : Prop := ((p67) ∧ (¬p68))
  let b177 : Prop := ((p16) ∧ (b176))
  let b178 : Prop := ((b175) ∨ (b177))
  let b179 : Prop := ((¬p73) ∨ (¬p74))
  let b180 : Prop := ((p71) ∧ (¬p72) ∨ ¬(p71) ∧ (b179))
  let b181 : Prop := ((¬p77) ∨ (¬p78))
  let b182 : Prop := ((p75) ∧ (¬p76) ∨ ¬(p75) ∧ (b181))
  let b183 : Prop := ((p70) ∧ (b180) ∨ ¬(p70) ∧ (b182))
  let b184 : Prop := ((p69) ∧ (b183))
  let b185 : Prop := ((¬p55) ∧ (¬p81))
  let b186 : Prop := ((p80) ∧ (b185))
  let b187 : Prop := ((p79) ∧ (b186))
  let b188 : Prop := ((b184) ∨ (b187))
  let b189 : Prop := ((p57) ∧ (b178) ∨ ¬(p57) ∧ (b188))
  let b190 : Prop := ((p8) ∧ (p82))
  let b191 : Prop := ((¬p21) ∧ (¬p84))
  let b192 : Prop := ((p83) ∧ (b191))
  let b193 : Prop := ((p16) ∧ (b192))
  let b194 : Prop := ((p8) ∧ (b193))
  let b195 : Prop := ((¬p40) ∨ (¬p86))
  let b196 : Prop := ((¬p27) ∨ (b195))
  let b197 : Prop := ((p1) ∧ (p85) ∨ ¬(p1) ∧ (b196))
  let b198 : Prop := ((p44) ∧ (b197))
  let b199 : Prop := ((p87) ∧ (¬p27) ∨ ¬(p87) ∧ (¬p88))
  let b200 : Prop := ((¬p35) ∧ (b199))
  let b201 : Prop := ((p37) ∧ (b198) ∨ ¬(p37) ∧ (b200))
  let b202 : Prop := ((p36) ∧ (b201))
  let b203 : Prop := ((¬p30) ∨ (¬p90))
  let b204 : Prop := ((¬p27) ∨ (b203))
  let b205 : Prop := ((p1) ∧ (p89) ∨ ¬(p1) ∧ (b204))
  let b206 : Prop := ((p34) ∧ (b205))
  let b207 : Prop := ((p91) ∧ (¬p27) ∨ ¬(p91) ∧ (¬p92))
  let b208 : Prop := ((¬p35) ∧ (b207))
  let b209 : Prop := ((p25) ∧ (b206) ∨ ¬(p25) ∧ (b208))
  let b210 : Prop := ((p24) ∧ (b209))
  let b211 : Prop := ((p23) ∧ (b210))
  let b212 : Prop := ((p2) ∧ (b211))
  let b213 : Prop := ((p93) ∧ (¬p18))
  let b214 : Prop := ((p16) ∧ (b213))
  let b215 : Prop := ((p2) ∧ (b214))
  let b216 : Prop := ((¬p48) ∧ (¬p96))
  let b217 : Prop := ((p27) ∧ (b216))
  let b218 : Prop := ((p97) ∧ (¬p98))
  let b219 : Prop := ((p95) ∧ (b217) ∨ ¬(p95) ∧ (b218))
  let b220 : Prop := ((p100) ∧ (¬p101))
  let b221 : Prop := ((p99) ∧ (b220))
  let b222 : Prop := ((p26) ∧ (b221))
  let b223 : Prop := ((p94) ∧ (b219) ∨ ¬(p94) ∧ (b222))
  let b224 : Prop := ((p45) ∧ (b223) ∨ ¬(p45) ∧ (b153))
  let b225 : Prop := ((p24) ∧ (b224))
  let b226 : Prop := ((p8) ∧ (b225))
  let b227 : Prop := ((b215) ∨ (b226))
  let b228 : Prop := ((b212) ∨ (b227))
  let b229 : Prop := ((b202) ∨ (b228))
  let b230 : Prop := ((b194) ∨ (b229))
  let b231 : Prop := ((p15) ∧ (b230))
  let b232 : Prop := ((b190) ∨ (b231))
  let b233 : Prop := ((b189) ∨ (b232))
  let b234 : Prop := ((b166) ∨ (b233))
  let b235 : Prop := ((¬b109) ∨ (b234))
  let b236 : Prop := ((b108) ∨ (b235))
  let b237 : Prop := ((b105) ∨ (b236))
  let b238 : Prop := ((p1) ∨ (b237))
  simp only [ite_prop_iff_or]
  change b238
  apply Classical.byContradiction
  intro bad
  have c26 : b109 → p13 → ¬p14 → False := gateRule0 p13 p14
  have c28 : ¬b110 → ¬p19 → False := gateRule1 p18 p19
  have c30 : ¬b111 → p17 → False := gateRule2 p17 b110
  have c31 : ¬b111 → b110 → False := gateRule3 p17 b110
  have c35 : ¬b112 → p16 → b111 → False := gateRule4 p16 b111
  have c38 : ¬b113 → p2 → b112 → False := gateRule4 p2 b112
  have c42 : ¬b115 → p20 → False := gateRule2 p20 b114
  have c47 : ¬b116 → p16 → b115 → False := gateRule4 p16 b115
  have c50 : ¬b117 → p8 → b116 → False := gateRule4 p8 b116
  have c180 : ¬b159 → b117 → False := gateRule2 b117 b158
  have c183 : ¬b160 → b113 → False := gateRule2 b113 b159
  have c184 : ¬b160 → b159 → False := gateRule3 b113 b159
  have c186 : ¬b161 → ¬p53 → False := gateRule9 p53 p54
  have c191 : ¬b162 → p8 → b161 → False := gateRule4 p8 b161
  have c192 : ¬b163 → ¬p55 → False := gateRule9 p55 p56
  have c197 : ¬b164 → p2 → b163 → False := gateRule4 p2 b163
  have c198 : ¬b165 → b162 → False := gateRule2 b162 b164
  have c199 : ¬b165 → b164 → False := gateRule3 b162 b164
  have c201 : p15 → b160 → ¬b166 → False := gateRule7 p15 b160 b165
  have c203 : ¬p15 → b165 → ¬b166 → False := gateRule8 p15 b160 b165
  have c251 : ¬b181 → ¬p77 → False := gateRule11 p77 p78
  have c256 : ¬p75 → b181 → ¬b182 → False := gateRule12 p75 p76 b181
  have c260 : ¬p70 → b182 → ¬b183 → False := gateRule8 p70 b180 b182
  have c264 : ¬b184 → p69 → b183 → False := gateRule4 p69 b183
  have c267 : ¬b185 → ¬p55 → ¬p81 → False := gateRule13 p55 p81
  have c270 : ¬b186 → p80 → b185 → False := gateRule4 p80 b185
  have c273 : ¬b187 → p79 → b186 → False := gateRule4 p79 b186
  have c274 : ¬b188 → b184 → False := gateRule2 b184 b187
  have c275 : ¬b188 → b187 → False := gateRule3 b184 b187
  have c279 : ¬p57 → b188 → ¬b189 → False := gateRule8 p57 b178 b188
  have c419 : ¬b233 → b189 → False := gateRule2 b189 b232
  have c422 : ¬b234 → b166 → False := gateRule2 b166 b233
  have c423 : ¬b234 → b233 → False := gateRule3 b166 b233
  have c425 : ¬b235 → ¬b109 → False := gateRule9 b109 b234
  have c426 : ¬b235 → b234 → False := gateRule10 b109 b234
  have c429 : ¬b236 → b235 → False := gateRule3 b108 b235
  have c432 : ¬b237 → b236 → False := gateRule3 b105 b236
  have c435 : ¬b238 → b237 → False := gateRule3 p1 b237
  have c437 : b238 → False := bad
  have c438 : ¬p8 → ¬p2 → False := ar15_1_438 k r0 r1 r2 r3 dom
  have c439 : p55 → ¬p13 → False := ar15_1_439 k r0 r1 r2 r3 dom
  have c440 : ¬p15 → p14 → False := ar15_1_440 k r0 r1 r2 r3 dom
  have c443 : p14 → ¬p17 → False := ar15_1_443 k r0 r1 r2 r3 dom
  have c447 : p81 → ¬p13 → False := ar15_1_447 k r0 r1 r2 r3 dom
  have c457 : p14 → ¬p16 → False := ar15_1_457 k r0 r1 r2 r3 dom
  have c458 : ¬p16 → ¬p13 → False := ar15_1_458 k r0 r1 r2 r3 dom
  have c459 : p15 → p75 → False := ar15_1_459 k r0 r1 r2 r3 dom
  have c462 : ¬p13 → p70 → False := ar15_1_462 k r0 r1 r2 r3 dom
  have c464 : ¬p69 → ¬p80 → False := ar15_1_464 k r0 r1 r2 r3 dom
  have c465 : p19 → ¬p13 → False := ar15_1_465 k r0 r1 r2 r3 dom
  have c466 : ¬p13 → p77 → False := ar15_1_466 k r0 r1 r2 r3 dom
  have c468 : ¬p20 → p57 → False := ar15_1_468 k r0 r1 r2 r3 dom
  have c469 : ¬p2 → ¬p79 → False := ar15_1_469 k r0 r1 r2 r3 dom
  have c470 : ¬p13 → p53 → False := ar15_1_470 k r0 r1 r2 r3 dom
  have c472 : p14 → ¬p20 → False := ar15_1_472 k r0 r1 r2 r3 dom
  have c474 : b237 → False := by
    intro h0
    have w0 : ¬b238 := fun hh => c437 hh
    exact c435 w0 h0
  have c476 : b236 → False := by
    intro h0
    have w0 : ¬b237 := fun hh => c474 hh
    exact c432 w0 h0
  have c478 : b235 → False := by
    intro h0
    have w0 : ¬b236 := fun hh => c476 hh
    exact c429 w0 h0
  have c479 : ¬b109 → False := by
    intro h0
    have w0 : ¬b235 := fun hh => c478 hh
    exact c425 w0 h0
  have c480 : b234 → False := by
    intro h0
    have w0 : ¬b235 := fun hh => c478 hh
    exact c426 w0 h0
  have c481 : b166 → False := by
    intro h0
    have w0 : ¬b234 := fun hh => c480 hh
    exact c422 w0 h0
  have c482 : b233 → False := by
    intro h0
    have w0 : ¬b234 := fun hh => c480 hh
    exact c423 w0 h0
  have c483 : b189 → False := by
    intro h0
    have w0 : ¬b233 := fun hh => c482 hh
    exact c419 w0 h0
  have c489 : ¬p15 → False := by
    intro h0
    have w0 : ¬b166 := fun hh => c481 hh
    have w1 : b109 := Classical.byContradiction (fun hh => c479 hh)
    have w2 : ¬b165 := fun hh => c203 h0 hh w0
    have w3 : ¬p14 := fun hh => c440 h0 hh
    have w4 : ¬b162 := fun hh => c198 w2 hh
    have w5 : ¬b164 := fun hh => c199 w2 hh
    have w6 : ¬p13 := fun hh => c26 w1 hh w3
    have w7 : ¬p55 := fun hh => c439 hh w6
    have w8 : ¬p53 := fun hh => c470 w6 hh
    have w9 : b163 := Classical.byContradiction (fun hh => c192 hh w7)
    have w10 : b161 := Classical.byContradiction (fun hh => c186 hh w8)
    have w11 : ¬p2 := fun hh => c197 w5 hh w9
    have w12 : ¬p8 := fun hh => c191 w4 hh w10
    exact c438 w12 w11
  have c490 : b160 → False := by
    intro h0
    have w0 : p15 := Classical.byContradiction (fun hh => c489 hh)
    have w1 : ¬b166 := fun hh => c481 hh
    exact c201 w0 h0 w1
  have c492 : p75 → False := by
    intro h0
    have w0 : p15 := Classical.byContradiction (fun hh => c489 hh)
    exact c459 w0 h0
  have c493 : b113 → False := by
    intro h0
    have w0 : ¬b160 := fun hh => c490 hh
    exact c183 w0 h0
  have c494 : b159 → False := by
    intro h0
    have w0 : ¬b160 := fun hh => c490 hh
    exact c184 w0 h0
  have c497 : b117 → False := by
    intro h0
    have w0 : ¬b159 := fun hh => c494 hh
    exact c180 w0 h0
  have c509 : ¬p16 → False := by
    intro h0
    have w0 : b109 := Classical.byContradiction (fun hh => c479 hh)
    have w1 : ¬p14 := fun hh => c457 hh h0
    have w2 : p13 := Classical.byContradiction (fun hh => c458 h0 hh)
    exact c26 w0 w2 w1
  have c510 : ¬b111 → False := by
    intro h0
    have w0 : b109 := Classical.byContradiction (fun hh => c479 hh)
    have w1 : ¬p17 := fun hh => c30 h0 hh
    have w2 : ¬b110 := fun hh => c31 h0 hh
    have w3 : ¬p14 := fun hh => c443 hh w1
    have w4 : p19 := Classical.byContradiction (fun hh => c28 w2 hh)
    have w5 : ¬p13 := fun hh => c26 w0 hh w3
    exact c465 w4 w5
  have c511 : ¬b112 → False := by
    intro h0
    have w0 : b111 := Classical.byContradiction (fun hh => c510 hh)
    have w1 : p16 := Classical.byContradiction (fun hh => c509 hh)
    exact c35 h0 w1 w0
  have c512 : p2 → False := by
    intro h0
    have w0 : b112 := Classical.byContradiction (fun hh => c511 hh)
    have w1 : ¬b113 := fun hh => c493 hh
    exact c38 w1 h0 w0
  have c514 : ¬p8 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c512 hh
    exact c438 h0 w0
  have c515 : ¬p79 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c512 hh
    exact c469 w0 h0
  have c519 : b116 → False := by
    intro h0
    have w0 : p8 := Classical.byContradiction (fun hh => c514 hh)
    have w1 : ¬b117 := fun hh => c497 hh
    exact c50 w1 w0 h0
  have c524 : b115 → False := by
    intro h0
    have w0 : ¬b116 := fun hh => c519 hh
    have w1 : p16 := Classical.byContradiction (fun hh => c509 hh)
    exact c47 w0 w1 h0
  have c526 : p20 → False := by
    intro h0
    have w0 : ¬b115 := fun hh => c524 hh
    exact c42 w0 h0
  have c528 : p57 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c526 hh
    exact c468 w0 h0
  have c529 : p14 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c526 hh
    exact c472 h0 w0
  have c532 : b188 → False := by
    intro h0
    have w0 : ¬p57 := fun hh => c528 hh
    have w1 : ¬b189 := fun hh => c483 hh
    exact c279 w0 h0 w1
  have c533 : p13 → False := by
    intro h0
    have w0 : ¬p14 := fun hh => c529 hh
    have w1 : b109 := Classical.byContradiction (fun hh => c479 hh)
    exact c26 w1 h0 w0
  have c535 : b184 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c532 hh
    exact c274 w0 h0
  have c536 : b187 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c532 hh
    exact c275 w0 h0
  have c537 : p55 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c533 hh
    exact c439 h0 w0
  have c538 : p81 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c533 hh
    exact c447 h0 w0
  have c539 : p70 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c533 hh
    exact c462 w0 h0
  have c541 : p77 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c533 hh
    exact c466 w0 h0
  have c543 : b186 → False := by
    intro h0
    have w0 : ¬b187 := fun hh => c536 hh
    have w1 : p79 := Classical.byContradiction (fun hh => c515 hh)
    exact c273 w0 w1 h0
  have c545 : ¬b185 → False := by
    intro h0
    have w0 : ¬p81 := fun hh => c538 hh
    have w1 : ¬p55 := fun hh => c537 hh
    exact c267 h0 w1 w0
  have c547 : ¬b181 → False := by
    intro h0
    have w0 : ¬p77 := fun hh => c541 hh
    exact c251 h0 w0
  have c549 : p80 → False := by
    intro h0
    have w0 : b185 := Classical.byContradiction (fun hh => c545 hh)
    have w1 : ¬b186 := fun hh => c543 hh
    exact c270 w1 h0 w0
  have c550 : ¬b182 → False := by
    intro h0
    have w0 : b181 := Classical.byContradiction (fun hh => c547 hh)
    have w1 : ¬p75 := fun hh => c492 hh
    exact c256 w1 w0 h0
  have c552 : ¬p69 → False := by
    intro h0
    have w0 : ¬p80 := fun hh => c549 hh
    exact c464 h0 w0
  have c553 : ¬b183 → False := by
    intro h0
    have w0 : b182 := Classical.byContradiction (fun hh => c550 hh)
    have w1 : ¬p70 := fun hh => c539 hh
    exact c260 w1 w0 h0
  have c555 : False := by
    have w0 : p69 := Classical.byContradiction (fun hh => c552 hh)
    have w1 : b183 := Classical.byContradiction (fun hh => c553 hh)
    have w2 : ¬b184 := fun hh => c535 hh
    exact c264 w2 w0 w1
  exact c555

private theorem ar15_2_118 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar15_2_119 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar15_2_120 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar15_2_121 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar15_2_122 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_2_124 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
private theorem ar15_2_126 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_2_127 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r2 ≤ 1) → False := by omega
private theorem ar15_2_130 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar15_2_131 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → False := by omega
private theorem ar15_2_132 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
theorem u15_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r2 + (-1 * r1)) ≤ 1)) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4)))) := by
  classical
  let p1 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p2 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p3 : Prop := ((k + r0 + r2 + (-1 * r1)) ≤ 1)
  let p4 : Prop := (r0 ≤ 0)
  let p5 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p6 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p7 : Prop := (r2 ≤ 1)
  let p8 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p9 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p10 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p11 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p12 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p13 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p14 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p15 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p16 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p17 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p18 : Prop := (r1 ≤ 0)
  let p19 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p20 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p21 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p22 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p23 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p24 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p25 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p26 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p27 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p28 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p29 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p30 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p31 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p32 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p33 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let b34 : Prop := ((p2) ∧ (p3))
  let b35 : Prop := ((p1) ∧ (b34))
  let b36 : Prop := ((¬p8) ∨ (¬p9))
  let b37 : Prop := ((p7) ∨ (b36))
  let b38 : Prop := ((p6) ∧ (b37))
  let b39 : Prop := ((¬p14) ∨ (¬p15))
  let b40 : Prop := ((p13) ∨ (b39))
  let b41 : Prop := ((p12) ∨ (b40))
  let b42 : Prop := ((p11) ∧ (b41))
  let b43 : Prop := ((p10) ∧ (b42))
  let b44 : Prop := ((p2) ∧ (b43))
  let b45 : Prop := ((p16) ∧ (p11))
  let b46 : Prop := ((¬p20) ∨ (p21))
  let b47 : Prop := ((¬p19) ∨ (b46))
  let b48 : Prop := ((p18) ∨ (b47))
  let b49 : Prop := ((p17) ∧ (b48))
  let b50 : Prop := ((p2) ∧ (b49))
  let b51 : Prop := ((b45) ∨ (b50))
  let b52 : Prop := ((b44) ∨ (b51))
  let b53 : Prop := ((b38) ∨ (b52))
  let b54 : Prop := ((p5) ∨ (b53))
  let b55 : Prop := ((¬p22) ∨ (p23))
  let b56 : Prop := ((p6) ∧ (b55))
  let b57 : Prop := ((¬p24) ∨ (p25))
  let b58 : Prop := ((p10) ∧ (b57))
  let b59 : Prop := ((p2) ∧ (b58))
  let b60 : Prop := ((p29) ∧ (p30))
  let b61 : Prop := ((p27) ∧ (p28) ∨ ¬(p27) ∧ (b60))
  let b62 : Prop := ((¬p26) ∨ (b61))
  let b63 : Prop := ((p16) ∧ (b62))
  let b64 : Prop := ((b59) ∨ (b63))
  let b65 : Prop := ((b56) ∨ (b64))
  let b66 : Prop := ((p4) ∧ (b54) ∨ ¬(p4) ∧ (b65))
  let b67 : Prop := ((p6) ∧ (p31))
  let b68 : Prop := ((¬p32) ∨ (p33))
  let b69 : Prop := ((b67) ∨ (¬b68))
  let b70 : Prop := ((b66) ∨ (b69))
  let b71 : Prop := ((b35) ∨ (b70))
  simp only [ite_prop_iff_or]
  change b71
  apply Classical.byContradiction
  intro bad
  have c8 : ¬b36 → ¬p9 → False := gateRule1 p8 p9
  have c10 : ¬b37 → p7 → False := gateRule2 p7 b36
  have c11 : ¬b37 → b36 → False := gateRule3 p7 b36
  have c15 : ¬b38 → p6 → b37 → False := gateRule4 p6 b37
  have c17 : ¬b39 → ¬p15 → False := gateRule1 p14 p15
  have c20 : ¬b40 → b39 → False := gateRule3 p13 b39
  have c23 : ¬b41 → b40 → False := gateRule3 p12 b40
  have c27 : ¬b42 → p11 → b41 → False := gateRule4 p11 b41
  have c30 : ¬b43 → p10 → b42 → False := gateRule4 p10 b42
  have c33 : ¬b44 → p2 → b43 → False := gateRule4 p2 b43
  have c36 : ¬b45 → p16 → p11 → False := gateRule4 p16 p11
  have c52 : ¬b51 → b45 → False := gateRule2 b45 b50
  have c55 : ¬b52 → b44 → False := gateRule2 b44 b51
  have c56 : ¬b52 → b51 → False := gateRule3 b44 b51
  have c58 : ¬b53 → b38 → False := gateRule2 b38 b52
  have c59 : ¬b53 → b52 → False := gateRule3 b38 b52
  have c62 : ¬b54 → b53 → False := gateRule3 p5 b53
  have c64 : ¬b55 → ¬p22 → False := gateRule9 p22 p23
  have c69 : ¬b56 → p6 → b55 → False := gateRule4 p6 b55
  have c70 : ¬b57 → ¬p24 → False := gateRule9 p24 p25
  have c75 : ¬b58 → p10 → b57 → False := gateRule4 p10 b57
  have c78 : ¬b59 → p2 → b58 → False := gateRule4 p2 b58
  have c86 : ¬b62 → ¬p26 → False := gateRule9 p26 b61
  have c91 : ¬b63 → p16 → b62 → False := gateRule4 p16 b62
  have c92 : ¬b64 → b59 → False := gateRule2 b59 b63
  have c93 : ¬b64 → b63 → False := gateRule3 b59 b63
  have c95 : ¬b65 → b56 → False := gateRule2 b56 b64
  have c96 : ¬b65 → b64 → False := gateRule3 b56 b64
  have c98 : p4 → b54 → ¬b66 → False := gateRule7 p4 b54 b65
  have c100 : ¬p4 → b65 → ¬b66 → False := gateRule8 p4 b54 b65
  have c107 : b68 → p32 → ¬p33 → False := gateRule0 p32 p33
  have c109 : ¬b69 → ¬b68 → False := gateRule6 b67 b68
  have c111 : ¬b70 → b66 → False := gateRule2 b66 b69
  have c112 : ¬b70 → b69 → False := gateRule3 b66 b69
  have c115 : ¬b71 → b70 → False := gateRule3 b35 b70
  have c117 : b71 → False := bad
  have c118 : ¬p2 → ¬p16 → False := ar15_2_118 k r0 r1 r2 r3 dom
  have c119 : ¬p6 → ¬p10 → False := ar15_2_119 k r0 r1 r2 r3 dom
  have c120 : ¬p32 → p24 → False := ar15_2_120 k r0 r1 r2 r3 dom
  have c121 : ¬p32 → p26 → False := ar15_2_121 k r0 r1 r2 r3 dom
  have c122 : ¬p32 → p22 → False := ar15_2_122 k r0 r1 r2 r3 dom
  have c124 : ¬p4 → p33 → False := ar15_2_124 k r0 r1 r2 r3 dom
  have c126 : p33 → ¬p6 → False := ar15_2_126 k r0 r1 r2 r3 dom
  have c127 : p33 → ¬p7 → False := ar15_2_127 k r0 r1 r2 r3 dom
  have c130 : ¬p32 → ¬p11 → False := ar15_2_130 k r0 r1 r2 r3 dom
  have c131 : ¬p32 → p15 → False := ar15_2_131 k r0 r1 r2 r3 dom
  have c132 : ¬p32 → p9 → False := ar15_2_132 k r0 r1 r2 r3 dom
  have c134 : b70 → False := by
    intro h0
    have w0 : ¬b71 := fun hh => c117 hh
    exact c115 w0 h0
  have c135 : b66 → False := by
    intro h0
    have w0 : ¬b70 := fun hh => c134 hh
    exact c111 w0 h0
  have c136 : b69 → False := by
    intro h0
    have w0 : ¬b70 := fun hh => c134 hh
    exact c112 w0 h0
  have c138 : ¬b68 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c136 hh
    exact c109 w0 h0
  have c139 : p33 → ¬b38 → False := by
    intro h0 h1
    have w0 : p6 := Classical.byContradiction (fun hh => c126 h0 hh)
    have w1 : p7 := Classical.byContradiction (fun hh => c127 h0 hh)
    have w2 : ¬b37 := fun hh => c15 h1 w0 hh
    exact c10 w2 w1
  have c140 : ¬b53 → False := by
    intro h0
    have w0 : b68 := Classical.byContradiction (fun hh => c138 hh)
    have w1 : ¬b38 := fun hh => c58 h0 hh
    have w2 : ¬b52 := fun hh => c59 h0 hh
    have w3 : ¬b44 := fun hh => c55 w2 hh
    have w4 : ¬b51 := fun hh => c56 w2 hh
    have w5 : ¬b45 := fun hh => c52 w4 hh
    have w6 : ¬p33 := fun hh => c139 hh w1
    have w7 : ¬p32 := fun hh => c107 w0 hh w6
    have w8 : p11 := Classical.byContradiction (fun hh => c130 w7 hh)
    have w9 : ¬p15 := fun hh => c131 w7 hh
    have w10 : ¬p9 := fun hh => c132 w7 hh
    have w11 : ¬p16 := fun hh => c36 w5 hh w8
    have w12 : b39 := Classical.byContradiction (fun hh => c17 hh w9)
    have w13 : b36 := Classical.byContradiction (fun hh => c8 hh w10)
    have w14 : p2 := Classical.byContradiction (fun hh => c118 hh w11)
    have w15 : b40 := Classical.byContradiction (fun hh => c20 hh w12)
    have w16 : b37 := Classical.byContradiction (fun hh => c11 hh w13)
    have w17 : ¬b43 := fun hh => c33 w3 w14 hh
    have w18 : b41 := Classical.byContradiction (fun hh => c23 hh w15)
    have w19 : ¬p6 := fun hh => c15 w1 hh w16
    have w20 : b42 := Classical.byContradiction (fun hh => c27 hh w8 w18)
    have w21 : p10 := Classical.byContradiction (fun hh => c119 w19 hh)
    exact c30 w17 w21 w20
  have c141 : ¬b54 → False := by
    intro h0
    have w0 : b53 := Classical.byContradiction (fun hh => c140 hh)
    exact c62 h0 w0
  have c142 : p4 → False := by
    intro h0
    have w0 : b54 := Classical.byContradiction (fun hh => c141 hh)
    have w1 : ¬b66 := fun hh => c135 hh
    exact c98 h0 w0 w1
  have c143 : b65 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c142 hh
    have w1 : ¬b66 := fun hh => c135 hh
    exact c100 w0 h0 w1
  have c144 : p33 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c142 hh
    exact c124 w0 h0
  have c145 : b56 → False := by
    intro h0
    have w0 : ¬b65 := fun hh => c143 hh
    exact c95 w0 h0
  have c146 : b64 → False := by
    intro h0
    have w0 : ¬b65 := fun hh => c143 hh
    exact c96 w0 h0
  have c147 : p32 → False := by
    intro h0
    have w0 : ¬p33 := fun hh => c144 hh
    have w1 : b68 := Classical.byContradiction (fun hh => c138 hh)
    exact c107 w1 h0 w0
  have c148 : b59 → False := by
    intro h0
    have w0 : ¬b64 := fun hh => c146 hh
    exact c92 w0 h0
  have c149 : b63 → False := by
    intro h0
    have w0 : ¬b64 := fun hh => c146 hh
    exact c93 w0 h0
  have c150 : p24 → False := by
    intro h0
    have w0 : ¬p32 := fun hh => c147 hh
    exact c120 w0 h0
  have c151 : p26 → False := by
    intro h0
    have w0 : ¬p32 := fun hh => c147 hh
    exact c121 w0 h0
  have c152 : p22 → False := by
    intro h0
    have w0 : ¬p32 := fun hh => c147 hh
    exact c122 w0 h0
  have c156 : ¬b57 → False := by
    intro h0
    have w0 : ¬p24 := fun hh => c150 hh
    exact c70 h0 w0
  have c157 : ¬b62 → False := by
    intro h0
    have w0 : ¬p26 := fun hh => c151 hh
    exact c86 h0 w0
  have c158 : ¬b55 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c152 hh
    exact c64 h0 w0
  have c161 : p16 → False := by
    intro h0
    have w0 : b62 := Classical.byContradiction (fun hh => c157 hh)
    have w1 : ¬b63 := fun hh => c149 hh
    exact c91 w1 h0 w0
  have c162 : p6 → False := by
    intro h0
    have w0 : b55 := Classical.byContradiction (fun hh => c158 hh)
    have w1 : ¬b56 := fun hh => c145 hh
    exact c69 w1 h0 w0
  have c166 : ¬p2 → False := by
    intro h0
    have w0 : ¬p16 := fun hh => c161 hh
    exact c118 h0 w0
  have c168 : ¬p10 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c162 hh
    exact c119 w0 h0
  have c170 : b58 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c166 hh)
    have w1 : ¬b59 := fun hh => c148 hh
    exact c78 w1 w0 h0
  have c172 : False := by
    have w0 : ¬b58 := fun hh => c170 hh
    have w1 : p10 := Classical.byContradiction (fun hh => c168 hh)
    have w2 : b57 := Classical.byContradiction (fun hh => c156 hh)
    exact c75 w0 w1 w2
  exact c172

private theorem ar15_3_116 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar15_3_117 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * r2)) ≤ 0) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_3_118 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_3_119 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_3_120 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_3_122 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar15_3_123 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar15_3_124 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r2 ≤ 2) → False := by omega
private theorem ar15_3_125 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬((r1 + (-1 * k) + r3) ≤ 1) → False := by omega
private theorem ar15_3_126 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_3_127 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r0 ≤ 0) → False := by omega
private theorem ar15_3_128 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_3_129 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
theorem u15_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (if (r0 ≤ 0) then (¬((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (if (r0 ≤ 1) then (if (((r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 0) then (((r1 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ ((r0 + (-1 * r1)) ≤ 0)))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p2 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p3 : Prop := (r0 ≤ 0)
  let p4 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p5 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p6 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p7 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p8 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p9 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p10 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p11 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p12 : Prop := (r2 ≤ 2)
  let p13 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p14 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p15 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p16 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p17 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p18 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p19 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p20 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p21 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p22 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p23 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p24 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p25 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p26 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p27 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p28 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p29 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p30 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p31 : Prop := (r0 ≤ 1)
  let p32 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p33 : Prop := (r1 ≤ 0)
  let p34 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p35 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p36 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p37 : Prop := ((r1 + (-1 * r3) + k) ≤ 1)
  let p38 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p39 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let b40 : Prop := ((¬p1) ∨ (p2))
  let b41 : Prop := ((p7) ∧ (¬p8))
  let b42 : Prop := ((p6) ∧ (b41))
  let b43 : Prop := ((p10) ∧ (¬p11))
  let b44 : Prop := ((p7) ∧ (b43))
  let b45 : Prop := ((p12) ∧ (¬p13) ∨ ¬(p12) ∧ (¬p14))
  let b46 : Prop := ((¬p11) ∧ (b45))
  let b47 : Prop := ((p9) ∧ (b44) ∨ ¬(p9) ∧ (b46))
  let b48 : Prop := ((p5) ∧ (b42) ∨ ¬(p5) ∧ (b47))
  let b49 : Prop := ((p4) ∧ (b48))
  let b50 : Prop := ((p16) ∧ (¬p17))
  let b51 : Prop := ((p15) ∧ (b50))
  let b52 : Prop := ((b49) ∨ (b51))
  let b53 : Prop := ((¬p19) ∨ (p20))
  let b54 : Prop := ((p18) ∧ (b53))
  let b55 : Prop := ((¬p23) ∨ (p24))
  let b56 : Prop := ((p22) ∧ (b55))
  let b57 : Prop := ((p21) ∧ (b56))
  let b58 : Prop := ((p29) ∧ (p30))
  let b59 : Prop := ((p27) ∧ (p28) ∨ ¬(p27) ∧ (b58))
  let b60 : Prop := ((¬p26) ∨ (b59))
  let b61 : Prop := ((p25) ∧ (b60))
  let b62 : Prop := ((p32) ∧ (¬p33))
  let b63 : Prop := ((p35) ∧ (¬p33))
  let b64 : Prop := ((p36) ∧ (¬p37) ∨ ¬(p36) ∧ (¬p14))
  let b65 : Prop := ((¬p33) ∧ (b64))
  let b66 : Prop := ((p34) ∧ (b63) ∨ ¬(p34) ∧ (b65))
  let b67 : Prop := ((p17) ∧ (b62) ∨ ¬(p17) ∧ (b66))
  let b68 : Prop := ((¬p38) ∧ (p39))
  let b69 : Prop := ((p31) ∧ (b67) ∨ ¬(p31) ∧ (b68))
  let b70 : Prop := ((b61) ∨ (b69))
  let b71 : Prop := ((b57) ∨ (b70))
  let b72 : Prop := ((b54) ∨ (b71))
  let b73 : Prop := ((p3) ∧ (¬b52) ∨ ¬(p3) ∧ (b72))
  let b74 : Prop := ((¬b40) ∨ (b73))
  simp only [ite_prop_iff_or]
  change b74
  apply Classical.byContradiction
  intro bad
  have c3 : b40 → p1 → ¬p2 → False := gateRule0 p1 p2
  have c7 : b42 → ¬p6 → False := gateRule14 p6 b41
  have c17 : p12 → p13 → b45 → False := gateRule15 p12 p13 p14
  have c21 : b46 → ¬b45 → False := gateRule16 p11 b45
  have c26 : ¬p9 → ¬b46 → b47 → False := gateRule17 p9 b44 b46
  have c28 : p5 → ¬b42 → b48 → False := gateRule18 p5 b42 b47
  have c30 : ¬p5 → ¬b47 → b48 → False := gateRule17 p5 b42 b47
  have c31 : b49 → ¬p4 → False := gateRule14 p4 b48
  have c32 : b49 → ¬b48 → False := gateRule19 p4 b48
  have c34 : b50 → ¬p16 → False := gateRule20 p16 p17
  have c38 : b51 → ¬b50 → False := gateRule19 p15 b50
  have c42 : b52 → ¬b49 → ¬b51 → False := gateRule21 b49 b51
  have c43 : ¬b53 → ¬p19 → False := gateRule9 p19 p20
  have c48 : ¬b54 → p18 → b53 → False := gateRule4 p18 b53
  have c49 : ¬b55 → ¬p23 → False := gateRule9 p23 p24
  have c54 : ¬b56 → p22 → b55 → False := gateRule4 p22 b55
  have c57 : ¬b57 → p21 → b56 → False := gateRule4 p21 b56
  have c65 : ¬b60 → ¬p26 → False := gateRule9 p26 b59
  have c70 : ¬b61 → p25 → b60 → False := gateRule4 p25 b60
  have c99 : ¬b70 → b61 → False := gateRule2 b61 b69
  have c102 : ¬b71 → b57 → False := gateRule2 b57 b70
  have c103 : ¬b71 → b70 → False := gateRule3 b57 b70
  have c105 : ¬b72 → b54 → False := gateRule2 b54 b71
  have c106 : ¬b72 → b71 → False := gateRule3 b54 b71
  have c108 : p3 → ¬b52 → ¬b73 → False := gateRule22 p3 b52 b72
  have c110 : ¬p3 → b72 → ¬b73 → False := gateRule12 p3 b52 b72
  have c112 : ¬b74 → ¬b40 → False := gateRule9 b40 b73
  have c113 : ¬b74 → b73 → False := gateRule10 b40 b73
  have c115 : b74 → False := bad
  have c116 : ¬p21 → ¬p25 → False := ar15_3_116 k r0 r1 r2 r3 dom
  have c117 : ¬p22 → ¬p18 → False := ar15_3_117 k r0 r1 r2 r3 dom
  have c118 : p23 → ¬p1 → False := ar15_3_118 k r0 r1 r2 r3 dom
  have c119 : p26 → ¬p1 → False := ar15_3_119 k r0 r1 r2 r3 dom
  have c120 : ¬p1 → p19 → False := ar15_3_120 k r0 r1 r2 r3 dom
  have c122 : p2 → p16 → False := ar15_3_122 k r0 r1 r2 r3 dom
  have c123 : p6 → False := ar15_3_123 k r0 r1 r2 r3 dom
  have c124 : p2 → ¬p12 → False := ar15_3_124 k r0 r1 r2 r3 dom
  have c125 : p2 → ¬p13 → False := ar15_3_125 k r0 r1 r2 r3 dom
  have c126 : p9 → False := ar15_3_126 k r0 r1 r2 r3 dom
  have c127 : p2 → ¬p3 → False := ar15_3_127 k r0 r1 r2 r3 dom
  have c128 : p4 → ¬p1 → False := ar15_3_128 k r0 r1 r2 r3 dom
  have c129 : p16 → ¬p1 → False := ar15_3_129 k r0 r1 r2 r3 dom
  have c130 : ¬b40 → False := by
    intro h0
    have w0 : ¬b74 := fun hh => c115 hh
    exact c112 w0 h0
  have c131 : b73 → False := by
    intro h0
    have w0 : ¬b74 := fun hh => c115 hh
    exact c113 w0 h0
  have c132 : b42 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c123 hh
    exact c7 h0 w0
  have c133 : p16 → False := by
    intro h0
    have w0 : b40 := Classical.byContradiction (fun hh => c130 hh)
    have w1 : ¬p2 := fun hh => c122 hh h0
    have w2 : p1 := Classical.byContradiction (fun hh => c129 h0 hh)
    exact c3 w0 w2 w1
  have c134 : b50 → False := by
    intro h0
    have w0 : ¬p16 := fun hh => c133 hh
    exact c34 h0 w0
  have c135 : b51 → False := by
    intro h0
    have w0 : ¬b50 := fun hh => c134 hh
    exact c38 h0 w0
  have c136 : b49 → False := by
    intro h0
    have w0 : ¬b42 := fun hh => c132 hh
    have w1 : b40 := Classical.byContradiction (fun hh => c130 hh)
    have w2 : ¬p9 := fun hh => c126 hh
    have w3 : p4 := Classical.byContradiction (fun hh => c31 h0 hh)
    have w4 : b48 := Classical.byContradiction (fun hh => c32 h0 hh)
    have w5 : p1 := Classical.byContradiction (fun hh => c128 w3 hh)
    have w6 : ¬p5 := fun hh => c28 hh w0 w4
    have w7 : p2 := Classical.byContradiction (fun hh => c3 w1 w5 hh)
    have w8 : b47 := Classical.byContradiction (fun hh => c30 w6 hh w4)
    have w9 : p12 := Classical.byContradiction (fun hh => c124 w7 hh)
    have w10 : p13 := Classical.byContradiction (fun hh => c125 w7 hh)
    have w11 : b46 := Classical.byContradiction (fun hh => c26 w2 hh w8)
    have w12 : ¬b45 := fun hh => c17 w9 w10 hh
    exact c21 w11 w12
  have c137 : b52 → False := by
    intro h0
    have w0 : ¬b49 := fun hh => c136 hh
    have w1 : ¬b51 := fun hh => c135 hh
    exact c42 h0 w0 w1
  have c138 : p3 → False := by
    intro h0
    have w0 : ¬b52 := fun hh => c137 hh
    have w1 : ¬b73 := fun hh => c131 hh
    exact c108 h0 w0 w1
  have c139 : b72 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c138 hh
    have w1 : ¬b73 := fun hh => c131 hh
    exact c110 w0 h0 w1
  have c140 : p2 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c138 hh
    exact c127 h0 w0
  have c141 : b54 → False := by
    intro h0
    have w0 : ¬b72 := fun hh => c139 hh
    exact c105 w0 h0
  have c142 : b71 → False := by
    intro h0
    have w0 : ¬b72 := fun hh => c139 hh
    exact c106 w0 h0
  have c143 : p1 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c140 hh
    have w1 : b40 := Classical.byContradiction (fun hh => c130 hh)
    exact c3 w1 h0 w0
  have c144 : b57 → False := by
    intro h0
    have w0 : ¬b71 := fun hh => c142 hh
    exact c102 w0 h0
  have c145 : b70 → False := by
    intro h0
    have w0 : ¬b71 := fun hh => c142 hh
    exact c103 w0 h0
  have c146 : p23 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c143 hh
    exact c118 h0 w0
  have c147 : p26 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c143 hh
    exact c119 h0 w0
  have c148 : p19 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c143 hh
    exact c120 w0 h0
  have c150 : b61 → False := by
    intro h0
    have w0 : ¬b70 := fun hh => c145 hh
    exact c99 w0 h0
  have c152 : ¬b55 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c146 hh
    exact c49 h0 w0
  have c153 : ¬b60 → False := by
    intro h0
    have w0 : ¬p26 := fun hh => c147 hh
    exact c65 h0 w0
  have c154 : ¬b53 → False := by
    intro h0
    have w0 : ¬p19 := fun hh => c148 hh
    exact c43 h0 w0
  have c155 : p25 → False := by
    intro h0
    have w0 : ¬b61 := fun hh => c150 hh
    have w1 : b60 := Classical.byContradiction (fun hh => c153 hh)
    exact c70 w0 h0 w1
  have c156 : p18 → False := by
    intro h0
    have w0 : b53 := Classical.byContradiction (fun hh => c154 hh)
    have w1 : ¬b54 := fun hh => c141 hh
    exact c48 w1 h0 w0
  have c157 : ¬p21 → False := by
    intro h0
    have w0 : ¬p25 := fun hh => c155 hh
    exact c116 h0 w0
  have c158 : ¬p22 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c156 hh
    exact c117 h0 w0
  have c159 : b56 → False := by
    intro h0
    have w0 : p21 := Classical.byContradiction (fun hh => c157 hh)
    have w1 : ¬b57 := fun hh => c144 hh
    exact c57 w1 w0 h0
  have c160 : False := by
    have w0 : ¬b56 := fun hh => c159 hh
    have w1 : p22 := Classical.byContradiction (fun hh => c158 hh)
    have w2 : b55 := Classical.byContradiction (fun hh => c152 hh)
    exact c54 w0 w1 w2
  exact c160

private theorem ar15_4_226 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar15_4_227 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar15_4_231 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ((r0 + (3 * r2)) ≤ 4) → ¬((k + (2 * r2) + (-1 * r3)) ≤ 3) → False := by omega
private theorem ar15_4_233 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
theorem u15_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 1)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r1 + r0 + (-1 * r2)) ≤ 1)) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3)) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 2)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p2 : Prop := (r0 ≤ 0)
  let p3 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p4 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p5 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p6 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p7 : Prop := (r2 ≤ 2)
  let p8 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p9 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p10 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p11 : Prop := (r1 ≤ 1)
  let p12 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p13 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p14 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p15 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p16 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p17 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p19 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p20 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p21 : Prop := ((k + r1 + r0 + (-1 * r2)) ≤ 1)
  let p22 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p23 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p24 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5)
  let p25 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p26 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p27 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p28 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p29 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p30 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p31 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p32 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p33 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p34 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p35 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p36 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p37 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p38 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p39 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p40 : Prop := ((r1 + r2 + (-1 * k)) ≤ 0)
  let p41 : Prop := ((r1 + (-1 * k) + r3) ≤ 2)
  let p42 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p43 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let b44 : Prop := ((¬p6) ∧ (¬p7))
  let b45 : Prop := ((¬p5) ∧ (b44))
  let b46 : Prop := ((¬p4) ∧ (b45))
  let b47 : Prop := ((p3) ∧ (b46))
  let b48 : Prop := ((¬p11) ∧ (¬p12))
  let b49 : Prop := ((¬p10) ∧ (b48))
  let b50 : Prop := ((¬p9) ∧ (b49))
  let b51 : Prop := ((p8) ∧ (b50))
  let b52 : Prop := ((b47) ∨ (b51))
  let b53 : Prop := ((p2) ∧ (b52))
  let b54 : Prop := ((¬p15) ∨ (p16))
  let b55 : Prop := ((p14) ∧ (b54))
  let b56 : Prop := ((p13) ∧ (b55))
  let b57 : Prop := ((¬p18) ∨ (¬p19))
  let b58 : Prop := ((p13) ∧ (¬p17) ∨ ¬(p13) ∧ (b57))
  let b59 : Prop := ((p14) ∧ (p21))
  let b60 : Prop := ((p20) ∧ (b59))
  let b61 : Prop := ((¬p23) ∨ (p24))
  let b62 : Prop := ((p22) ∧ (b61))
  let b63 : Prop := ((p13) ∧ (b62))
  let b64 : Prop := ((p20) ∧ (p1))
  let b65 : Prop := ((p14) ∧ (p25))
  let b66 : Prop := ((¬p28) ∧ (¬p7))
  let b67 : Prop := ((¬p27) ∧ (b66))
  let b68 : Prop := ((¬p26) ∧ (b67))
  let b69 : Prop := ((p3) ∧ (b68))
  let b70 : Prop := ((¬p2) ∧ (¬p12))
  let b71 : Prop := ((¬p30) ∧ (b70))
  let b72 : Prop := ((¬p29) ∧ (b71))
  let b73 : Prop := ((p8) ∧ (b72))
  let b74 : Prop := ((b69) ∨ (b73))
  let b75 : Prop := ((p11) ∧ (b74))
  let b76 : Prop := ((p31) ∧ (¬p32))
  let b77 : Prop := ((p27) ∧ (b76))
  let b78 : Prop := ((p34) ∧ (¬p28))
  let b79 : Prop := ((p31) ∧ (b78))
  let b80 : Prop := ((p7) ∧ (¬p35) ∨ ¬(p7) ∧ (¬p36))
  let b81 : Prop := ((¬p28) ∧ (b80))
  let b82 : Prop := ((p33) ∧ (b79) ∨ ¬(p33) ∧ (b81))
  let b83 : Prop := ((p26) ∧ (b77) ∨ ¬(p26) ∧ (b82))
  let b84 : Prop := ((p3) ∧ (b83))
  let b85 : Prop := ((p37) ∧ (¬p29))
  let b86 : Prop := ((p8) ∧ (b85))
  let b87 : Prop := ((b84) ∨ (b86))
  let b88 : Prop := ((¬p15) ∧ (¬p18))
  let b89 : Prop := ((p13) ∧ (b88))
  let b90 : Prop := ((p11) ∧ (b87) ∨ ¬(p11) ∧ (b89))
  let b91 : Prop := ((p31) ∧ (¬p38))
  let b92 : Prop := ((p5) ∧ (b91))
  let b93 : Prop := ((p40) ∧ (¬p6))
  let b94 : Prop := ((p31) ∧ (b93))
  let b95 : Prop := ((p7) ∧ (¬p41) ∨ ¬(p7) ∧ (¬p42))
  let b96 : Prop := ((¬p6) ∧ (b95))
  let b97 : Prop := ((p39) ∧ (b94) ∨ ¬(p39) ∧ (b96))
  let b98 : Prop := ((p4) ∧ (b92) ∨ ¬(p4) ∧ (b97))
  let b99 : Prop := ((p3) ∧ (b98))
  let b100 : Prop := ((p43) ∧ (¬p9))
  let b101 : Prop := ((p8) ∧ (b100))
  let b102 : Prop := ((b99) ∨ (b101))
  let b103 : Prop := ((p2) ∧ (b102))
  let b104 : Prop := ((b90) ∨ (b103))
  let b105 : Prop := ((b75) ∨ (b104))
  let b106 : Prop := ((¬b54) ∨ (b105))
  let b107 : Prop := ((b65) ∨ (b106))
  let b108 : Prop := ((b64) ∨ (b107))
  let b109 : Prop := ((b63) ∨ (b108))
  let b110 : Prop := ((b60) ∨ (b109))
  let b111 : Prop := ((b58) ∨ (b110))
  let b112 : Prop := ((b56) ∨ (b111))
  let b113 : Prop := ((b53) ∨ (b112))
  let b114 : Prop := ((p1) ∨ (b113))
  simp only [ite_prop_iff_or]
  change b114
  apply Classical.byContradiction
  intro bad
  have c33 : b54 → p15 → ¬p16 → False := gateRule0 p15 p16
  have c40 : ¬b57 → ¬p18 → False := gateRule11 p18 p19
  have c45 : ¬p13 → b57 → ¬b58 → False := gateRule12 p13 p17 b57
  have c139 : ¬b88 → ¬p15 → ¬p18 → False := gateRule13 p15 p18
  have c142 : ¬b89 → p13 → b88 → False := gateRule4 p13 b88
  have c145 : ¬p11 → b89 → ¬b90 → False := gateRule8 p11 b87 b89
  have c189 : ¬b104 → b90 → False := gateRule2 b90 b103
  have c193 : ¬b105 → b104 → False := gateRule3 b75 b104
  have c195 : ¬b106 → ¬b54 → False := gateRule9 b54 b105
  have c196 : ¬b106 → b105 → False := gateRule10 b54 b105
  have c199 : ¬b107 → b106 → False := gateRule3 b65 b106
  have c202 : ¬b108 → b107 → False := gateRule3 b64 b107
  have c205 : ¬b109 → b108 → False := gateRule3 b63 b108
  have c208 : ¬b110 → b109 → False := gateRule3 b60 b109
  have c210 : ¬b111 → b58 → False := gateRule2 b58 b110
  have c211 : ¬b111 → b110 → False := gateRule3 b58 b110
  have c214 : ¬b112 → b111 → False := gateRule3 b56 b111
  have c217 : ¬b113 → b112 → False := gateRule3 b53 b112
  have c219 : ¬b114 → p1 → False := gateRule2 p1 b113
  have c220 : ¬b114 → b113 → False := gateRule3 p1 b113
  have c222 : b114 → False := bad
  have c226 : p11 → p13 → False := ar15_4_226 k r0 r1 r2 r3 dom
  have c227 : p16 → p13 → False := ar15_4_227 k r0 r1 r2 r3 dom
  have c231 : p18 → p16 → ¬p1 → False := ar15_4_231 k r0 r1 r2 r3 dom
  have c233 : ¬p15 → p18 → False := ar15_4_233 k r0 r1 r2 r3 dom
  have c234 : p1 → False := by
    intro h0
    have w0 : ¬b114 := fun hh => c222 hh
    exact c219 w0 h0
  have c235 : b113 → False := by
    intro h0
    have w0 : ¬b114 := fun hh => c222 hh
    exact c220 w0 h0
  have c238 : b112 → False := by
    intro h0
    have w0 : ¬b113 := fun hh => c235 hh
    exact c217 w0 h0
  have c240 : b111 → False := by
    intro h0
    have w0 : ¬b112 := fun hh => c238 hh
    exact c214 w0 h0
  have c241 : b58 → False := by
    intro h0
    have w0 : ¬b111 := fun hh => c240 hh
    exact c210 w0 h0
  have c242 : b110 → False := by
    intro h0
    have w0 : ¬b111 := fun hh => c240 hh
    exact c211 w0 h0
  have c244 : b109 → False := by
    intro h0
    have w0 : ¬b110 := fun hh => c242 hh
    exact c208 w0 h0
  have c246 : b108 → False := by
    intro h0
    have w0 : ¬b109 := fun hh => c244 hh
    exact c205 w0 h0
  have c247 : b107 → False := by
    intro h0
    have w0 : ¬b108 := fun hh => c246 hh
    exact c202 w0 h0
  have c249 : b106 → False := by
    intro h0
    have w0 : ¬b107 := fun hh => c247 hh
    exact c199 w0 h0
  have c250 : ¬b54 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c249 hh
    exact c195 w0 h0
  have c251 : b105 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c249 hh
    exact c196 w0 h0
  have c253 : b104 → False := by
    intro h0
    have w0 : ¬b105 := fun hh => c251 hh
    exact c193 w0 h0
  have c254 : b90 → False := by
    intro h0
    have w0 : ¬b104 := fun hh => c253 hh
    exact c189 w0 h0
  have c256 : p18 → p16 → False := by
    intro h0 h1
    have w0 : ¬p1 := fun hh => c234 hh
    exact c231 h0 h1 w0
  have c258 : p13 → b88 → False := by
    intro h0 h1
    have w0 : ¬b90 := fun hh => c254 hh
    have w1 : b89 := Classical.byContradiction (fun hh => c142 hh h0 h1)
    have w2 : ¬p11 := fun hh => c226 hh h0
    exact c145 w2 w1 w0
  have c259 : ¬p15 → False := by
    intro h0
    have w0 : ¬b58 := fun hh => c241 hh
    have w1 : ¬p18 := fun hh => c233 h0 hh
    have w2 : b57 := Classical.byContradiction (fun hh => c40 hh w1)
    have w3 : b88 := Classical.byContradiction (fun hh => c139 hh h0 w1)
    have w4 : p13 := Classical.byContradiction (fun hh => c45 hh w2 w0)
    exact c258 w4 w3
  have c260 : ¬p16 → False := by
    intro h0
    have w0 : p15 := Classical.byContradiction (fun hh => c259 hh)
    have w1 : b54 := Classical.byContradiction (fun hh => c250 hh)
    exact c33 w1 w0 h0
  have c262 : p13 → False := by
    intro h0
    have w0 : p16 := Classical.byContradiction (fun hh => c260 hh)
    exact c227 w0 h0
  have c264 : p18 → False := by
    intro h0
    have w0 : p16 := Classical.byContradiction (fun hh => c260 hh)
    exact c256 h0 w0
  have c266 : b57 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c262 hh
    have w1 : ¬b58 := fun hh => c241 hh
    exact c45 w0 h0 w1
  have c272 : False := by
    have w0 : ¬b57 := fun hh => c266 hh
    have w1 : ¬p18 := fun hh => c264 hh
    exact c40 w0 w1
  exact c272

private theorem ar15_5_369 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -1) → ¬((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar15_5_370 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_5_371 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬((r0 + (3 * r2)) ≤ 7) → False := by omega
private theorem ar15_5_372 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_5_373 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_5_376 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → (r2 ≤ 1) → False := by omega
private theorem ar15_5_380 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → ¬((r0 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar15_5_381 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_5_385 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((r0 + (-1 * r1)) ≤ -2) → ¬((k + (2 * r1) + (-1 * r3)) ≤ 3) → False := by omega
private theorem ar15_5_387 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -1) → ¬((r0 + (-1 * r1)) ≤ -2) → ¬((r2 + (-1 * r0)) ≤ 1) → False := by omega
private theorem ar15_5_389 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 4) → ¬(r0 ≤ 0) → False := by omega
private theorem ar15_5_392 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → ((r0 + (3 * r2)) ≤ 4) → False := by omega
theorem u15_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r1) + (-1 * r3)) ≤ 3)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r2 + (-1 * r1)) ≤ 1)) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r1)) ≤ 4))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 2)) ∨ (((2 * k) + r2 + r3 + (-2 * r1)) ≤ 5))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 7))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (((r2 + r1 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else (if ((r2 + r1 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r2 + r1 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if (r1 ≤ 2) then (¬((r2 + (-1 * k) + r3) ≤ 2)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0))))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r2 + r0 + (-1 * r1)) ≤ 1)) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + r1 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬(r1 ≤ 2))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r2 ≤ 1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r1 + k + r3) % 2) = 0)) ∧ (¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r1 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2)))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p2 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p3 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p4 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p5 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p6 : Prop := ((k + r0 + r2 + (-1 * r1)) ≤ 1)
  let p7 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p8 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p9 : Prop := ((r0 + (3 * r1)) ≤ 4)
  let p10 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p11 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 2)
  let p12 : Prop := (((2 * k) + r2 + r3 + (-2 * r1)) ≤ 5)
  let p13 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p14 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p15 : Prop := ((r0 + (3 * r2)) ≤ 7)
  let p16 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p17 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p19 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p20 : Prop := (r0 ≤ 0)
  let p21 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p22 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p23 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p24 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p25 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p26 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p27 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p28 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p30 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p31 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p32 : Prop := ((r2 + r1 + (-1 * k)) ≤ 0)
  let p33 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p34 : Prop := (r1 ≤ 2)
  let p35 : Prop := ((r2 + (-1 * k) + r3) ≤ 2)
  let p36 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)
  let p37 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p38 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p39 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p40 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p41 : Prop := ((r1 + r2 + (-1 * k)) ≤ 0)
  let p42 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p43 : Prop := (r2 ≤ 3)
  let p44 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p45 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p46 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p47 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p48 : Prop := ((k + r2 + r0 + (-1 * r1)) ≤ 1)
  let p49 : Prop := (r2 ≤ 1)
  let p50 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p51 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p52 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p53 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p54 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p55 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p56 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p57 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p58 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p59 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p60 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p61 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p62 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p63 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p64 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p65 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p66 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p67 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p68 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p69 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p70 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p71 : Prop := (r2 ≤ 2)
  let p72 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p73 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p74 : Prop := (r1 ≤ 0)
  let p75 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p76 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p77 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let b78 : Prop := ((p2) ∧ (p3))
  let b79 : Prop := ((p5) ∧ (p6))
  let b80 : Prop := ((p4) ∧ (b79))
  let b81 : Prop := ((¬p8) ∨ (p9))
  let b82 : Prop := ((p5) ∧ (b81))
  let b83 : Prop := ((p4) ∧ (b82))
  let b84 : Prop := ((p7) ∧ (b83))
  let b85 : Prop := ((¬p11) ∨ (p12))
  let b86 : Prop := ((p10) ∧ (b85))
  let b87 : Prop := ((p7) ∧ (b86))
  let b88 : Prop := ((¬p14) ∨ (p15))
  let b89 : Prop := ((p13) ∧ (b88))
  let b90 : Prop := ((¬p18) ∨ (¬p19))
  let b91 : Prop := ((p16) ∧ (¬p17) ∨ ¬(p16) ∧ (b90))
  let b92 : Prop := ((p22) ∧ (¬p23))
  let b93 : Prop := ((p21) ∧ (b92))
  let b94 : Prop := ((p4) ∧ (b93))
  let b95 : Prop := ((p24) ∧ (¬p25))
  let b96 : Prop := ((p21) ∧ (b95))
  let b97 : Prop := ((p13) ∧ (b96))
  let b98 : Prop := ((p29) ∧ (¬p30))
  let b99 : Prop := ((p28) ∧ (b98))
  let b100 : Prop := ((p32) ∧ (¬p33))
  let b101 : Prop := ((p29) ∧ (b100))
  let b102 : Prop := ((p34) ∧ (¬p35) ∨ ¬(p34) ∧ (¬p36))
  let b103 : Prop := ((¬p33) ∧ (b102))
  let b104 : Prop := ((p31) ∧ (b101) ∨ ¬(p31) ∧ (b103))
  let b105 : Prop := ((p27) ∧ (b99) ∨ ¬(p27) ∧ (b104))
  let b106 : Prop := ((p26) ∧ (b105))
  let b107 : Prop := ((p4) ∧ (b106))
  let b108 : Prop := ((p29) ∧ (¬p39))
  let b109 : Prop := ((p38) ∧ (b108))
  let b110 : Prop := ((p41) ∧ (¬p42))
  let b111 : Prop := ((p29) ∧ (b110))
  let b112 : Prop := ((p43) ∧ (¬p44) ∨ ¬(p43) ∧ (¬p45))
  let b113 : Prop := ((¬p42) ∧ (b112))
  let b114 : Prop := ((p40) ∧ (b111) ∨ ¬(p40) ∧ (b113))
  let b115 : Prop := ((p37) ∧ (b109) ∨ ¬(p37) ∧ (b114))
  let b116 : Prop := ((p26) ∧ (b115))
  let b117 : Prop := ((p13) ∧ (b116))
  let b118 : Prop := ((b107) ∨ (b117))
  let b119 : Prop := ((b97) ∨ (b118))
  let b120 : Prop := ((b94) ∨ (b119))
  let b121 : Prop := ((p20) ∧ (b120))
  let b122 : Prop := ((¬p46) ∨ (p47))
  let b123 : Prop := ((p5) ∧ (p48))
  let b124 : Prop := ((p2) ∧ (b123))
  let b125 : Prop := ((p29) ∧ (¬p52))
  let b126 : Prop := ((p51) ∧ (b125))
  let b127 : Prop := ((p54) ∧ (¬p55))
  let b128 : Prop := ((p29) ∧ (b127))
  let b129 : Prop := ((p34) ∧ (¬p56) ∨ ¬(p34) ∧ (¬p57))
  let b130 : Prop := ((¬p55) ∧ (b129))
  let b131 : Prop := ((p53) ∧ (b128) ∨ ¬(p53) ∧ (b130))
  let b132 : Prop := ((p50) ∧ (b126) ∨ ¬(p50) ∧ (b131))
  let b133 : Prop := ((p26) ∧ (b132))
  let b134 : Prop := ((p58) ∧ (¬p59))
  let b135 : Prop := ((p21) ∧ (b134))
  let b136 : Prop := ((b133) ∨ (b135))
  let b137 : Prop := ((¬p63) ∨ (¬p64))
  let b138 : Prop := ((p18) ∧ (¬p62) ∨ ¬(p18) ∧ (b137))
  let b139 : Prop := ((¬p67) ∨ (¬p68))
  let b140 : Prop := ((p65) ∧ (¬p66) ∨ ¬(p65) ∧ (b139))
  let b141 : Prop := ((p61) ∧ (b138) ∨ ¬(p61) ∧ (b140))
  let b142 : Prop := ((p60) ∧ (b141))
  let b143 : Prop := ((¬p8) ∧ (¬p70))
  let b144 : Prop := ((p69) ∧ (b143))
  let b145 : Prop := ((p7) ∧ (b144))
  let b146 : Prop := ((b142) ∨ (b145))
  let b147 : Prop := ((p49) ∧ (b136) ∨ ¬(p49) ∧ (b146))
  let b148 : Prop := ((p71) ∧ (¬p49))
  let b149 : Prop := ((¬p38) ∧ (¬p42))
  let b150 : Prop := ((p37) ∧ (b148) ∨ ¬(p37) ∧ (b149))
  let b151 : Prop := ((p26) ∧ (b150))
  let b152 : Prop := ((p13) ∧ (b151))
  let b153 : Prop := ((p72) ∧ (¬p30))
  let b154 : Prop := ((¬p73) ∧ (¬p74))
  let b155 : Prop := ((p25) ∧ (b153) ∨ ¬(p25) ∧ (b154))
  let b156 : Prop := ((p21) ∧ (b155))
  let b157 : Prop := ((p13) ∧ (b156))
  let b158 : Prop := ((¬p33) ∧ (¬p34))
  let b159 : Prop := ((¬p28) ∧ (b158))
  let b160 : Prop := ((¬p27) ∧ (b159))
  let b161 : Prop := ((p26) ∧ (b160))
  let b162 : Prop := ((p4) ∧ (b161))
  let b163 : Prop := ((¬p49) ∧ (¬p76))
  let b164 : Prop := ((¬p75) ∧ (b163))
  let b165 : Prop := ((¬p23) ∧ (b164))
  let b166 : Prop := ((p21) ∧ (b165))
  let b167 : Prop := ((p4) ∧ (b166))
  let b168 : Prop := ((b162) ∨ (b167))
  let b169 : Prop := ((b157) ∨ (b168))
  let b170 : Prop := ((b152) ∨ (b169))
  let b171 : Prop := ((p20) ∧ (b170))
  let b172 : Prop := ((¬p55) ∧ (¬p34))
  let b173 : Prop := ((¬p51) ∧ (b172))
  let b174 : Prop := ((¬p50) ∧ (b173))
  let b175 : Prop := ((p26) ∧ (b174))
  let b176 : Prop := ((¬p20) ∧ (¬p76))
  let b177 : Prop := ((¬p77) ∧ (b176))
  let b178 : Prop := ((¬p59) ∧ (b177))
  let b179 : Prop := ((p21) ∧ (b178))
  let b180 : Prop := ((b175) ∨ (b179))
  let b181 : Prop := ((p49) ∧ (b180))
  let b182 : Prop := ((b171) ∨ (b181))
  let b183 : Prop := ((b147) ∨ (b182))
  let b184 : Prop := ((b124) ∨ (b183))
  let b185 : Prop := ((¬b122) ∨ (b184))
  let b186 : Prop := ((b121) ∨ (b185))
  let b187 : Prop := ((b91) ∨ (b186))
  let b188 : Prop := ((b89) ∨ (b187))
  let b189 : Prop := ((b87) ∨ (b188))
  let b190 : Prop := ((b84) ∨ (b189))
  let b191 : Prop := ((b80) ∨ (b190))
  let b192 : Prop := ((b78) ∨ (b191))
  let b193 : Prop := ((p1) ∨ (b192))
  simp only [ite_prop_iff_or]
  change b193
  apply Classical.byContradiction
  intro bad
  have c3 : ¬b78 → p2 → p3 → False := gateRule4 p2 p3
  have c31 : ¬b88 → ¬p14 → False := gateRule9 p14 p15
  have c32 : ¬b88 → p15 → False := gateRule10 p14 p15
  have c36 : ¬b89 → p13 → b88 → False := gateRule4 p13 b88
  have c37 : ¬b90 → ¬p18 → False := gateRule11 p18 p19
  have c42 : ¬p16 → b90 → ¬b91 → False := gateRule12 p16 p17 b90
  have c142 : b122 → p46 → ¬p47 → False := gateRule0 p46 p47
  have c211 : ¬b143 → ¬p8 → ¬p70 → False := gateRule13 p8 p70
  have c214 : ¬b144 → p69 → b143 → False := gateRule4 p69 b143
  have c217 : ¬b145 → p7 → b144 → False := gateRule4 p7 b144
  have c219 : ¬b146 → b145 → False := gateRule3 b142 b145
  have c223 : ¬p49 → b146 → ¬b147 → False := gateRule8 p49 b136 b146
  have c332 : ¬b183 → b147 → False := gateRule2 b147 b182
  have c336 : ¬b184 → b183 → False := gateRule3 b124 b183
  have c338 : ¬b185 → ¬b122 → False := gateRule9 b122 b184
  have c339 : ¬b185 → b184 → False := gateRule10 b122 b184
  have c342 : ¬b186 → b185 → False := gateRule3 b121 b185
  have c344 : ¬b187 → b91 → False := gateRule2 b91 b186
  have c345 : ¬b187 → b186 → False := gateRule3 b91 b186
  have c347 : ¬b188 → b89 → False := gateRule2 b89 b187
  have c348 : ¬b188 → b187 → False := gateRule3 b89 b187
  have c351 : ¬b189 → b188 → False := gateRule3 b87 b188
  have c354 : ¬b190 → b189 → False := gateRule3 b84 b189
  have c357 : ¬b191 → b190 → False := gateRule3 b80 b190
  have c359 : ¬b192 → b78 → False := gateRule2 b78 b191
  have c360 : ¬b192 → b191 → False := gateRule3 b78 b191
  have c363 : ¬b193 → b192 → False := gateRule3 p1 b192
  have c365 : b193 → False := bad
  have c369 : ¬p13 → ¬p69 → False := ar15_5_369 k r0 r1 r2 r3 dom
  have c370 : ¬p46 → p14 → False := ar15_5_370 k r0 r1 r2 r3 dom
  have c371 : p47 → ¬p15 → False := ar15_5_371 k r0 r1 r2 r3 dom
  have c372 : p8 → ¬p46 → False := ar15_5_372 k r0 r1 r2 r3 dom
  have c373 : p70 → ¬p46 → False := ar15_5_373 k r0 r1 r2 r3 dom
  have c376 : p16 → p49 → False := ar15_5_376 k r0 r1 r2 r3 dom
  have c380 : p16 → ¬p7 → False := ar15_5_380 k r0 r1 r2 r3 dom
  have c381 : p18 → ¬p46 → False := ar15_5_381 k r0 r1 r2 r3 dom
  have c385 : p20 → p18 → ¬p16 → ¬p3 → False := ar15_5_385 k r0 r1 r2 r3 dom
  have c387 : ¬p13 → ¬p16 → ¬p2 → False := ar15_5_387 k r0 r1 r2 r3 dom
  have c389 : p47 → ¬p20 → False := ar15_5_389 k r0 r1 r2 r3 dom
  have c392 : p16 → p47 → False := ar15_5_392 k r0 r1 r2 r3 dom
  have c394 : b192 → False := by
    intro h0
    have w0 : ¬b193 := fun hh => c365 hh
    exact c363 w0 h0
  have c395 : b78 → False := by
    intro h0
    have w0 : ¬b192 := fun hh => c394 hh
    exact c359 w0 h0
  have c396 : b191 → False := by
    intro h0
    have w0 : ¬b192 := fun hh => c394 hh
    exact c360 w0 h0
  have c398 : b190 → False := by
    intro h0
    have w0 : ¬b191 := fun hh => c396 hh
    exact c357 w0 h0
  have c400 : b189 → False := by
    intro h0
    have w0 : ¬b190 := fun hh => c398 hh
    exact c354 w0 h0
  have c402 : b188 → False := by
    intro h0
    have w0 : ¬b189 := fun hh => c400 hh
    exact c351 w0 h0
  have c403 : b89 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c402 hh
    exact c347 w0 h0
  have c404 : b187 → False := by
    intro h0
    have w0 : ¬b188 := fun hh => c402 hh
    exact c348 w0 h0
  have c405 : b91 → False := by
    intro h0
    have w0 : ¬b187 := fun hh => c404 hh
    exact c344 w0 h0
  have c406 : b186 → False := by
    intro h0
    have w0 : ¬b187 := fun hh => c404 hh
    exact c345 w0 h0
  have c408 : b185 → False := by
    intro h0
    have w0 : ¬b186 := fun hh => c406 hh
    exact c342 w0 h0
  have c409 : ¬b122 → False := by
    intro h0
    have w0 : ¬b185 := fun hh => c408 hh
    exact c338 w0 h0
  have c410 : b184 → False := by
    intro h0
    have w0 : ¬b185 := fun hh => c408 hh
    exact c339 w0 h0
  have c412 : b183 → False := by
    intro h0
    have w0 : ¬b184 := fun hh => c410 hh
    exact c336 w0 h0
  have c413 : b147 → False := by
    intro h0
    have w0 : ¬b183 := fun hh => c412 hh
    exact c332 w0 h0
  have c419 : ¬p46 → ¬b145 → False := by
    intro h0 h1
    have w0 : ¬b89 := fun hh => c403 hh
    have w1 : ¬b91 := fun hh => c405 hh
    have w2 : ¬p14 := fun hh => c370 h0 hh
    have w3 : ¬p8 := fun hh => c372 hh h0
    have w4 : ¬p70 := fun hh => c373 hh h0
    have w5 : ¬p18 := fun hh => c381 hh h0
    have w6 : b88 := Classical.byContradiction (fun hh => c31 hh w2)
    have w7 : b143 := Classical.byContradiction (fun hh => c211 hh w3 w4)
    have w8 : b90 := Classical.byContradiction (fun hh => c37 hh w5)
    have w9 : ¬p13 := fun hh => c36 w0 hh w6
    have w10 : p16 := Classical.byContradiction (fun hh => c42 hh w8 w1)
    have w11 : p69 := Classical.byContradiction (fun hh => c369 w9 hh)
    have w12 : p7 := Classical.byContradiction (fun hh => c380 w10 hh)
    have w13 : b144 := Classical.byContradiction (fun hh => c214 hh w11 w7)
    exact c217 h1 w12 w13
  have c420 : p47 → False := by
    intro h0
    have w0 : ¬b91 := fun hh => c405 hh
    have w1 : ¬b89 := fun hh => c403 hh
    have w2 : ¬b78 := fun hh => c395 hh
    have w3 : p15 := Classical.byContradiction (fun hh => c371 h0 hh)
    have w4 : p20 := Classical.byContradiction (fun hh => c389 h0 hh)
    have w5 : ¬p16 := fun hh => c392 hh h0
    have w6 : b88 := Classical.byContradiction (fun hh => c32 hh w3)
    have w7 : ¬b90 := fun hh => c42 w5 hh w0
    have w8 : ¬p13 := fun hh => c36 w1 hh w6
    have w9 : p18 := Classical.byContradiction (fun hh => c37 w7 hh)
    have w10 : p2 := Classical.byContradiction (fun hh => c387 w8 w5 hh)
    have w11 : p3 := Classical.byContradiction (fun hh => c385 w4 w9 w5 hh)
    exact c3 w2 w10 w11
  have c421 : p46 → False := by
    intro h0
    have w0 : ¬p47 := fun hh => c420 hh
    have w1 : b122 := Classical.byContradiction (fun hh => c409 hh)
    exact c142 w1 h0 w0
  have c426 : p18 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c421 hh
    exact c381 h0 w0
  have c427 : ¬b145 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c421 hh
    exact c419 w0 h0
  have c431 : ¬b90 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c426 hh
    exact c37 h0 w0
  have c434 : ¬b146 → False := by
    intro h0
    have w0 : b145 := Classical.byContradiction (fun hh => c427 hh)
    exact c219 h0 w0
  have c436 : ¬p16 → False := by
    intro h0
    have w0 : b90 := Classical.byContradiction (fun hh => c431 hh)
    have w1 : ¬b91 := fun hh => c405 hh
    exact c42 h0 w0 w1
  have c440 : ¬p49 → False := by
    intro h0
    have w0 : b146 := Classical.byContradiction (fun hh => c434 hh)
    have w1 : ¬b147 := fun hh => c413 hh
    exact c223 h0 w0 w1
  have c447 : False := by
    have w0 : p16 := Classical.byContradiction (fun hh => c436 hh)
    have w1 : p49 := Classical.byContradiction (fun hh => c440 hh)
    exact c376 w0 w1
  exact c447

private theorem ar15_6_1299 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar15_6_1304 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar15_6_1305 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + r0 + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar15_6_1307 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_6_1308 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (3 * r2)) ≤ 4) → ((k + (2 * r2) + (-1 * r3)) ≤ 3) → False := by omega
private theorem ar15_6_1309 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5) → False := by omega
private theorem ar15_6_1310 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar15_6_1311 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar15_6_1312 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1313 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_6_1314 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar15_6_1315 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar15_6_1316 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_6_1319 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar15_6_1320 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → (((r1 + r2 + k + r3) % 2) = 0) → False := by omega
private theorem ar15_6_1321 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar15_6_1323 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r1 ≤ 1) → False := by omega
private theorem ar15_6_1326 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((r0 + (3 * r2)) ≤ 5) → False := by omega
private theorem ar15_6_1328 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar15_6_1330 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r2)) ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1331 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r1)) ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1332 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1333 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1336 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ((r1 + (-1 * k) + r3) ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar15_6_1337 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1) → False := by omega
private theorem ar15_6_1342 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + k + r2 + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar15_6_1347 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar15_6_1348 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2) ≥ 2) → False := by omega
private theorem ar15_6_1349 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar15_6_1350 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -2) → (r0 ≤ 0) → ¬(((r0 + r2 + k + r3) % 2) = 0) → False := by omega
private theorem ar15_6_1351 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar15_6_1354 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((r0 + r2 + r3 + k) % 2) = 0) → (r1 ≤ 1) → False := by omega
private theorem ar15_6_1356 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → (r0 ≤ 0) → False := by omega
private theorem ar15_6_1357 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2) → (r2 ≤ 1) → False := by omega
private theorem ar15_6_1358 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → (r2 ≤ 1) → False := by omega
private theorem ar15_6_1360 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 2) → ((k + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar15_6_1361 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → ((k + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar15_6_1362 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r3)) ≤ 0) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar15_6_1365 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r2 + k + r3) % 2) = 0) → False := by omega
theorem u15_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ (¬((((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (¬(((2 * r1) + r2) ≤ 3)) else (((k + r1 + (-1 * r2)) ≤ 2) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (if (((2 * r2) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ 1)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + k + (-1 * r2)) ≤ -1))) else (((k + (-1 * r1)) ≤ -1) ∨ ((((2 * r2) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + r2 + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ 1)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -1))))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)))))) else (((r0 + (3 * r2)) ≤ 5) ∨ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))))) ∧ (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 1) then (¬(((2 * r2) + r1) ≤ 3)) else (((k + r2 + (-1 * r1)) ≤ 2) ∧ (¬((k + (2 * r0) + (-1 * r1)) ≤ 1))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 2)) else (((k + r1 + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 ≤ 1) ∨ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∨ (¬((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 1)))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 1)) ∧ (¬((r2 + r1) ≥ 2)) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 1)) ∧ (¬((r2 + r1 + k + (-1 * r3)) ≤ -1))))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + k + r1 + r3) % 2) = 0) then (if (((2 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + k + (-1 * r1)) ≤ 1)) ∧ (¬((r2 + r1) ≥ 2)) ∧ (¬((r2 + k + (-1 * r1)) ≤ -1))) else (((k + (-1 * r2)) ≤ -1) ∨ ((((2 * r1) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r2 + k + r1 + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r2) + k + (-1 * r1)) ≤ 1)) ∧ (¬((r2 + k + r1 + (-1 * r3)) ≤ -1))))) else ((¬((r2 + k + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 8))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r1)) ≤ 5))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))) ∨ (((k + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + k + r1 + r3) % 2) = 0) then (((r2 + k + r1 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 3) then (((2 * r2) + (-1 * k) + r1) ≤ 2) else ((¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + k + (-1 * r1)) ≤ -1)) ∨ (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if ((r2 + k + r1 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (((r2 + r1 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r2) + (-1 * r3)) ≤ 3) then (((2 * r2) + (-1 * r1) + k) ≤ 2) else ((¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∨ (¬((r1 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if ((r2 + r1 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))))) ∧ ((((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r2 + (-1 * r1)) ≤ 1)) ∨ (if (r0 ≤ 0) then (((k + (-1 * r1)) ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1)) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1))) ∧ (if (r0 ≤ 0) then (¬((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9) then (((2 * r0) + r3 + (-1 * r1)) ≤ 3) else (((k + (2 * r0) + (-1 * r2)) ≤ 4) ∧ (((2 * r0) + (-1 * r1)) ≤ 0))))) ∨ (if (r0 ≤ 1) then (if (((r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 0) then (((r1 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ ((r0 + (-1 * r1)) ≤ 0))))) ∧ (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 1)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r1 + r0 + (-1 * r2)) ≤ 1)) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3)) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 1))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 2)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)))))) ∧ (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r1) + (-1 * r3)) ≤ 3)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r2 + (-1 * r1)) ≤ 1)) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∨ ((r0 + (3 * r1)) ≤ 4))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 2)) ∨ (((2 * k) + r2 + r3 + (-2 * r1)) ≤ 5))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 7))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (((r2 + r1 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else (if ((r2 + r1 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r2 + r1 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else ((¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (if (r1 ≤ 2) then (¬((r2 + (-1 * k) + r3) ≤ 2)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0))))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ ((k + r2 + r0 + (-1 * r1)) ≤ 1)) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + r1 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2)) ∧ (¬(r1 ≤ 2))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r2 ≤ 1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r1 + k + r3) % 2) = 0)) ∧ (¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r1 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2)))))))) ∨ ((r0 + (3 * r2)) ≤ 4)) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p2 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p3 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p5 : Prop := (((2 * r1) + r2) ≤ 3)
  let p6 : Prop := ((k + r1 + (-1 * r2)) ≤ 2)
  let p7 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p8 : Prop := (r0 ≤ 0)
  let p9 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p10 : Prop := (r2 ≤ 1)
  let p11 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p12 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 1)
  let p13 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p14 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p15 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p16 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p17 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p18 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p19 : Prop := ((r1 + r2) ≥ 2)
  let p20 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p21 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p22 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p23 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p24 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p26 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p27 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p28 : Prop := (((2 * r2) + (-1 * r3)) ≤ -1)
  let p29 : Prop := (((2 * r1) + k + (-1 * r2)) ≤ 1)
  let p30 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p31 : Prop := ((k + (-1 * r1)) ≤ -1)
  let p32 : Prop := (((2 * r2) + (-1 * r3)) ≤ 1)
  let p33 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 1)
  let p34 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p35 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p36 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p37 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p38 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p39 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p40 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p41 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p42 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p43 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p44 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p45 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p46 : Prop := (r1 ≤ 1)
  let p47 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p48 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p49 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p50 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p51 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p52 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p53 : Prop := (r2 ≤ 2)
  let p54 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p55 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p56 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p57 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p58 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p59 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p60 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p61 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p62 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 1)
  let p63 : Prop := (((2 * r2) + r1) ≤ 3)
  let p64 : Prop := ((k + r2 + (-1 * r1)) ≤ 2)
  let p65 : Prop := ((k + (2 * r0) + (-1 * r1)) ≤ 1)
  let p66 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p67 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -1)
  let p68 : Prop := (((2 * r1) + r2) ≤ 2)
  let p69 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p70 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p71 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p72 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 1)
  let p73 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p74 : Prop := ((r1 + (-1 * k)) ≤ -1)
  let p75 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p76 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 1)
  let p77 : Prop := ((r2 + r1) ≥ 2)
  let p78 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p79 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1)
  let p80 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p81 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ -1)
  let p82 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p83 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p84 : Prop := (((1 + r2 + k + r1 + r3) % 2) = 0)
  let p85 : Prop := (((2 * r1) + (-1 * r3)) ≤ -1)
  let p86 : Prop := (((2 * r2) + k + (-1 * r1)) ≤ 1)
  let p87 : Prop := ((r2 + k + (-1 * r1)) ≤ -1)
  let p88 : Prop := ((k + (-1 * r2)) ≤ -1)
  let p89 : Prop := (((2 * r1) + (-1 * r3)) ≤ 1)
  let p90 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ 1)
  let p91 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ -1)
  let p92 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p93 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p94 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p95 : Prop := ((r0 + (3 * r2)) ≤ 8)
  let p96 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p97 : Prop := ((r0 + (3 * r1)) ≤ 5)
  let p98 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p99 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p100 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p101 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p102 : Prop := (r1 ≤ 2)
  let p103 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p104 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p105 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p106 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p107 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p108 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p109 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p110 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p111 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p112 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p113 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p114 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p115 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p116 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p117 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p118 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p119 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p120 : Prop := (r1 ≤ 0)
  let p121 : Prop := (((2 * r2) + (-1 * k) + r1) ≤ 2)
  let p122 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p123 : Prop := ((r2 + k + r1 + (-1 * r3)) ≤ 0)
  let p124 : Prop := ((k + (-1 * r2)) ≤ 1)
  let p125 : Prop := (((2 * r2) + (-1 * r1) + k) ≤ 2)
  let p126 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p127 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p128 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p129 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p130 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p131 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p132 : Prop := ((r1 + r2) ≥ 0)
  let p133 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p134 : Prop := ((r1 + r2) ≥ -2)
  let p135 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p136 : Prop := ((k + r0 + r2 + (-1 * r1)) ≤ 1)
  let p137 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p138 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p139 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p140 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p141 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p142 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p143 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p144 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p145 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p146 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p147 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p148 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p149 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 9)
  let p150 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 3)
  let p151 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 4)
  let p152 : Prop := (((2 * r0) + (-1 * r1)) ≤ 0)
  let p153 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p154 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p155 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p156 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p157 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p158 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p159 : Prop := (r0 ≤ 1)
  let p160 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p161 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p162 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p163 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p164 : Prop := ((r1 + (-1 * r3) + k) ≤ 1)
  let p165 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p166 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p167 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p168 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p169 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p170 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p171 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p172 : Prop := ((k + r1 + r0 + (-1 * r2)) ≤ 1)
  let p173 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p174 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5)
  let p175 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p176 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p177 : Prop := ((r1 + r2 + (-1 * k)) ≤ 0)
  let p178 : Prop := ((r1 + (-1 * k) + r3) ≤ 2)
  let p179 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p180 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p181 : Prop := ((r0 + (3 * r1)) ≤ 4)
  let p182 : Prop := ((k + (-1 * r0) + r2 + (-1 * r3) + (-1 * r1)) ≤ 2)
  let p183 : Prop := (((2 * k) + r2 + r3 + (-2 * r1)) ≤ 5)
  let p184 : Prop := ((r0 + (3 * r2)) ≤ 7)
  let p185 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p186 : Prop := ((r2 + r1 + (-1 * k)) ≤ 0)
  let p187 : Prop := ((r2 + (-1 * k) + r3) ≤ 2)
  let p188 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)
  let p189 : Prop := (r2 ≤ 3)
  let p190 : Prop := ((k + r2 + r0 + (-1 * r1)) ≤ 1)
  let p191 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p192 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p193 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let b194 : Prop := ((p6) ∧ (¬p7))
  let b195 : Prop := ((p4) ∧ (¬p5) ∨ ¬(p4) ∧ (b194))
  let b196 : Prop := ((p3) ∧ (b195))
  let b197 : Prop := ((¬p11) ∨ (¬p12))
  let b198 : Prop := ((p10) ∨ (b197))
  let b199 : Prop := ((p9) ∧ (b198))
  let b200 : Prop := ((¬p19) ∧ (¬p20))
  let b201 : Prop := ((¬p18) ∧ (b200))
  let b202 : Prop := ((p17) ∧ (b201))
  let b203 : Prop := ((¬p18) ∧ (¬p24))
  let b204 : Prop := ((p23) ∧ (b203))
  let b205 : Prop := ((p17) ∧ (b204))
  let b206 : Prop := ((p22) ∧ (b205))
  let b207 : Prop := ((p21) ∨ (b206))
  let b208 : Prop := ((p16) ∧ (b202) ∨ ¬(p16) ∧ (b207))
  let b209 : Prop := ((¬p23) ∧ (¬p25))
  let b210 : Prop := ((p15) ∧ (b208) ∨ ¬(p15) ∧ (b209))
  let b211 : Prop := ((p14) ∧ (b210))
  let b212 : Prop := ((p13) ∧ (b211))
  let b213 : Prop := ((¬p19) ∧ (¬p30))
  let b214 : Prop := ((¬p29) ∧ (b213))
  let b215 : Prop := ((p17) ∧ (b214))
  let b216 : Prop := ((¬p29) ∧ (¬p34))
  let b217 : Prop := ((p33) ∧ (b216))
  let b218 : Prop := ((p17) ∧ (b217))
  let b219 : Prop := ((p32) ∧ (b218))
  let b220 : Prop := ((p31) ∨ (b219))
  let b221 : Prop := ((p28) ∧ (b215) ∨ ¬(p28) ∧ (b220))
  let b222 : Prop := ((¬p33) ∧ (¬p25))
  let b223 : Prop := ((p27) ∧ (b221) ∨ ¬(p27) ∧ (b222))
  let b224 : Prop := ((p26) ∧ (b223))
  let b225 : Prop := ((b212) ∨ (b224))
  let b226 : Prop := ((b199) ∨ (b225))
  let b227 : Prop := ((p35) ∨ (¬p1))
  let b228 : Prop := ((p8) ∧ (b226) ∨ ¬(p8) ∧ (b227))
  let b229 : Prop := ((¬p17) ∨ (¬p38))
  let b230 : Prop := ((¬p30) ∨ (b229))
  let b231 : Prop := ((p36) ∧ (p37) ∨ ¬(p36) ∧ (b230))
  let b232 : Prop := ((p34) ∧ (b231))
  let b233 : Prop := ((p39) ∧ (¬p17) ∨ ¬(p39) ∧ (¬p40))
  let b234 : Prop := ((¬p25) ∧ (b233))
  let b235 : Prop := ((p27) ∧ (b232) ∨ ¬(p27) ∧ (b234))
  let b236 : Prop := ((p26) ∧ (b235))
  let b237 : Prop := ((¬p17) ∨ (¬p42))
  let b238 : Prop := ((¬p20) ∨ (b237))
  let b239 : Prop := ((p36) ∧ (p41) ∨ ¬(p36) ∧ (b238))
  let b240 : Prop := ((p24) ∧ (b239))
  let b241 : Prop := ((p43) ∧ (¬p17) ∨ ¬(p43) ∧ (¬p44))
  let b242 : Prop := ((¬p25) ∧ (b241))
  let b243 : Prop := ((p15) ∧ (b240) ∨ ¬(p15) ∧ (b242))
  let b244 : Prop := ((p14) ∧ (b243))
  let b245 : Prop := ((p13) ∧ (b244))
  let b246 : Prop := ((p45) ∧ (¬p11))
  let b247 : Prop := ((p9) ∧ (b246))
  let b248 : Prop := ((b245) ∨ (b247))
  let b249 : Prop := ((b236) ∨ (b248))
  let b250 : Prop := ((p8) ∧ (b249))
  let b251 : Prop := ((p17) ∧ (¬p49))
  let b252 : Prop := ((p48) ∧ (b251))
  let b253 : Prop := ((p51) ∧ (¬p52))
  let b254 : Prop := ((p17) ∧ (b253))
  let b255 : Prop := ((p53) ∧ (¬p54) ∨ ¬(p53) ∧ (¬p55))
  let b256 : Prop := ((¬p52) ∧ (b255))
  let b257 : Prop := ((p50) ∧ (b254) ∨ ¬(p50) ∧ (b256))
  let b258 : Prop := ((p47) ∧ (b252) ∨ ¬(p47) ∧ (b257))
  let b259 : Prop := ((p14) ∧ (b258))
  let b260 : Prop := ((p56) ∧ (¬p57))
  let b261 : Prop := ((p9) ∧ (b260))
  let b262 : Prop := ((b259) ∨ (b261))
  let b263 : Prop := ((¬p1) ∧ (¬p59))
  let b264 : Prop := ((p58) ∧ (b263))
  let b265 : Prop := ((p46) ∧ (b262) ∨ ¬(p46) ∧ (b264))
  let b266 : Prop := ((b250) ∨ (b265))
  let b267 : Prop := ((b228) ∨ (b266))
  let b268 : Prop := ((b196) ∨ (b267))
  let b269 : Prop := ((p2) ∨ (b268))
  let b270 : Prop := ((p64) ∧ (¬p65))
  let b271 : Prop := ((p62) ∧ (¬p63) ∨ ¬(p62) ∧ (b270))
  let b272 : Prop := ((p61) ∧ (b271))
  let b273 : Prop := ((p60) ∧ (b272))
  let b274 : Prop := ((p69) ∧ (¬p70))
  let b275 : Prop := ((p67) ∧ (¬p68) ∨ ¬(p67) ∧ (b274))
  let b276 : Prop := ((p66) ∧ (b275))
  let b277 : Prop := ((¬p71) ∨ (¬p72))
  let b278 : Prop := ((p46) ∨ (b277))
  let b279 : Prop := ((p9) ∧ (b278))
  let b280 : Prop := ((p60) ∧ (b279))
  let b281 : Prop := ((¬p11) ∨ (¬p73))
  let b282 : Prop := ((p53) ∨ (b281))
  let b283 : Prop := ((p9) ∧ (b282))
  let b284 : Prop := ((p66) ∧ (b283))
  let b285 : Prop := ((¬p77) ∧ (¬p78))
  let b286 : Prop := ((¬p76) ∧ (b285))
  let b287 : Prop := ((p17) ∧ (b286))
  let b288 : Prop := ((¬p76) ∧ (¬p81))
  let b289 : Prop := ((p80) ∧ (b288))
  let b290 : Prop := ((p17) ∧ (b289))
  let b291 : Prop := ((p22) ∧ (b290))
  let b292 : Prop := ((p79) ∨ (b291))
  let b293 : Prop := ((p16) ∧ (b287) ∨ ¬(p16) ∧ (b292))
  let b294 : Prop := ((¬p80) ∧ (¬p82))
  let b295 : Prop := ((p75) ∧ (b293) ∨ ¬(p75) ∧ (b294))
  let b296 : Prop := ((p14) ∧ (b295))
  let b297 : Prop := ((p74) ∧ (b296))
  let b298 : Prop := ((p60) ∧ (b297))
  let b299 : Prop := ((¬p77) ∧ (¬p87))
  let b300 : Prop := ((¬p86) ∧ (b299))
  let b301 : Prop := ((p17) ∧ (b300))
  let b302 : Prop := ((¬p86) ∧ (¬p91))
  let b303 : Prop := ((p90) ∧ (b302))
  let b304 : Prop := ((p17) ∧ (b303))
  let b305 : Prop := ((p89) ∧ (b304))
  let b306 : Prop := ((p88) ∨ (b305))
  let b307 : Prop := ((p85) ∧ (b301) ∨ ¬(p85) ∧ (b306))
  let b308 : Prop := ((¬p90) ∧ (¬p82))
  let b309 : Prop := ((p84) ∧ (b307) ∨ ¬(p84) ∧ (b308))
  let b310 : Prop := ((p83) ∧ (b309))
  let b311 : Prop := ((¬p92) ∧ (b200))
  let b312 : Prop := ((p17) ∧ (b311))
  let b313 : Prop := ((¬p92) ∧ (¬p24))
  let b314 : Prop := ((p23) ∧ (b313))
  let b315 : Prop := ((p17) ∧ (b314))
  let b316 : Prop := ((p22) ∧ (b315))
  let b317 : Prop := ((p21) ∨ (b316))
  let b318 : Prop := ((p16) ∧ (b312) ∨ ¬(p16) ∧ (b317))
  let b319 : Prop := ((¬p23) ∧ (¬p93))
  let b320 : Prop := ((p15) ∧ (b318) ∨ ¬(p15) ∧ (b319))
  let b321 : Prop := ((p14) ∧ (b320))
  let b322 : Prop := ((p66) ∧ (b321))
  let b323 : Prop := ((b310) ∨ (b322))
  let b324 : Prop := ((b298) ∨ (b323))
  let b325 : Prop := ((b284) ∨ (b324))
  let b326 : Prop := ((b280) ∨ (b325))
  let b327 : Prop := ((¬p94) ∨ (p95))
  let b328 : Prop := ((p66) ∧ (b327))
  let b329 : Prop := ((¬p96) ∨ (p97))
  let b330 : Prop := ((p60) ∧ (b329))
  let b331 : Prop := ((b328) ∨ (b330))
  let b332 : Prop := ((p8) ∧ (b326) ∨ ¬(p8) ∧ (b331))
  let b333 : Prop := ((p99) ∧ (b251))
  let b334 : Prop := ((p101) ∧ (¬p52))
  let b335 : Prop := ((p17) ∧ (b334))
  let b336 : Prop := ((p102) ∧ (¬p54) ∨ ¬(p102) ∧ (¬p103))
  let b337 : Prop := ((¬p52) ∧ (b336))
  let b338 : Prop := ((p100) ∧ (b335) ∨ ¬(p100) ∧ (b337))
  let b339 : Prop := ((p98) ∧ (b333) ∨ ¬(p98) ∧ (b338))
  let b340 : Prop := ((p14) ∧ (b339))
  let b341 : Prop := ((p104) ∧ (¬p105))
  let b342 : Prop := ((p9) ∧ (b341))
  let b343 : Prop := ((b340) ∨ (b342))
  let b344 : Prop := ((¬p109) ∨ (¬p110))
  let b345 : Prop := ((p59) ∧ (¬p108) ∨ ¬(p59) ∧ (b344))
  let b346 : Prop := ((¬p113) ∨ (¬p114))
  let b347 : Prop := ((p111) ∧ (¬p112) ∨ ¬(p111) ∧ (b346))
  let b348 : Prop := ((p107) ∧ (b345) ∨ ¬(p107) ∧ (b347))
  let b349 : Prop := ((p106) ∧ (b348))
  let b350 : Prop := ((¬p96) ∧ (¬p117))
  let b351 : Prop := ((p116) ∧ (b350))
  let b352 : Prop := ((p115) ∧ (b351))
  let b353 : Prop := ((b349) ∨ (b352))
  let b354 : Prop := ((p10) ∧ (b343) ∨ ¬(p10) ∧ (b353))
  let b355 : Prop := ((p66) ∧ (p118))
  let b356 : Prop := ((¬p11) ∧ (¬p120))
  let b357 : Prop := ((p119) ∧ (b356))
  let b358 : Prop := ((p9) ∧ (b357))
  let b359 : Prop := ((p66) ∧ (b358))
  let b360 : Prop := ((¬p87) ∨ (¬p122))
  let b361 : Prop := ((¬p17) ∨ (b360))
  let b362 : Prop := ((p2) ∧ (p121) ∨ ¬(p2) ∧ (b361))
  let b363 : Prop := ((p91) ∧ (b362))
  let b364 : Prop := ((p123) ∧ (¬p17) ∨ ¬(p123) ∧ (¬p124))
  let b365 : Prop := ((¬p82) ∧ (b364))
  let b366 : Prop := ((p84) ∧ (b363) ∨ ¬(p84) ∧ (b365))
  let b367 : Prop := ((p83) ∧ (b366))
  let b368 : Prop := ((¬p78) ∨ (¬p126))
  let b369 : Prop := ((¬p17) ∨ (b368))
  let b370 : Prop := ((p2) ∧ (p125) ∨ ¬(p2) ∧ (b369))
  let b371 : Prop := ((p81) ∧ (b370))
  let b372 : Prop := ((p127) ∧ (¬p17) ∨ ¬(p127) ∧ (¬p128))
  let b373 : Prop := ((¬p82) ∧ (b372))
  let b374 : Prop := ((p75) ∧ (b371) ∨ ¬(p75) ∧ (b373))
  let b375 : Prop := ((p14) ∧ (b374))
  let b376 : Prop := ((p74) ∧ (b375))
  let b377 : Prop := ((p60) ∧ (b376))
  let b378 : Prop := ((p129) ∧ (¬p71))
  let b379 : Prop := ((p9) ∧ (b378))
  let b380 : Prop := ((p60) ∧ (b379))
  let b381 : Prop := ((¬p20) ∧ (¬p132))
  let b382 : Prop := ((p17) ∧ (b381))
  let b383 : Prop := ((p133) ∧ (¬p18))
  let b384 : Prop := ((p131) ∧ (b382) ∨ ¬(p131) ∧ (b383))
  let b385 : Prop := ((p43) ∧ (¬p135))
  let b386 : Prop := ((p134) ∧ (b385))
  let b387 : Prop := ((p16) ∧ (b386))
  let b388 : Prop := ((p130) ∧ (b384) ∨ ¬(p130) ∧ (b387))
  let b389 : Prop := ((p15) ∧ (b388) ∨ ¬(p15) ∧ (b319))
  let b390 : Prop := ((p14) ∧ (b389))
  let b391 : Prop := ((p66) ∧ (b390))
  let b392 : Prop := ((b380) ∨ (b391))
  let b393 : Prop := ((b377) ∨ (b392))
  let b394 : Prop := ((b367) ∨ (b393))
  let b395 : Prop := ((b359) ∨ (b394))
  let b396 : Prop := ((p8) ∧ (b395))
  let b397 : Prop := ((b355) ∨ (b396))
  let b398 : Prop := ((b354) ∨ (b397))
  let b399 : Prop := ((b332) ∨ (b398))
  let b400 : Prop := ((b276) ∨ (b399))
  let b401 : Prop := ((b273) ∨ (b400))
  let b402 : Prop := ((p2) ∨ (b401))
  let b403 : Prop := ((p61) ∧ (p136))
  let b404 : Prop := ((p60) ∧ (b403))
  let b405 : Prop := ((p10) ∨ (b281))
  let b406 : Prop := ((p3) ∧ (b405))
  let b407 : Prop := ((¬p140) ∨ (¬p141))
  let b408 : Prop := ((p139) ∨ (b407))
  let b409 : Prop := ((p138) ∨ (b408))
  let b410 : Prop := ((p13) ∧ (b409))
  let b411 : Prop := ((p137) ∧ (b410))
  let b412 : Prop := ((p61) ∧ (b411))
  let b413 : Prop := ((p142) ∧ (p13))
  let b414 : Prop := ((¬p144) ∨ (p145))
  let b415 : Prop := ((¬p143) ∨ (b414))
  let b416 : Prop := ((p120) ∨ (b415))
  let b417 : Prop := ((p26) ∧ (b416))
  let b418 : Prop := ((p61) ∧ (b417))
  let b419 : Prop := ((b413) ∨ (b418))
  let b420 : Prop := ((b412) ∨ (b419))
  let b421 : Prop := ((b406) ∨ (b420))
  let b422 : Prop := ((p83) ∨ (b421))
  let b423 : Prop := ((¬p94) ∨ (p35))
  let b424 : Prop := ((p3) ∧ (b423))
  let b425 : Prop := ((¬p146) ∨ (p147))
  let b426 : Prop := ((p137) ∧ (b425))
  let b427 : Prop := ((p61) ∧ (b426))
  let b428 : Prop := ((p151) ∧ (p152))
  let b429 : Prop := ((p149) ∧ (p150) ∨ ¬(p149) ∧ (b428))
  let b430 : Prop := ((¬p148) ∨ (b429))
  let b431 : Prop := ((p142) ∧ (b430))
  let b432 : Prop := ((b427) ∨ (b431))
  let b433 : Prop := ((b424) ∨ (b432))
  let b434 : Prop := ((p8) ∧ (b422) ∨ ¬(p8) ∧ (b433))
  let b435 : Prop := ((p3) ∧ (p153))
  let b436 : Prop := ((b434) ∨ (b435))
  let b437 : Prop := ((b404) ∨ (b436))
  let b438 : Prop := ((p17) ∧ (¬p156))
  let b439 : Prop := ((p155) ∧ (b438))
  let b440 : Prop := ((p20) ∧ (¬p93))
  let b441 : Prop := ((p17) ∧ (b440))
  let b442 : Prop := ((p53) ∧ (¬p157) ∨ ¬(p53) ∧ (¬p44))
  let b443 : Prop := ((¬p93) ∧ (b442))
  let b444 : Prop := ((p43) ∧ (b441) ∨ ¬(p43) ∧ (b443))
  let b445 : Prop := ((p154) ∧ (b439) ∨ ¬(p154) ∧ (b444))
  let b446 : Prop := ((p14) ∧ (b445))
  let b447 : Prop := ((p73) ∧ (¬p158))
  let b448 : Prop := ((p9) ∧ (b447))
  let b449 : Prop := ((b446) ∨ (b448))
  let b450 : Prop := ((p160) ∧ (¬p120))
  let b451 : Prop := ((p162) ∧ (¬p120))
  let b452 : Prop := ((p163) ∧ (¬p164) ∨ ¬(p163) ∧ (¬p44))
  let b453 : Prop := ((¬p120) ∧ (b452))
  let b454 : Prop := ((p161) ∧ (b451) ∨ ¬(p161) ∧ (b453))
  let b455 : Prop := ((p158) ∧ (b450) ∨ ¬(p158) ∧ (b454))
  let b456 : Prop := ((¬p165) ∧ (p166))
  let b457 : Prop := ((p159) ∧ (b455) ∨ ¬(p159) ∧ (b456))
  let b458 : Prop := ((b431) ∨ (b457))
  let b459 : Prop := ((b427) ∨ (b458))
  let b460 : Prop := ((b424) ∨ (b459))
  let b461 : Prop := ((p8) ∧ (¬b449) ∨ ¬(p8) ∧ (b460))
  let b462 : Prop := ((¬p25) ∧ (¬p53))
  let b463 : Prop := ((¬p24) ∧ (b462))
  let b464 : Prop := ((¬p15) ∧ (b463))
  let b465 : Prop := ((p14) ∧ (b464))
  let b466 : Prop := ((¬p46) ∧ (¬p163))
  let b467 : Prop := ((¬p167) ∧ (b466))
  let b468 : Prop := ((¬p11) ∧ (b467))
  let b469 : Prop := ((p9) ∧ (b468))
  let b470 : Prop := ((b465) ∨ (b469))
  let b471 : Prop := ((p8) ∧ (b470))
  let b472 : Prop := ((¬p1) ∨ (p168))
  let b473 : Prop := ((p3) ∧ (b472))
  let b474 : Prop := ((p58) ∧ (b473))
  let b475 : Prop := ((¬p59) ∨ (¬p170))
  let b476 : Prop := ((p58) ∧ (¬p169) ∨ ¬(p58) ∧ (b475))
  let b477 : Prop := ((p3) ∧ (p172))
  let b478 : Prop := ((p171) ∧ (b477))
  let b479 : Prop := ((¬p173) ∨ (p174))
  let b480 : Prop := ((p137) ∧ (b479))
  let b481 : Prop := ((p58) ∧ (b480))
  let b482 : Prop := ((p171) ∧ (p2))
  let b483 : Prop := ((¬p52) ∧ (¬p53))
  let b484 : Prop := ((¬p48) ∧ (b483))
  let b485 : Prop := ((¬p47) ∧ (b484))
  let b486 : Prop := ((p14) ∧ (b485))
  let b487 : Prop := ((¬p8) ∧ (¬p163))
  let b488 : Prop := ((¬p175) ∧ (b487))
  let b489 : Prop := ((¬p57) ∧ (b488))
  let b490 : Prop := ((p9) ∧ (b489))
  let b491 : Prop := ((b486) ∨ (b490))
  let b492 : Prop := ((p46) ∧ (b491))
  let b493 : Prop := ((p17) ∧ (¬p176))
  let b494 : Prop := ((p24) ∧ (b493))
  let b495 : Prop := ((p177) ∧ (¬p25))
  let b496 : Prop := ((p17) ∧ (b495))
  let b497 : Prop := ((p53) ∧ (¬p178) ∨ ¬(p53) ∧ (¬p179))
  let b498 : Prop := ((¬p25) ∧ (b497))
  let b499 : Prop := ((p23) ∧ (b496) ∨ ¬(p23) ∧ (b498))
  let b500 : Prop := ((p15) ∧ (b494) ∨ ¬(p15) ∧ (b499))
  let b501 : Prop := ((p14) ∧ (b500))
  let b502 : Prop := ((b501) ∨ (b247))
  let b503 : Prop := ((p8) ∧ (b502))
  let b504 : Prop := ((b265) ∨ (b503))
  let b505 : Prop := ((b492) ∨ (b504))
  let b506 : Prop := ((b435) ∨ (b505))
  let b507 : Prop := ((b482) ∨ (b506))
  let b508 : Prop := ((b481) ∨ (b507))
  let b509 : Prop := ((b478) ∨ (b508))
  let b510 : Prop := ((b476) ∨ (b509))
  let b511 : Prop := ((b474) ∨ (b510))
  let b512 : Prop := ((b471) ∨ (b511))
  let b513 : Prop := ((p2) ∨ (b512))
  let b514 : Prop := ((p180) ∧ (p36))
  let b515 : Prop := ((¬p96) ∨ (p181))
  let b516 : Prop := ((p61) ∧ (b515))
  let b517 : Prop := ((p60) ∧ (b516))
  let b518 : Prop := ((p115) ∧ (b517))
  let b519 : Prop := ((¬p182) ∨ (p183))
  let b520 : Prop := ((p142) ∧ (b519))
  let b521 : Prop := ((p115) ∧ (b520))
  let b522 : Prop := ((¬p94) ∨ (p184))
  let b523 : Prop := ((p66) ∧ (b522))
  let b524 : Prop := ((p119) ∧ (¬p11))
  let b525 : Prop := ((p9) ∧ (b524))
  let b526 : Prop := ((p66) ∧ (b525))
  let b527 : Prop := ((p17) ∧ (¬p185))
  let b528 : Prop := ((p81) ∧ (b527))
  let b529 : Prop := ((p186) ∧ (¬p82))
  let b530 : Prop := ((p17) ∧ (b529))
  let b531 : Prop := ((p102) ∧ (¬p187) ∨ ¬(p102) ∧ (¬p188))
  let b532 : Prop := ((¬p82) ∧ (b531))
  let b533 : Prop := ((p80) ∧ (b530) ∨ ¬(p80) ∧ (b532))
  let b534 : Prop := ((p75) ∧ (b528) ∨ ¬(p75) ∧ (b533))
  let b535 : Prop := ((p14) ∧ (b534))
  let b536 : Prop := ((p60) ∧ (b535))
  let b537 : Prop := ((p24) ∧ (b438))
  let b538 : Prop := ((p177) ∧ (¬p93))
  let b539 : Prop := ((p17) ∧ (b538))
  let b540 : Prop := ((p189) ∧ (¬p157) ∨ ¬(p189) ∧ (¬p179))
  let b541 : Prop := ((¬p93) ∧ (b540))
  let b542 : Prop := ((p23) ∧ (b539) ∨ ¬(p23) ∧ (b541))
  let b543 : Prop := ((p15) ∧ (b537) ∨ ¬(p15) ∧ (b542))
  let b544 : Prop := ((p14) ∧ (b543))
  let b545 : Prop := ((p66) ∧ (b544))
  let b546 : Prop := ((b536) ∨ (b545))
  let b547 : Prop := ((b526) ∨ (b546))
  let b548 : Prop := ((b380) ∨ (b547))
  let b549 : Prop := ((p8) ∧ (b548))
  let b550 : Prop := ((p61) ∧ (p190))
  let b551 : Prop := ((p180) ∧ (b550))
  let b552 : Prop := ((p53) ∧ (¬p10))
  let b553 : Prop := ((¬p24) ∧ (¬p93))
  let b554 : Prop := ((p15) ∧ (b552) ∨ ¬(p15) ∧ (b553))
  let b555 : Prop := ((p14) ∧ (b554))
  let b556 : Prop := ((p66) ∧ (b555))
  let b557 : Prop := ((p163) ∧ (¬p185))
  let b558 : Prop := ((¬p167) ∧ (¬p120))
  let b559 : Prop := ((p11) ∧ (b557) ∨ ¬(p11) ∧ (b558))
  let b560 : Prop := ((p9) ∧ (b559))
  let b561 : Prop := ((p66) ∧ (b560))
  let b562 : Prop := ((¬p82) ∧ (¬p102))
  let b563 : Prop := ((¬p81) ∧ (b562))
  let b564 : Prop := ((¬p75) ∧ (b563))
  let b565 : Prop := ((p14) ∧ (b564))
  let b566 : Prop := ((p60) ∧ (b565))
  let b567 : Prop := ((¬p10) ∧ (¬p192))
  let b568 : Prop := ((¬p191) ∧ (b567))
  let b569 : Prop := ((¬p71) ∧ (b568))
  let b570 : Prop := ((p9) ∧ (b569))
  let b571 : Prop := ((p60) ∧ (b570))
  let b572 : Prop := ((b566) ∨ (b571))
  let b573 : Prop := ((b561) ∨ (b572))
  let b574 : Prop := ((b556) ∨ (b573))
  let b575 : Prop := ((p8) ∧ (b574))
  let b576 : Prop := ((¬p52) ∧ (¬p102))
  let b577 : Prop := ((¬p99) ∧ (b576))
  let b578 : Prop := ((¬p98) ∧ (b577))
  let b579 : Prop := ((p14) ∧ (b578))
  let b580 : Prop := ((¬p8) ∧ (¬p192))
  let b581 : Prop := ((¬p193) ∧ (b580))
  let b582 : Prop := ((¬p105) ∧ (b581))
  let b583 : Prop := ((p9) ∧ (b582))
  let b584 : Prop := ((b579) ∨ (b583))
  let b585 : Prop := ((p10) ∧ (b584))
  let b586 : Prop := ((b575) ∨ (b585))
  let b587 : Prop := ((b354) ∨ (b586))
  let b588 : Prop := ((b551) ∨ (b587))
  let b589 : Prop := ((b549) ∨ (b588))
  let b590 : Prop := ((b476) ∨ (b589))
  let b591 : Prop := ((b523) ∨ (b590))
  let b592 : Prop := ((b521) ∨ (b591))
  let b593 : Prop := ((b518) ∨ (b592))
  let b594 : Prop := ((b404) ∨ (b593))
  let b595 : Prop := ((b514) ∨ (b594))
  let b596 : Prop := ((p2) ∨ (b595))
  let b597 : Prop := ((b513) ∧ (b596))
  let b598 : Prop := ((b461) ∧ (b597))
  let b599 : Prop := ((b437) ∧ (b598))
  let b600 : Prop := ((b402) ∧ (b599))
  let b601 : Prop := ((b269) ∧ (b600))
  let b602 : Prop := ((¬b601) ∨ (p168))
  let b603 : Prop := ((¬p1) ∨ (b602))
  simp only [ite_prop_iff_or]
  change b603
  apply Classical.byContradiction
  intro bad
  have c1 : b194 → ¬p6 → False := gateRule20 p6 p7
  have c7 : ¬p4 → ¬b194 → b195 → False := gateRule23 p4 p5 b194
  have c8 : b196 → ¬p3 → False := gateRule14 p3 b195
  have c9 : b196 → ¬b195 → False := gateRule19 p3 b195
  have c13 : b197 → p11 → p12 → False := gateRule24 p11 p12
  have c16 : b198 → ¬p10 → ¬b197 → False := gateRule21 p10 b197
  have c17 : b199 → ¬p9 → False := gateRule14 p9 b198
  have c18 : b199 → ¬b198 → False := gateRule19 p9 b198
  have c38 : b206 → ¬p22 → False := gateRule14 p22 b205
  have c43 : b207 → ¬p21 → ¬b206 → False := gateRule21 p21 b206
  have c47 : ¬p16 → ¬b207 → b208 → False := gateRule17 p16 b202 b207
  have c52 : p15 → ¬b208 → b210 → False := gateRule18 p15 b208 b209
  have c56 : b211 → ¬b210 → False := gateRule19 p14 b210
  have c59 : b212 → ¬b211 → False := gateRule19 p13 b211
  have c61 : b213 → p19 → False := gateRule25 p19 p30
  have c65 : b214 → ¬b213 → False := gateRule16 p29 b213
  have c68 : b215 → ¬b214 → False := gateRule19 p17 b214
  have c73 : b217 → ¬p33 → False := gateRule14 p33 b216
  have c77 : b218 → ¬b217 → False := gateRule19 p17 b217
  have c80 : b219 → ¬b218 → False := gateRule19 p32 b218
  have c84 : b220 → ¬p31 → ¬b219 → False := gateRule21 p31 b219
  have c86 : p28 → ¬b215 → b221 → False := gateRule18 p28 b215 b220
  have c88 : ¬p28 → ¬b220 → b221 → False := gateRule17 p28 b215 b220
  have c93 : p27 → ¬b221 → b223 → False := gateRule18 p27 b221 b222
  have c97 : b224 → ¬b223 → False := gateRule19 p26 b223
  have c101 : b225 → ¬b212 → ¬b224 → False := gateRule21 b212 b224
  have c104 : b226 → ¬b199 → ¬b225 → False := gateRule21 b199 b225
  have c107 : b227 → ¬p35 → p1 → False := gateRule26 p35 p1
  have c109 : p8 → ¬b226 → b228 → False := gateRule18 p8 b226 b227
  have c111 : ¬p8 → ¬b227 → b228 → False := gateRule17 p8 b226 b227
  have c122 : b232 → ¬p34 → False := gateRule14 p34 b231
  have c133 : p27 → ¬b232 → b235 → False := gateRule18 p27 b232 b234
  have c137 : b236 → ¬b235 → False := gateRule19 p26 b235
  have c149 : b240 → ¬p24 → False := gateRule14 p24 b239
  have c160 : p15 → ¬b240 → b243 → False := gateRule18 p15 b240 b242
  have c164 : b244 → ¬b243 → False := gateRule19 p14 b243
  have c167 : b245 → ¬b244 → False := gateRule19 p13 b244
  have c170 : b246 → p11 → False := gateRule27 p45 p11
  have c173 : b247 → ¬b246 → False := gateRule19 p9 b246
  have c177 : b248 → ¬b245 → ¬b247 → False := gateRule21 b245 b247
  have c180 : b249 → ¬b236 → ¬b248 → False := gateRule21 b236 b248
  have c181 : b250 → ¬p8 → False := gateRule14 p8 b249
  have c182 : b250 → ¬b249 → False := gateRule19 p8 b249
  have c187 : b252 → ¬p48 → False := gateRule14 p48 b251
  have c208 : p47 → ¬b252 → b258 → False := gateRule18 p47 b252 b257
  have c211 : b259 → ¬p14 → False := gateRule14 p14 b258
  have c212 : b259 → ¬b258 → False := gateRule19 p14 b258
  have c215 : b260 → p57 → False := gateRule27 p56 p57
  have c218 : b261 → ¬b260 → False := gateRule19 p9 b260
  have c222 : b262 → ¬b259 → ¬b261 → False := gateRule21 b259 b261
  have c223 : b263 → p1 → False := gateRule25 p1 p59
  have c227 : b264 → ¬b263 → False := gateRule19 p58 b263
  have c230 : p46 → ¬b262 → b265 → False := gateRule18 p46 b262 b264
  have c232 : ¬p46 → ¬b264 → b265 → False := gateRule17 p46 b262 b264
  have c235 : b266 → ¬b250 → ¬b265 → False := gateRule21 b250 b265
  have c238 : b267 → ¬b228 → ¬b266 → False := gateRule21 b228 b266
  have c241 : b268 → ¬b196 → ¬b267 → False := gateRule21 b196 b267
  have c244 : b269 → ¬p2 → ¬b268 → False := gateRule21 p2 b268
  have c670 : b403 → ¬p136 → False := gateRule19 p61 p136
  have c673 : b404 → ¬b403 → False := gateRule19 p60 b403
  have c731 : b423 → p94 → ¬p35 → False := gateRule0 p94 p35
  have c733 : b424 → ¬b423 → False := gateRule19 p3 b423
  have c738 : b426 → ¬p137 → False := gateRule14 p137 b425
  have c742 : b427 → ¬b426 → False := gateRule19 p61 b426
  have c754 : b431 → ¬p142 → False := gateRule14 p142 b430
  have c759 : b432 → ¬b427 → ¬b431 → False := gateRule21 b427 b431
  have c762 : b433 → ¬b424 → ¬b432 → False := gateRule21 b424 b432
  have c766 : ¬p8 → ¬b433 → b434 → False := gateRule17 p8 b422 b433
  have c768 : b435 → ¬p153 → False := gateRule19 p3 p153
  have c772 : b436 → ¬b434 → ¬b435 → False := gateRule21 b434 b435
  have c775 : b437 → ¬b404 → ¬b436 → False := gateRule21 b404 b436
  have c788 : p53 → ¬p157 → ¬b442 → False := gateRule28 p53 p157 p44
  have c790 : ¬p53 → ¬p44 → ¬b442 → False := gateRule29 p53 p157 p44
  have c794 : ¬b443 → ¬p93 → b442 → False := gateRule30 p93 b442
  have c797 : ¬p43 → b443 → ¬b444 → False := gateRule8 p43 b441 b443
  have c801 : ¬p154 → b444 → ¬b445 → False := gateRule8 p154 b439 b444
  have c805 : ¬b446 → p14 → b445 → False := gateRule4 p14 b445
  have c812 : ¬b449 → b446 → False := gateRule2 b446 b448
  have c853 : p8 → b449 → b461 → False := gateRule31 p8 b449 b460
  have c862 : b464 → p15 → False := gateRule32 p15 b463
  have c866 : b465 → ¬b464 → False := gateRule19 p14 b464
  have c874 : b468 → p11 → False := gateRule32 p11 b467
  have c878 : b469 → ¬b468 → False := gateRule19 p9 b468
  have c882 : b470 → ¬b465 → ¬b469 → False := gateRule21 b465 b469
  have c884 : b471 → ¬b470 → False := gateRule19 p8 b470
  have c888 : b472 → p1 → ¬p168 → False := gateRule0 p1 p168
  have c890 : b473 → ¬b472 → False := gateRule19 p3 b472
  have c893 : b474 → ¬b473 → False := gateRule19 p58 b473
  have c897 : b475 → p59 → p170 → False := gateRule24 p59 p170
  have c901 : ¬p58 → ¬b475 → b476 → False := gateRule23 p58 p169 b475
  have c903 : b477 → ¬p172 → False := gateRule19 p3 p172
  have c906 : b478 → ¬b477 → False := gateRule19 p171 b477
  have c910 : b479 → p173 → ¬p174 → False := gateRule0 p173 p174
  have c912 : b480 → ¬b479 → False := gateRule19 p137 b479
  have c915 : b481 → ¬b480 → False := gateRule19 p58 b480
  have c918 : b482 → ¬p2 → False := gateRule19 p171 p2
  have c929 : b486 → ¬p14 → False := gateRule14 p14 b485
  have c932 : b487 → p8 → False := gateRule25 p8 p163
  have c936 : b488 → ¬b487 → False := gateRule16 p175 b487
  have c939 : b489 → ¬b488 → False := gateRule16 p57 b488
  have c942 : b490 → ¬b489 → False := gateRule19 p9 b489
  have c946 : b491 → ¬b486 → ¬b490 → False := gateRule21 b486 b490
  have c948 : b492 → ¬b491 → False := gateRule19 p46 b491
  have c953 : b494 → ¬p24 → False := gateRule14 p24 b493
  have c974 : p15 → ¬b494 → b500 → False := gateRule18 p15 b494 b499
  have c978 : b501 → ¬b500 → False := gateRule19 p14 b500
  have c982 : b502 → ¬b501 → ¬b247 → False := gateRule21 b501 b247
  have c984 : b503 → ¬b502 → False := gateRule19 p8 b502
  have c988 : b504 → ¬b265 → ¬b503 → False := gateRule21 b265 b503
  have c991 : b505 → ¬b492 → ¬b504 → False := gateRule21 b492 b504
  have c994 : b506 → ¬b435 → ¬b505 → False := gateRule21 b435 b505
  have c997 : b507 → ¬b482 → ¬b506 → False := gateRule21 b482 b506
  have c1000 : b508 → ¬b481 → ¬b507 → False := gateRule21 b481 b507
  have c1003 : b509 → ¬b478 → ¬b508 → False := gateRule21 b478 b508
  have c1006 : b510 → ¬b476 → ¬b509 → False := gateRule21 b476 b509
  have c1009 : b511 → ¬b474 → ¬b510 → False := gateRule21 b474 b510
  have c1012 : b512 → ¬b471 → ¬b511 → False := gateRule21 b471 b511
  have c1015 : b513 → ¬p2 → ¬b512 → False := gateRule21 p2 b512
  have c1273 : b597 → ¬b513 → False := gateRule14 b513 b596
  have c1276 : b598 → ¬b461 → False := gateRule14 b461 b597
  have c1277 : b598 → ¬b597 → False := gateRule19 b461 b597
  have c1279 : b599 → ¬b437 → False := gateRule14 b437 b598
  have c1280 : b599 → ¬b598 → False := gateRule19 b437 b598
  have c1283 : b600 → ¬b599 → False := gateRule19 b402 b599
  have c1285 : b601 → ¬b269 → False := gateRule14 b269 b600
  have c1286 : b601 → ¬b600 → False := gateRule19 b269 b600
  have c1288 : ¬b602 → ¬b601 → False := gateRule9 b601 p168
  have c1289 : ¬b602 → p168 → False := gateRule10 b601 p168
  have c1291 : ¬b603 → ¬p1 → False := gateRule9 p1 b602
  have c1292 : ¬b603 → b602 → False := gateRule10 p1 b602
  have c1294 : b603 → False := bad
  have c1299 : ¬p11 → p8 → False := ar15_6_1299 k r0 r1 r2 r3 dom
  have c1304 : p153 → False := ar15_6_1304 k r0 r1 r2 r3 dom
  have c1305 : p172 → False := ar15_6_1305 k r0 r1 r2 r3 dom
  have c1307 : p9 → p14 → False := ar15_6_1307 k r0 r1 r2 r3 dom
  have c1308 : ¬p168 → p2 → False := ar15_6_1308 k r0 r1 r2 r3 dom
  have c1309 : p174 → False := ar15_6_1309 k r0 r1 r2 r3 dom
  have c1310 : ¬p173 → p1 → False := ar15_6_1310 k r0 r1 r2 r3 dom
  have c1311 : p21 → False := ar15_6_1311 k r0 r1 r2 r3 dom
  have c1312 : p16 → False := ar15_6_1312 k r0 r1 r2 r3 dom
  have c1313 : p43 → False := ar15_6_1313 k r0 r1 r2 r3 dom
  have c1314 : p44 → False := ar15_6_1314 k r0 r1 r2 r3 dom
  have c1315 : p48 → False := ar15_6_1315 k r0 r1 r2 r3 dom
  have c1316 : p93 → False := ar15_6_1316 k r0 r1 r2 r3 dom
  have c1319 : ¬p9 → ¬p94 → False := ar15_6_1319 k r0 r1 r2 r3 dom
  have c1320 : p8 → p154 → False := ar15_6_1320 k r0 r1 r2 r3 dom
  have c1321 : p136 → False := ar15_6_1321 k r0 r1 r2 r3 dom
  have c1323 : ¬p8 → p46 → False := ar15_6_1323 k r0 r1 r2 r3 dom
  have c1326 : ¬p8 → p35 → False := ar15_6_1326 k r0 r1 r2 r3 dom
  have c1328 : p4 → False := ar15_6_1328 k r0 r1 r2 r3 dom
  have c1330 : p137 → p3 → False := ar15_6_1330 k r0 r1 r2 r3 dom
  have c1331 : p142 → p3 → False := ar15_6_1331 k r0 r1 r2 r3 dom
  have c1332 : p24 → False := ar15_6_1332 k r0 r1 r2 r3 dom
  have c1333 : p34 → False := ar15_6_1333 k r0 r1 r2 r3 dom
  have c1336 : ¬p9 → p157 → p58 → False := ar15_6_1336 k r0 r1 r2 r3 dom
  have c1337 : ¬p170 → False := ar15_6_1337 k r0 r1 r2 r3 dom
  have c1342 : ¬p27 → p8 → False := ar15_6_1342 k r0 r1 r2 r3 dom
  have c1347 : p33 → False := ar15_6_1347 k r0 r1 r2 r3 dom
  have c1348 : ¬p19 → False := ar15_6_1348 k r0 r1 r2 r3 dom
  have c1349 : p31 → False := ar15_6_1349 k r0 r1 r2 r3 dom
  have c1350 : ¬p58 → p8 → ¬p47 → False := ar15_6_1350 k r0 r1 r2 r3 dom
  have c1351 : p22 → False := ar15_6_1351 k r0 r1 r2 r3 dom
  have c1354 : ¬p57 → p46 → False := ar15_6_1354 k r0 r1 r2 r3 dom
  have c1356 : ¬p12 → p1 → p8 → False := ar15_6_1356 k r0 r1 r2 r3 dom
  have c1357 : ¬p59 → p1 → p10 → False := ar15_6_1357 k r0 r1 r2 r3 dom
  have c1358 : p58 → p10 → False := ar15_6_1358 k r0 r1 r2 r3 dom
  have c1360 : p53 → p6 → False := ar15_6_1360 k r0 r1 r2 r3 dom
  have c1361 : p9 → p6 → False := ar15_6_1361 k r0 r1 r2 r3 dom
  have c1362 : ¬p14 → ¬p9 → False := ar15_6_1362 k r0 r1 r2 r3 dom
  have c1365 : p8 → ¬p15 → False := ar15_6_1365 k r0 r1 r2 r3 dom
  have c1366 : ¬p1 → False := by
    intro h0
    have w0 : ¬b603 := fun hh => c1294 hh
    exact c1291 w0 h0
  have c1367 : b602 → False := by
    intro h0
    have w0 : ¬b603 := fun hh => c1294 hh
    exact c1292 w0 h0
  have c1368 : b263 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    exact c223 h0 w0
  have c1369 : ¬b601 → False := by
    intro h0
    have w0 : ¬b602 := fun hh => c1367 hh
    exact c1288 w0 h0
  have c1370 : p168 → False := by
    intro h0
    have w0 : ¬b602 := fun hh => c1367 hh
    exact c1289 w0 h0
  have c1371 : b264 → False := by
    intro h0
    have w0 : ¬b263 := fun hh => c1368 hh
    exact c227 h0 w0
  have c1372 : ¬b269 → False := by
    intro h0
    have w0 : b601 := Classical.byContradiction (fun hh => c1369 hh)
    exact c1285 w0 h0
  have c1373 : ¬b600 → False := by
    intro h0
    have w0 : b601 := Classical.byContradiction (fun hh => c1369 hh)
    exact c1286 w0 h0
  have c1374 : b472 → False := by
    intro h0
    have w0 : ¬p168 := fun hh => c1370 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    exact c888 h0 w1 w0
  have c1376 : ¬b599 → False := by
    intro h0
    have w0 : b600 := Classical.byContradiction (fun hh => c1373 hh)
    exact c1283 w0 h0
  have c1377 : b473 → False := by
    intro h0
    have w0 : ¬b472 := fun hh => c1374 hh
    exact c890 h0 w0
  have c1378 : ¬b437 → False := by
    intro h0
    have w0 : b599 := Classical.byContradiction (fun hh => c1376 hh)
    exact c1279 w0 h0
  have c1379 : ¬b598 → False := by
    intro h0
    have w0 : b599 := Classical.byContradiction (fun hh => c1376 hh)
    exact c1280 w0 h0
  have c1380 : b474 → False := by
    intro h0
    have w0 : ¬b473 := fun hh => c1377 hh
    exact c893 h0 w0
  have c1381 : ¬b461 → False := by
    intro h0
    have w0 : b598 := Classical.byContradiction (fun hh => c1379 hh)
    exact c1276 w0 h0
  have c1382 : ¬b597 → False := by
    intro h0
    have w0 : b598 := Classical.byContradiction (fun hh => c1379 hh)
    exact c1277 w0 h0
  have c1383 : ¬b513 → False := by
    intro h0
    have w0 : b597 := Classical.byContradiction (fun hh => c1382 hh)
    exact c1273 w0 h0
  have c1391 : b435 → False := by
    intro h0
    have w0 : ¬p153 := fun hh => c1304 hh
    exact c768 h0 w0
  have c1392 : b477 → False := by
    intro h0
    have w0 : ¬p172 := fun hh => c1305 hh
    exact c903 h0 w0
  have c1393 : b478 → False := by
    intro h0
    have w0 : ¬b477 := fun hh => c1392 hh
    exact c906 h0 w0
  have c1394 : p2 → False := by
    intro h0
    have w0 : ¬p168 := fun hh => c1370 hh
    exact c1308 w0 h0
  have c1395 : ¬b268 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1394 hh
    have w1 : b269 := Classical.byContradiction (fun hh => c1372 hh)
    exact c244 w1 w0 h0
  have c1397 : b482 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1394 hh
    exact c918 h0 w0
  have c1398 : ¬b512 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1394 hh
    have w1 : b513 := Classical.byContradiction (fun hh => c1383 hh)
    exact c1015 w1 w0 h0
  have c1400 : ¬p173 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    exact c1310 h0 w0
  have c1401 : b479 → False := by
    intro h0
    have w0 : p173 := Classical.byContradiction (fun hh => c1400 hh)
    have w1 : ¬p174 := fun hh => c1309 hh
    exact c910 h0 w0 w1
  have c1402 : b480 → False := by
    intro h0
    have w0 : ¬b479 := fun hh => c1401 hh
    exact c912 h0 w0
  have c1403 : b481 → False := by
    intro h0
    have w0 : ¬b480 := fun hh => c1402 hh
    exact c915 h0 w0
  have c1408 : b252 → False := by
    intro h0
    have w0 : ¬p48 := fun hh => c1315 hh
    exact c187 h0 w0
  have c1413 : b403 → False := by
    intro h0
    have w0 : ¬p136 := fun hh => c1321 hh
    exact c670 h0 w0
  have c1414 : b404 → False := by
    intro h0
    have w0 : ¬b403 := fun hh => c1413 hh
    exact c673 h0 w0
  have c1415 : ¬b436 → False := by
    intro h0
    have w0 : ¬b404 := fun hh => c1414 hh
    have w1 : b437 := Classical.byContradiction (fun hh => c1378 hh)
    exact c775 w1 w0 h0
  have c1416 : ¬b434 → False := by
    intro h0
    have w0 : b436 := Classical.byContradiction (fun hh => c1415 hh)
    have w1 : ¬b435 := fun hh => c1391 hh
    exact c772 w0 h0 w1
  have c1417 : b240 → False := by
    intro h0
    have w0 : ¬p24 := fun hh => c1332 hh
    exact c149 h0 w0
  have c1418 : b494 → False := by
    intro h0
    have w0 : ¬p24 := fun hh => c1332 hh
    exact c953 h0 w0
  have c1421 : b232 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1333 hh
    exact c122 h0 w0
  have c1429 : b217 → False := by
    intro h0
    have w0 : ¬p33 := fun hh => c1347 hh
    exact c73 h0 w0
  have c1430 : b218 → False := by
    intro h0
    have w0 : ¬b217 := fun hh => c1429 hh
    exact c77 h0 w0
  have c1431 : b219 → False := by
    intro h0
    have w0 : ¬b218 := fun hh => c1430 hh
    exact c80 h0 w0
  have c1433 : b213 → False := by
    intro h0
    have w0 : p19 := Classical.byContradiction (fun hh => c1348 hh)
    exact c61 h0 w0
  have c1436 : b214 → False := by
    intro h0
    have w0 : ¬b213 := fun hh => c1433 hh
    exact c65 h0 w0
  have c1439 : b215 → False := by
    intro h0
    have w0 : ¬b214 := fun hh => c1436 hh
    exact c68 h0 w0
  have c1440 : b220 → False := by
    intro h0
    have w0 : ¬p31 := fun hh => c1349 hh
    have w1 : ¬b219 := fun hh => c1431 hh
    exact c84 h0 w0 w1
  have c1441 : b206 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c1351 hh
    exact c38 h0 w0
  have c1444 : b207 → False := by
    intro h0
    have w0 : ¬b206 := fun hh => c1441 hh
    have w1 : ¬p21 := fun hh => c1311 hh
    exact c43 h0 w1 w0
  have c1446 : b208 → False := by
    intro h0
    have w0 : ¬b207 := fun hh => c1444 hh
    have w1 : ¬p16 := fun hh => c1312 hh
    exact c47 w1 w0 h0
  have c1448 : ¬p12 → p8 → False := by
    intro h0 h1
    have w0 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    exact c1356 h0 w0 h1
  have c1449 : ¬p59 → p10 → False := by
    intro h0 h1
    have w0 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    exact c1357 h0 w0 h1
  have c1453 : ¬p8 → b267 → False := by
    intro h0 h1
    have w0 : ¬b264 := fun hh => c1371 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c1366 hh)
    have w2 : ¬b250 := fun hh => c181 hh h0
    have w3 : ¬p46 := fun hh => c1323 h0 hh
    have w4 : ¬p35 := fun hh => c1326 h0 hh
    have w5 : ¬b265 := fun hh => c232 w3 w0 hh
    have w6 : ¬b227 := fun hh => c107 hh w4 w1
    have w7 : ¬b266 := fun hh => c235 hh w2 w5
    have w8 : ¬b228 := fun hh => c111 h0 w6 hh
    exact c238 h1 w8 w7
  have c1455 : ¬p157 → ¬b442 → False := by
    intro h0 h1
    have w0 : ¬p44 := fun hh => c1314 hh
    have w1 : ¬p53 := fun hh => c788 hh h0 h1
    exact c790 w1 w0 h1
  have c1456 : b259 → p8 → False := by
    intro h0 h1
    have w0 : b461 := Classical.byContradiction (fun hh => c1381 hh)
    have w1 : ¬b252 := fun hh => c1408 hh
    have w2 : ¬p43 := fun hh => c1313 hh
    have w3 : ¬p93 := fun hh => c1316 hh
    have w4 : ¬b449 := fun hh => c853 h1 hh w0
    have w5 : ¬b446 := fun hh => c812 w4 hh
    have w6 : ¬p154 := fun hh => c1320 h1 hh
    have w7 : p14 := Classical.byContradiction (fun hh => c211 h0 hh)
    have w8 : b258 := Classical.byContradiction (fun hh => c212 h0 hh)
    have w9 : ¬p9 := fun hh => c1307 hh w7
    have w10 : ¬b445 := fun hh => c805 w5 w7 hh
    have w11 : ¬p47 := fun hh => c208 hh w1 w8
    have w12 : ¬b444 := fun hh => c801 w6 hh w10
    have w13 : p58 := Classical.byContradiction (fun hh => c1350 hh h1 w11)
    have w14 : ¬b443 := fun hh => c797 w2 hh w12
    have w15 : ¬p157 := fun hh => c1336 w9 hh w13
    have w16 : ¬b442 := fun hh => c794 w14 w3 hh
    exact c1455 w15 w16
  have c1457 : b221 → False := by
    intro h0
    have w0 : ¬b215 := fun hh => c1439 hh
    have w1 : ¬b220 := fun hh => c1440 hh
    have w2 : ¬p28 := fun hh => c86 hh w0 h0
    exact c88 w2 w1 h0
  have c1458 : ¬b265 → ¬b492 → b267 → p8 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬b494 := fun hh => c1418 hh
    have w1 : b512 := Classical.byContradiction (fun hh => c1398 hh)
    have w2 : ¬b474 := fun hh => c1380 hh
    have w3 : ¬b240 := fun hh => c1417 hh
    have w4 : ¬b232 := fun hh => c1421 hh
    have w5 : ¬b221 := fun hh => c1457 hh
    have w6 : ¬b208 := fun hh => c1446 hh
    have w7 : ¬b435 := fun hh => c1391 hh
    have w8 : ¬b482 := fun hh => c1397 hh
    have w9 : ¬b481 := fun hh => c1403 hh
    have w10 : ¬b478 := fun hh => c1393 hh
    have w11 : p170 := Classical.byContradiction (fun hh => c1337 hh)
    have w12 : p15 := Classical.byContradiction (fun hh => c1365 h3 hh)
    have w13 : ¬b210 := fun hh => c52 w12 w6 hh
    have w14 : ¬b211 := fun hh => c56 hh w13
    have w15 : ¬b212 := fun hh => c59 hh w14
    have w16 : p27 := Classical.byContradiction (fun hh => c1342 hh h3)
    have w17 : ¬b223 := fun hh => c93 w16 w5 hh
    have w18 : ¬b224 := fun hh => c97 hh w17
    have w19 : ¬b225 := fun hh => c101 hh w15 w18
    have w20 : ¬b235 := fun hh => c133 w16 w4 hh
    have w21 : ¬b236 := fun hh => c137 hh w20
    have w22 : p11 := Classical.byContradiction (fun hh => c1299 hh h3)
    have w23 : ¬b246 := fun hh => c170 hh w22
    have w24 : ¬b247 := fun hh => c173 hh w23
    have w25 : ¬b243 := fun hh => c160 w12 w3 hh
    have w26 : ¬b244 := fun hh => c164 hh w25
    have w27 : ¬b245 := fun hh => c167 hh w26
    have w28 : ¬b248 := fun hh => c177 hh w27 w24
    have w29 : ¬b249 := fun hh => c180 hh w21 w28
    have w30 : ¬b250 := fun hh => c182 hh w29
    have w31 : ¬b464 := fun hh => c862 hh w12
    have w32 : ¬b465 := fun hh => c866 hh w31
    have w33 : ¬b468 := fun hh => c874 hh w22
    have w34 : ¬b469 := fun hh => c878 hh w33
    have w35 : ¬b470 := fun hh => c882 hh w32 w34
    have w36 : ¬b471 := fun hh => c884 hh w35
    have w37 : b511 := Classical.byContradiction (fun hh => c1012 w1 w36 hh)
    have w38 : b510 := Classical.byContradiction (fun hh => c1009 w37 w2 hh)
    have w39 : ¬b500 := fun hh => c974 w12 w0 hh
    have w40 : ¬b501 := fun hh => c978 hh w39
    have w41 : ¬b502 := fun hh => c982 hh w40 w24
    have w42 : ¬b503 := fun hh => c984 hh w41
    have w43 : p12 := Classical.byContradiction (fun hh => c1448 hh h3)
    have w44 : ¬b197 := fun hh => c13 hh w22 w43
    have w45 : ¬b504 := fun hh => c988 hh h0 w42
    have w46 : ¬b266 := fun hh => c235 hh w30 h0
    have w47 : ¬b505 := fun hh => c991 hh h1 w45
    have w48 : b228 := Classical.byContradiction (fun hh => c238 h2 hh w46)
    have w49 : ¬b506 := fun hh => c994 hh w7 w47
    have w50 : b226 := Classical.byContradiction (fun hh => c109 h3 hh w48)
    have w51 : ¬b507 := fun hh => c997 hh w8 w49
    have w52 : b199 := Classical.byContradiction (fun hh => c104 w50 hh w19)
    have w53 : ¬b508 := fun hh => c1000 hh w9 w51
    have w54 : b198 := Classical.byContradiction (fun hh => c18 w52 hh)
    have w55 : ¬b509 := fun hh => c1003 hh w10 w53
    have w56 : p10 := Classical.byContradiction (fun hh => c16 w54 hh w44)
    have w57 : b476 := Classical.byContradiction (fun hh => c1006 w38 hh w55)
    have w58 : p59 := Classical.byContradiction (fun hh => c1449 hh w56)
    have w59 : ¬p58 := fun hh => c1358 hh w56
    have w60 : ¬b475 := fun hh => c897 hh w58 w11
    exact c901 w59 w60 w57
  have c1459 : b265 → ¬b259 → False := by
    intro h0 h1
    have w0 : ¬b264 := fun hh => c1371 hh
    have w1 : p46 := Classical.byContradiction (fun hh => c232 hh w0 h0)
    have w2 : b262 := Classical.byContradiction (fun hh => c230 w1 hh h0)
    have w3 : p57 := Classical.byContradiction (fun hh => c1354 hh w1)
    have w4 : b261 := Classical.byContradiction (fun hh => c222 w2 h1 hh)
    have w5 : ¬b260 := fun hh => c215 hh w3
    exact c218 w4 w5
  have c1460 : b267 → p8 → False := by
    intro h0 h1
    have w0 : ¬b221 := fun hh => c1457 hh
    have w1 : ¬b208 := fun hh => c1446 hh
    have w2 : ¬b240 := fun hh => c1417 hh
    have w3 : ¬b232 := fun hh => c1421 hh
    have w4 : p27 := Classical.byContradiction (fun hh => c1342 hh h1)
    have w5 : ¬b235 := fun hh => c133 w4 w3 hh
    have w6 : ¬b236 := fun hh => c137 hh w5
    have w7 : p11 := Classical.byContradiction (fun hh => c1299 hh h1)
    have w8 : ¬b246 := fun hh => c170 hh w7
    have w9 : ¬b247 := fun hh => c173 hh w8
    have w10 : p15 := Classical.byContradiction (fun hh => c1365 h1 hh)
    have w11 : ¬b243 := fun hh => c160 w10 w2 hh
    have w12 : ¬b244 := fun hh => c164 hh w11
    have w13 : ¬b245 := fun hh => c167 hh w12
    have w14 : ¬b248 := fun hh => c177 hh w13 w9
    have w15 : ¬b249 := fun hh => c180 hh w6 w14
    have w16 : ¬b250 := fun hh => c182 hh w15
    have w17 : ¬b259 := fun hh => c1456 hh h1
    have w18 : ¬b265 := fun hh => c1459 hh w17
    have w19 : ¬b266 := fun hh => c235 hh w16 w18
    have w20 : ¬b210 := fun hh => c52 w10 w1 hh
    have w21 : ¬b211 := fun hh => c56 hh w20
    have w22 : ¬b212 := fun hh => c59 hh w21
    have w23 : ¬b223 := fun hh => c93 w4 w0 hh
    have w24 : ¬b224 := fun hh => c97 hh w23
    have w25 : ¬b225 := fun hh => c101 hh w22 w24
    have w26 : ¬b487 := fun hh => c932 hh h1
    have w27 : ¬b488 := fun hh => c936 hh w26
    have w28 : ¬b489 := fun hh => c939 hh w27
    have w29 : ¬b490 := fun hh => c942 hh w28
    have w30 : b492 := Classical.byContradiction (fun hh => c1458 w18 hh h0 h1)
    have w31 : b228 := Classical.byContradiction (fun hh => c238 h0 hh w19)
    have w32 : b491 := Classical.byContradiction (fun hh => c948 w30 hh)
    have w33 : b226 := Classical.byContradiction (fun hh => c109 h1 hh w31)
    have w34 : b486 := Classical.byContradiction (fun hh => c946 w32 hh w29)
    have w35 : b199 := Classical.byContradiction (fun hh => c104 w33 hh w25)
    have w36 : p14 := Classical.byContradiction (fun hh => c929 w34 hh)
    have w37 : p9 := Classical.byContradiction (fun hh => c17 w35 hh)
    exact c1307 w37 w36
  have c1461 : p8 → False := by
    intro h0
    have w0 : b461 := Classical.byContradiction (fun hh => c1381 hh)
    have w1 : b268 := Classical.byContradiction (fun hh => c1395 hh)
    have w2 : ¬p4 := fun hh => c1328 hh
    have w3 : ¬p44 := fun hh => c1314 hh
    have w4 : ¬p93 := fun hh => c1316 hh
    have w5 : ¬p43 := fun hh => c1313 hh
    have w6 : ¬b449 := fun hh => c853 h0 hh w0
    have w7 : ¬p154 := fun hh => c1320 h0 hh
    have w8 : ¬b446 := fun hh => c812 w6 hh
    have w9 : ¬b267 := fun hh => c1460 hh h0
    have w10 : b196 := Classical.byContradiction (fun hh => c241 w1 hh w9)
    have w11 : b195 := Classical.byContradiction (fun hh => c9 w10 hh)
    have w12 : b194 := Classical.byContradiction (fun hh => c7 w2 hh w11)
    have w13 : p6 := Classical.byContradiction (fun hh => c1 w12 hh)
    have w14 : ¬p53 := fun hh => c1360 hh w13
    have w15 : ¬p9 := fun hh => c1361 hh w13
    have w16 : b442 := Classical.byContradiction (fun hh => c790 w14 w3 hh)
    have w17 : p14 := Classical.byContradiction (fun hh => c1362 hh w15)
    have w18 : b443 := Classical.byContradiction (fun hh => c794 hh w4 w16)
    have w19 : ¬b445 := fun hh => c805 w8 w17 hh
    have w20 : b444 := Classical.byContradiction (fun hh => c797 w5 w18 hh)
    exact c801 w7 w20 w19
  have c1464 : ¬b433 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c1461 hh
    have w1 : b434 := Classical.byContradiction (fun hh => c1416 hh)
    exact c766 w0 h0 w1
  have c1471 : p35 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c1461 hh
    exact c1326 w0 h0
  have c1472 : b267 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c1461 hh
    exact c1453 w0 h0
  have c1481 : ¬b196 → False := by
    intro h0
    have w0 : ¬b267 := fun hh => c1472 hh
    have w1 : b268 := Classical.byContradiction (fun hh => c1395 hh)
    exact c241 w1 h0 w0
  have c1485 : ¬p3 → False := by
    intro h0
    have w0 : b196 := Classical.byContradiction (fun hh => c1481 hh)
    exact c8 w0 h0
  have c1486 : ¬b195 → False := by
    intro h0
    have w0 : b196 := Classical.byContradiction (fun hh => c1481 hh)
    exact c9 w0 h0
  have c1488 : p137 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1485 hh)
    exact c1330 h0 w0
  have c1489 : p142 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1485 hh)
    exact c1331 h0 w0
  have c1490 : ¬b194 → False := by
    intro h0
    have w0 : b195 := Classical.byContradiction (fun hh => c1486 hh)
    have w1 : ¬p4 := fun hh => c1328 hh
    exact c7 w1 h0 w0
  have c1493 : b426 → False := by
    intro h0
    have w0 : ¬p137 := fun hh => c1488 hh
    exact c738 h0 w0
  have c1495 : b431 → False := by
    intro h0
    have w0 : ¬p142 := fun hh => c1489 hh
    exact c754 h0 w0
  have c1497 : ¬p6 → False := by
    intro h0
    have w0 : b194 := Classical.byContradiction (fun hh => c1490 hh)
    exact c1 w0 h0
  have c1501 : b427 → False := by
    intro h0
    have w0 : ¬b426 := fun hh => c1493 hh
    exact c742 h0 w0
  have c1507 : p9 → False := by
    intro h0
    have w0 : p6 := Classical.byContradiction (fun hh => c1497 hh)
    exact c1361 h0 w0
  have c1509 : b432 → False := by
    intro h0
    have w0 : ¬b427 := fun hh => c1501 hh
    have w1 : ¬b431 := fun hh => c1495 hh
    exact c759 h0 w0 w1
  have c1536 : ¬p94 → False := by
    intro h0
    have w0 : ¬p9 := fun hh => c1507 hh
    exact c1319 w0 h0
  have c1539 : ¬b424 → False := by
    intro h0
    have w0 : ¬b432 := fun hh => c1509 hh
    have w1 : b433 := Classical.byContradiction (fun hh => c1464 hh)
    exact c762 w1 h0 w0
  have c1547 : b423 → False := by
    intro h0
    have w0 : p94 := Classical.byContradiction (fun hh => c1536 hh)
    have w1 : ¬p35 := fun hh => c1471 hh
    exact c731 h0 w0 w1
  have c1548 : False := by
    have w0 : b424 := Classical.byContradiction (fun hh => c1539 hh)
    have w1 : ¬b423 := fun hh => c1547 hh
    exact c733 w0 w1
  exact c1548

end DirectQ4_15
#print axioms DirectQ4_15.u15_6
