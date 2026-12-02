import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_5
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule1 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule2 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule3 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule4 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule5 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule6 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule7 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule8 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule9 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule10 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule13 (x y : Prop) : ¬((x) ∧ (¬y)) → x → ¬y → False := by tauto

private theorem gateRule14 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule15 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule16 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule17 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule18 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule19 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule20 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule21 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule22 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule23 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule24 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule25 (x y : Prop) : ((¬x) ∨ (¬y)) → x → y → False := by tauto

private theorem gateRule26 (x y : Prop) : ((¬x) ∨ (y)) → x → ¬y → False := by tauto
private theorem ar5_0_161 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_0_162 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬((k + (2 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar5_0_164 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_0_165 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2) ≥ 1) → False := by omega
private theorem ar5_0_166 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar5_0_168 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + r1 + (-1 * r2)) ≤ 2) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_0_169 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ 0) → False := by omega
theorem u5_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((¬(((r1 + r2 + r3 + k) % 2) = 0)) ∨ (r2 ≤ 1) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 1)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (if (((2 * r2) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 1)) ∧ (¬((r1 + k + (-1 * r2)) ≤ -2))) else (((k + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + r2 + (-1 * r3)) ≤ 0) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ -1)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -2))))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))))) else (((k + r0 + r1 + (-1 * r2)) ≤ 2) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 3))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)))))))) := by
  classical
  let p1 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p2 : Prop := (r0 ≤ 0)
  let p3 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p4 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p5 : Prop := (r2 ≤ 1)
  let p6 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p7 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p8 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p9 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p10 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p11 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p12 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ -1)
  let p13 : Prop := ((r1 + r2) ≥ 1)
  let p14 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p15 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p16 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p17 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p19 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p20 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p21 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p22 : Prop := (((2 * r2) + (-1 * r3)) ≤ -1)
  let p23 : Prop := (((2 * r1) + k + (-1 * r2)) ≤ -1)
  let p24 : Prop := ((r1 + k + (-1 * r2)) ≤ -2)
  let p25 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p26 : Prop := (((2 * r2) + (-1 * r3)) ≤ 1)
  let p27 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p29 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 2)
  let p30 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p31 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -1)
  let p32 : Prop := (((2 * r1) + r2) ≤ 1)
  let p33 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p34 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 3)
  let p35 : Prop := (r0 ≤ 1)
  let p36 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p37 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p38 : Prop := (r2 ≤ 2)
  let p39 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p40 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p41 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let b42 : Prop := ((p5) ∨ (¬p6))
  let b43 : Prop := ((¬p4) ∨ (b42))
  let b44 : Prop := ((p3) ∧ (b43))
  let b45 : Prop := ((¬p13) ∧ (¬p14))
  let b46 : Prop := ((¬p12) ∧ (b45))
  let b47 : Prop := ((p11) ∧ (b46))
  let b48 : Prop := ((¬p12) ∧ (¬p18))
  let b49 : Prop := ((p17) ∧ (b48))
  let b50 : Prop := ((p11) ∧ (b49))
  let b51 : Prop := ((p16) ∧ (b50))
  let b52 : Prop := ((p15) ∨ (b51))
  let b53 : Prop := ((p10) ∧ (b47) ∨ ¬(p10) ∧ (b52))
  let b54 : Prop := ((¬p17) ∧ (¬p19))
  let b55 : Prop := ((p9) ∧ (b53) ∨ ¬(p9) ∧ (b54))
  let b56 : Prop := ((p8) ∧ (b55))
  let b57 : Prop := ((p7) ∧ (b56))
  let b58 : Prop := ((¬p13) ∧ (¬p24))
  let b59 : Prop := ((¬p23) ∧ (b58))
  let b60 : Prop := ((p11) ∧ (b59))
  let b61 : Prop := ((¬p23) ∧ (¬p28))
  let b62 : Prop := ((p27) ∧ (b61))
  let b63 : Prop := ((p11) ∧ (b62))
  let b64 : Prop := ((p26) ∧ (b63))
  let b65 : Prop := ((p25) ∨ (b64))
  let b66 : Prop := ((p22) ∧ (b60) ∨ ¬(p22) ∧ (b65))
  let b67 : Prop := ((¬p27) ∧ (¬p19))
  let b68 : Prop := ((p21) ∧ (b66) ∨ ¬(p21) ∧ (b67))
  let b69 : Prop := ((p20) ∧ (b68))
  let b70 : Prop := ((b57) ∨ (b69))
  let b71 : Prop := ((b44) ∨ (b70))
  let b72 : Prop := ((p33) ∧ (¬p34))
  let b73 : Prop := ((p31) ∧ (¬p32) ∨ ¬(p31) ∧ (b72))
  let b74 : Prop := ((p30) ∧ (b73))
  let b75 : Prop := ((p11) ∧ (¬p36))
  let b76 : Prop := ((p18) ∧ (b75))
  let b77 : Prop := ((p37) ∧ (¬p19))
  let b78 : Prop := ((p11) ∧ (b77))
  let b79 : Prop := ((p38) ∧ (¬p39) ∨ ¬(p38) ∧ (¬p40))
  let b80 : Prop := ((¬p19) ∧ (b79))
  let b81 : Prop := ((p17) ∧ (b78) ∨ ¬(p17) ∧ (b80))
  let b82 : Prop := ((p9) ∧ (b76) ∨ ¬(p9) ∧ (b81))
  let b83 : Prop := ((p8) ∧ (b82))
  let b84 : Prop := ((p41) ∧ (¬p4))
  let b85 : Prop := ((p3) ∧ (b84))
  let b86 : Prop := ((b83) ∨ (b85))
  let b87 : Prop := ((p35) ∧ (b86))
  let b88 : Prop := ((b74) ∨ (b87))
  let b89 : Prop := ((p29) ∨ (b88))
  let b90 : Prop := ((p2) ∧ (¬b71) ∨ ¬(p2) ∧ (b89))
  let b91 : Prop := ((¬p1) ∨ (b90))
  simp only [ite_prop_iff_or]
  change b91
  apply Classical.byContradiction
  intro bad
  have c7 : b44 → ¬p3 → False := gateRule0 p3 b43
  have c48 : b57 → ¬p7 → False := gateRule0 p7 b56
  have c51 : b58 → p13 → False := gateRule1 p13 p24
  have c55 : b59 → ¬b58 → False := gateRule2 p23 b58
  have c58 : b60 → ¬b59 → False := gateRule3 p11 b59
  have c63 : b62 → ¬p27 → False := gateRule0 p27 b61
  have c67 : b63 → ¬b62 → False := gateRule3 p11 b62
  have c70 : b64 → ¬b63 → False := gateRule3 p26 b63
  have c74 : b65 → ¬p25 → ¬b64 → False := gateRule4 p25 b64
  have c76 : p22 → ¬b60 → b66 → False := gateRule5 p22 b60 b65
  have c78 : ¬p22 → ¬b65 → b66 → False := gateRule6 p22 b60 b65
  have c80 : b67 → p19 → False := gateRule7 p27 p19
  have c83 : p21 → ¬b66 → b68 → False := gateRule5 p21 b66 b67
  have c85 : ¬p21 → ¬b67 → b68 → False := gateRule6 p21 b66 b67
  have c87 : b69 → ¬b68 → False := gateRule3 p20 b68
  have c91 : b70 → ¬b57 → ¬b69 → False := gateRule4 b57 b69
  have c94 : b71 → ¬b44 → ¬b70 → False := gateRule4 b44 b70
  have c150 : ¬b89 → p29 → False := gateRule8 p29 b88
  have c153 : p2 → ¬b71 → ¬b90 → False := gateRule9 p2 b71 b89
  have c155 : ¬p2 → b89 → ¬b90 → False := gateRule10 p2 b71 b89
  have c157 : ¬b91 → ¬p1 → False := gateRule11 p1 b90
  have c158 : ¬b91 → b90 → False := gateRule12 p1 b90
  have c160 : b91 → False := bad
  have c161 : p3 → p1 → False := ar5_0_161 k r0 r1 r2 r3 dom
  have c162 : p1 → ¬p19 → False := ar5_0_162 k r0 r1 r2 r3 dom
  have c164 : p1 → p7 → False := ar5_0_164 k r0 r1 r2 r3 dom
  have c165 : ¬p13 → False := ar5_0_165 k r0 r1 r2 r3 dom
  have c166 : p25 → False := ar5_0_166 k r0 r1 r2 r3 dom
  have c168 : ¬p29 → p1 → False := ar5_0_168 k r0 r1 r2 r3 dom
  have c169 : p27 → False := ar5_0_169 k r0 r1 r2 r3 dom
  have c170 : ¬p1 → False := by
    intro h0
    have w0 : ¬b91 := fun hh => c160 hh
    exact c157 w0 h0
  have c171 : b90 → False := by
    intro h0
    have w0 : ¬b91 := fun hh => c160 hh
    exact c158 w0 h0
  have c172 : p3 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c170 hh)
    exact c161 h0 w0
  have c173 : b44 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c172 hh
    exact c7 h0 w0
  have c175 : ¬p19 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c170 hh)
    exact c162 w0 h0
  have c177 : b67 → False := by
    intro h0
    have w0 : p19 := Classical.byContradiction (fun hh => c175 hh)
    exact c80 h0 w0
  have c181 : p7 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c170 hh)
    exact c164 w0 h0
  have c182 : b57 → False := by
    intro h0
    have w0 : ¬p7 := fun hh => c181 hh
    exact c48 h0 w0
  have c184 : b58 → False := by
    intro h0
    have w0 : p13 := Classical.byContradiction (fun hh => c165 hh)
    exact c51 h0 w0
  have c186 : b59 → False := by
    intro h0
    have w0 : ¬b58 := fun hh => c184 hh
    exact c55 h0 w0
  have c188 : b60 → False := by
    intro h0
    have w0 : ¬b59 := fun hh => c186 hh
    exact c58 h0 w0
  have c189 : ¬p29 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c170 hh)
    exact c168 h0 w0
  have c190 : ¬b89 → False := by
    intro h0
    have w0 : p29 := Classical.byContradiction (fun hh => c189 hh)
    exact c150 h0 w0
  have c191 : ¬p2 → False := by
    intro h0
    have w0 : b89 := Classical.byContradiction (fun hh => c190 hh)
    have w1 : ¬b90 := fun hh => c171 hh
    exact c155 h0 w0 w1
  have c192 : ¬b71 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c191 hh)
    have w1 : ¬b90 := fun hh => c171 hh
    exact c153 w0 h0 w1
  have c193 : ¬b70 → False := by
    intro h0
    have w0 : b71 := Classical.byContradiction (fun hh => c192 hh)
    have w1 : ¬b44 := fun hh => c173 hh
    exact c94 w0 w1 h0
  have c194 : ¬b69 → False := by
    intro h0
    have w0 : b70 := Classical.byContradiction (fun hh => c193 hh)
    have w1 : ¬b57 := fun hh => c182 hh
    exact c91 w0 w1 h0
  have c196 : ¬b68 → False := by
    intro h0
    have w0 : b69 := Classical.byContradiction (fun hh => c194 hh)
    exact c87 w0 h0
  have c197 : ¬p21 → False := by
    intro h0
    have w0 : b68 := Classical.byContradiction (fun hh => c196 hh)
    have w1 : ¬b67 := fun hh => c177 hh
    exact c85 h0 w1 w0
  have c198 : ¬b66 → False := by
    intro h0
    have w0 : p21 := Classical.byContradiction (fun hh => c197 hh)
    have w1 : b68 := Classical.byContradiction (fun hh => c196 hh)
    exact c83 w0 h0 w1
  have c199 : p22 → False := by
    intro h0
    have w0 : b66 := Classical.byContradiction (fun hh => c198 hh)
    have w1 : ¬b60 := fun hh => c188 hh
    exact c76 h0 w1 w0
  have c200 : ¬b65 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c199 hh
    have w1 : b66 := Classical.byContradiction (fun hh => c198 hh)
    exact c78 w0 h0 w1
  have c201 : ¬b64 → False := by
    intro h0
    have w0 : b65 := Classical.byContradiction (fun hh => c200 hh)
    have w1 : ¬p25 := fun hh => c166 hh
    exact c74 w0 w1 h0
  have c203 : ¬b63 → False := by
    intro h0
    have w0 : b64 := Classical.byContradiction (fun hh => c201 hh)
    exact c70 w0 h0
  have c205 : ¬b62 → False := by
    intro h0
    have w0 : b63 := Classical.byContradiction (fun hh => c203 hh)
    exact c67 w0 h0
  have c206 : ¬p27 → False := by
    intro h0
    have w0 : b62 := Classical.byContradiction (fun hh => c205 hh)
    exact c63 w0 h0
  have c210 : False := by
    have w0 : p27 := Classical.byContradiction (fun hh => c206 hh)
    exact c169 w0
  exact c210

private theorem ar5_1_328 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → (r1 ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar5_1_329 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_1_332 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ((k + (2 * r0) + (-1 * r2)) ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar5_1_333 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → (r1 ≤ 0) → False := by omega
private theorem ar5_1_334 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ((k + (2 * r0) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_1_335 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → (r2 ≤ 1) → False := by omega
private theorem ar5_1_336 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬((k + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_1_337 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → (r0 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar5_1_338 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r0) + (-1 * r2)) ≤ 0) → ¬(r0 ≤ 0) → False := by omega
theorem u5_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 2)) else (((k + r1 + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0)))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r0 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r0 + r2) ≥ -2) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r0 + r2) ≥ 2)) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 8))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))) else ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 8)))) := by
  classical
  let p1 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -1)
  let p2 : Prop := (((2 * r1) + r2) ≤ 2)
  let p3 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p4 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p5 : Prop := (r0 ≤ 0)
  let p6 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p7 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p8 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p9 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p10 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p11 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p12 : Prop := ((r1 + r2) ≥ 0)
  let p13 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p14 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p15 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p16 : Prop := ((r1 + r2) ≥ -2)
  let p17 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p19 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p20 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p21 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p22 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p23 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p24 : Prop := (r1 ≤ 0)
  let p25 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p26 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p27 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p28 : Prop := ((r0 + r2) ≥ 0)
  let p29 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r0 + r2) ≥ -2)
  let p31 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p32 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 1)
  let p33 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p34 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p35 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p36 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p37 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p38 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 0)
  let p39 : Prop := ((r0 + r2) ≥ 2)
  let p40 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ -1)
  let p41 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p42 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p43 : Prop := (r2 ≤ 2)
  let p44 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p45 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p46 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p47 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p48 : Prop := ((r1 + (3 * r2)) ≤ 8)
  let p49 : Prop := (r2 ≤ 1)
  let p50 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p51 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p52 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p53 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p54 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p55 : Prop := (r1 ≤ 2)
  let p56 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p57 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p58 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p59 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p60 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p61 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p62 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p63 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p64 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p65 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p66 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p67 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p68 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p69 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p70 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p71 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p72 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p73 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p74 : Prop := ((r1 + r2) ≥ 2)
  let p75 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p76 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p77 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p78 : Prop := ((r0 + (3 * r2)) ≤ 8)
  let b79 : Prop := ((p3) ∧ (¬p4))
  let b80 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b79))
  let b81 : Prop := ((¬p11) ∧ (¬p12))
  let b82 : Prop := ((p10) ∧ (b81))
  let b83 : Prop := ((p13) ∧ (¬p14))
  let b84 : Prop := ((p9) ∧ (b82) ∨ ¬(p9) ∧ (b83))
  let b85 : Prop := ((p17) ∧ (¬p18))
  let b86 : Prop := ((p16) ∧ (b85))
  let b87 : Prop := ((p15) ∧ (b86))
  let b88 : Prop := ((p8) ∧ (b84) ∨ ¬(p8) ∧ (b87))
  let b89 : Prop := ((¬p19) ∧ (¬p20))
  let b90 : Prop := ((p7) ∧ (b88) ∨ ¬(p7) ∧ (b89))
  let b91 : Prop := ((p6) ∧ (b90))
  let b92 : Prop := ((¬p23) ∧ (¬p24))
  let b93 : Prop := ((p22) ∧ (b92))
  let b94 : Prop := ((p21) ∧ (b93))
  let b95 : Prop := ((b91) ∨ (b94))
  let b96 : Prop := ((p5) ∧ (b95))
  let b97 : Prop := ((¬p27) ∧ (¬p28))
  let b98 : Prop := ((p10) ∧ (b97))
  let b99 : Prop := ((p13) ∧ (¬p29))
  let b100 : Prop := ((p26) ∧ (b98) ∨ ¬(p26) ∧ (b99))
  let b101 : Prop := ((p31) ∧ (¬p18))
  let b102 : Prop := ((p30) ∧ (b101))
  let b103 : Prop := ((p15) ∧ (b102))
  let b104 : Prop := ((p8) ∧ (b100) ∨ ¬(p8) ∧ (b103))
  let b105 : Prop := ((¬p32) ∧ (¬p33))
  let b106 : Prop := ((p25) ∧ (b104) ∨ ¬(p25) ∧ (b105))
  let b107 : Prop := ((p6) ∧ (b106))
  let b108 : Prop := ((¬p35) ∧ (¬p5))
  let b109 : Prop := ((p34) ∧ (b108))
  let b110 : Prop := ((p21) ∧ (b109))
  let b111 : Prop := ((b107) ∨ (b110))
  let b112 : Prop := ((p36) ∧ (p37))
  let b113 : Prop := ((p24) ∧ (b111) ∨ ¬(p24) ∧ (b112))
  let b114 : Prop := ((¬p39) ∧ (¬p27))
  let b115 : Prop := ((¬p38) ∧ (b114))
  let b116 : Prop := ((p10) ∧ (b115))
  let b117 : Prop := ((¬p38) ∧ (¬p42))
  let b118 : Prop := ((p32) ∧ (b117))
  let b119 : Prop := ((p10) ∧ (b118))
  let b120 : Prop := ((p41) ∧ (b119))
  let b121 : Prop := ((p40) ∨ (b120))
  let b122 : Prop := ((p15) ∧ (b116) ∨ ¬(p15) ∧ (b121))
  let b123 : Prop := ((p25) ∧ (b122) ∨ ¬(p25) ∧ (b105))
  let b124 : Prop := ((p6) ∧ (b123))
  let b125 : Prop := ((¬p35) ∨ (¬p44))
  let b126 : Prop := ((p43) ∨ (b125))
  let b127 : Prop := ((p21) ∧ (b126))
  let b128 : Prop := ((b124) ∨ (b127))
  let b129 : Prop := ((p36) ∧ (p45))
  let b130 : Prop := ((¬p47) ∨ (p48))
  let b131 : Prop := ((p46) ∧ (b130))
  let b132 : Prop := ((b129) ∨ (b131))
  let b133 : Prop := ((p24) ∧ (b128) ∨ ¬(p24) ∧ (b132))
  let b134 : Prop := ((p10) ∧ (¬p52))
  let b135 : Prop := ((p51) ∧ (b134))
  let b136 : Prop := ((p54) ∧ (¬p33))
  let b137 : Prop := ((p10) ∧ (b136))
  let b138 : Prop := ((p55) ∧ (¬p56) ∨ ¬(p55) ∧ (¬p57))
  let b139 : Prop := ((¬p33) ∧ (b138))
  let b140 : Prop := ((p53) ∧ (b137) ∨ ¬(p53) ∧ (b139))
  let b141 : Prop := ((p50) ∧ (b135) ∨ ¬(p50) ∧ (b140))
  let b142 : Prop := ((p6) ∧ (b141))
  let b143 : Prop := ((p58) ∧ (¬p59))
  let b144 : Prop := ((p21) ∧ (b143))
  let b145 : Prop := ((b142) ∨ (b144))
  let b146 : Prop := ((¬p64) ∨ (¬p36))
  let b147 : Prop := ((p62) ∧ (¬p63) ∨ ¬(p62) ∧ (b146))
  let b148 : Prop := ((¬p66) ∨ (¬p67))
  let b149 : Prop := ((p26) ∧ (¬p65) ∨ ¬(p26) ∧ (b148))
  let b150 : Prop := ((p61) ∧ (b147) ∨ ¬(p61) ∧ (b149))
  let b151 : Prop := ((p60) ∧ (b150))
  let b152 : Prop := ((¬p70) ∧ (¬p71))
  let b153 : Prop := ((p69) ∧ (b152))
  let b154 : Prop := ((p68) ∧ (b153))
  let b155 : Prop := ((b151) ∨ (b154))
  let b156 : Prop := ((p49) ∧ (b145) ∨ ¬(p49) ∧ (b155))
  let b157 : Prop := ((¬p23) ∨ (¬p72))
  let b158 : Prop := ((p43) ∨ (b157))
  let b159 : Prop := ((p21) ∧ (b158))
  let b160 : Prop := ((¬p74) ∧ (¬p11))
  let b161 : Prop := ((¬p73) ∧ (b160))
  let b162 : Prop := ((p10) ∧ (b161))
  let b163 : Prop := ((¬p73) ∧ (¬p76))
  let b164 : Prop := ((p19) ∧ (b163))
  let b165 : Prop := ((p10) ∧ (b164))
  let b166 : Prop := ((p41) ∧ (b165))
  let b167 : Prop := ((p75) ∨ (b166))
  let b168 : Prop := ((p15) ∧ (b162) ∨ ¬(p15) ∧ (b167))
  let b169 : Prop := ((p7) ∧ (b168) ∨ ¬(p7) ∧ (b89))
  let b170 : Prop := ((p6) ∧ (b169))
  let b171 : Prop := ((b159) ∨ (b170))
  let b172 : Prop := ((¬p77) ∨ (p78))
  let b173 : Prop := ((p5) ∧ (b171) ∨ ¬(p5) ∧ (b172))
  let b174 : Prop := ((¬p45) ∨ (b173))
  let b175 : Prop := ((b156) ∨ (b174))
  let b176 : Prop := ((b133) ∨ (b175))
  let b177 : Prop := ((b113) ∨ (b176))
  let b178 : Prop := ((b96) ∨ (b177))
  let b179 : Prop := ((b80) ∨ (b178))
  simp only [ite_prop_iff_or]
  change b179
  apply Classical.byContradiction
  intro bad
  have c3 : ¬b79 → p3 → ¬p4 → False := gateRule13 p3 p4
  have c6 : ¬p1 → b79 → ¬b80 → False := gateRule10 p1 p2 b79
  have c163 : ¬b129 → p36 → p45 → False := gateRule14 p36 p45
  have c170 : ¬b132 → b129 → False := gateRule8 b129 b131
  have c175 : ¬p24 → b132 → ¬b133 → False := gateRule15 p24 b128 b132
  have c217 : ¬b146 → ¬p36 → False := gateRule16 p64 p36
  have c221 : ¬p62 → b146 → ¬b147 → False := gateRule10 p62 p63 b146
  have c230 : p61 → b147 → ¬b150 → False := gateRule17 p61 b147 b149
  have c236 : ¬b151 → p60 → b150 → False := gateRule14 p60 b150
  have c246 : ¬b155 → b151 → False := gateRule8 b151 b154
  have c251 : ¬p49 → b155 → ¬b156 → False := gateRule15 p49 b145 b155
  have c307 : ¬b174 → ¬p45 → False := gateRule11 p45 b173
  have c310 : ¬b175 → b156 → False := gateRule8 b156 b174
  have c311 : ¬b175 → b174 → False := gateRule18 b156 b174
  have c313 : ¬b176 → b133 → False := gateRule8 b133 b175
  have c314 : ¬b176 → b175 → False := gateRule18 b133 b175
  have c317 : ¬b177 → b176 → False := gateRule18 b113 b176
  have c320 : ¬b178 → b177 → False := gateRule18 b96 b177
  have c322 : ¬b179 → b80 → False := gateRule8 b80 b178
  have c323 : ¬b179 → b178 → False := gateRule18 b80 b178
  have c325 : b179 → False := bad
  have c328 : ¬p49 → p24 → ¬p60 → False := ar5_1_328 k r0 r1 r2 r3 dom
  have c329 : p1 → False := ar5_1_329 k r0 r1 r2 r3 dom
  have c332 : ¬p61 → p4 → p24 → False := ar5_1_332 k r0 r1 r2 r3 dom
  have c333 : p36 → p24 → False := ar5_1_333 k r0 r1 r2 r3 dom
  have c334 : p62 → p4 → False := ar5_1_334 k r0 r1 r2 r3 dom
  have c335 : p45 → p49 → False := ar5_1_335 k r0 r1 r2 r3 dom
  have c336 : p45 → ¬p3 → False := ar5_1_336 k r0 r1 r2 r3 dom
  have c337 : ¬p24 → p5 → ¬p36 → False := ar5_1_337 k r0 r1 r2 r3 dom
  have c338 : p4 → ¬p5 → False := ar5_1_338 k r0 r1 r2 r3 dom
  have c339 : b80 → False := by
    intro h0
    have w0 : ¬b179 := fun hh => c325 hh
    exact c322 w0 h0
  have c340 : b178 → False := by
    intro h0
    have w0 : ¬b179 := fun hh => c325 hh
    exact c323 w0 h0
  have c342 : b177 → False := by
    intro h0
    have w0 : ¬b178 := fun hh => c340 hh
    exact c320 w0 h0
  have c344 : b176 → False := by
    intro h0
    have w0 : ¬b177 := fun hh => c342 hh
    exact c317 w0 h0
  have c345 : b133 → False := by
    intro h0
    have w0 : ¬b176 := fun hh => c344 hh
    exact c313 w0 h0
  have c346 : b175 → False := by
    intro h0
    have w0 : ¬b176 := fun hh => c344 hh
    exact c314 w0 h0
  have c347 : b156 → False := by
    intro h0
    have w0 : ¬b175 := fun hh => c346 hh
    exact c310 w0 h0
  have c348 : b174 → False := by
    intro h0
    have w0 : ¬b175 := fun hh => c346 hh
    exact c311 w0 h0
  have c349 : ¬p45 → False := by
    intro h0
    have w0 : ¬b174 := fun hh => c348 hh
    exact c307 w0 h0
  have c351 : b79 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c329 hh
    have w1 : ¬b80 := fun hh => c339 hh
    exact c6 w0 h0 w1
  have c352 : p49 → False := by
    intro h0
    have w0 : p45 := Classical.byContradiction (fun hh => c349 hh)
    exact c335 w0 h0
  have c353 : b155 → False := by
    intro h0
    have w0 : ¬p49 := fun hh => c352 hh
    have w1 : ¬b156 := fun hh => c347 hh
    exact c251 w0 h0 w1
  have c354 : b151 → False := by
    intro h0
    have w0 : ¬b155 := fun hh => c353 hh
    exact c246 w0 h0
  have c356 : ¬p3 → False := by
    intro h0
    have w0 : p45 := Classical.byContradiction (fun hh => c349 hh)
    exact c336 w0 h0
  have c357 : ¬p4 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c356 hh)
    have w1 : ¬b79 := fun hh => c351 hh
    exact c3 w1 w0 h0
  have c359 : p62 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c357 hh)
    exact c334 h0 w0
  have c361 : ¬p5 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c357 hh)
    exact c338 w0 h0
  have c371 : ¬p24 → False := by
    intro h0
    have w0 : ¬b133 := fun hh => c345 hh
    have w1 : p5 := Classical.byContradiction (fun hh => c361 hh)
    have w2 : p45 := Classical.byContradiction (fun hh => c349 hh)
    have w3 : ¬b132 := fun hh => c175 h0 hh w0
    have w4 : p36 := Classical.byContradiction (fun hh => c337 h0 w1 hh)
    have w5 : ¬b129 := fun hh => c170 w3 hh
    exact c163 w5 w4 w2
  have c375 : ¬p60 → False := by
    intro h0
    have w0 : p24 := Classical.byContradiction (fun hh => c371 hh)
    have w1 : ¬p49 := fun hh => c352 hh
    exact c328 w1 w0 h0
  have c376 : p36 → False := by
    intro h0
    have w0 : p24 := Classical.byContradiction (fun hh => c371 hh)
    exact c333 h0 w0
  have c377 : ¬p61 → False := by
    intro h0
    have w0 : p24 := Classical.byContradiction (fun hh => c371 hh)
    have w1 : p4 := Classical.byContradiction (fun hh => c357 hh)
    exact c332 h0 w1 w0
  have c382 : b150 → False := by
    intro h0
    have w0 : p60 := Classical.byContradiction (fun hh => c375 hh)
    have w1 : ¬b151 := fun hh => c354 hh
    exact c236 w1 w0 h0
  have c385 : ¬b146 → False := by
    intro h0
    have w0 : ¬p36 := fun hh => c376 hh
    exact c217 h0 w0
  have c386 : b147 → False := by
    intro h0
    have w0 : p61 := Classical.byContradiction (fun hh => c377 hh)
    have w1 : ¬b150 := fun hh => c382 hh
    exact c230 w0 h0 w1
  have c387 : False := by
    have w0 : b146 := Classical.byContradiction (fun hh => c385 hh)
    have w1 : ¬b147 := fun hh => c386 hh
    have w2 : ¬p62 := fun hh => c359 hh
    exact c221 w2 w0 w1
  exact c387

private theorem ar5_2_147 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_2_150 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_2_151 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r2)) ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
theorem u5_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 ≤ 0) ∨ ((r0 + (-1 * r3)) ≥ -1) ∨ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))))) ∨ (¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)))))) := by
  classical
  let p1 : Prop := (r1 ≤ 0)
  let p2 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p3 : Prop := (r2 ≤ 1)
  let p4 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p5 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p6 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p7 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p8 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p9 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p10 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p11 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p12 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p13 : Prop := (r0 ≤ 0)
  let p14 : Prop := ((r0 + (-1 * r3)) ≥ -1)
  let p15 : Prop := (((1 + r0 + r3 + k + r2) % 2) = 0)
  let p16 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p17 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p18 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p19 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p20 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p21 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p22 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p23 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let p24 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p25 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p26 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p27 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p28 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p29 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p30 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p31 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p32 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p33 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p34 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p35 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p36 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p37 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let b38 : Prop := ((¬p4) ∨ (¬p5))
  let b39 : Prop := ((p3) ∨ (b38))
  let b40 : Prop := ((p2) ∧ (b39))
  let b41 : Prop := ((¬p10) ∨ (¬p11))
  let b42 : Prop := ((p9) ∨ (b41))
  let b43 : Prop := ((p8) ∨ (b42))
  let b44 : Prop := ((p7) ∧ (b43))
  let b45 : Prop := ((p6) ∧ (b44))
  let b46 : Prop := ((¬p15) ∨ (¬p16))
  let b47 : Prop := ((p14) ∨ (b46))
  let b48 : Prop := ((p13) ∨ (b47))
  let b49 : Prop := ((p12) ∧ (b48))
  let b50 : Prop := ((b45) ∨ (b49))
  let b51 : Prop := ((b40) ∨ (b50))
  let b52 : Prop := ((p2) ∧ (p18))
  let b53 : Prop := ((p17) ∧ (b52))
  let b54 : Prop := ((¬p20) ∨ (p21))
  let b55 : Prop := ((p2) ∧ (b54))
  let b56 : Prop := ((p19) ∧ (b55))
  let b57 : Prop := ((¬p22) ∨ (p23))
  let b58 : Prop := ((p6) ∧ (b57))
  let b59 : Prop := ((p19) ∧ (b58))
  let b60 : Prop := ((b56) ∨ (b59))
  let b61 : Prop := ((b53) ∨ (b60))
  let b62 : Prop := ((p1) ∧ (b51) ∨ ¬(p1) ∧ (b61))
  let b63 : Prop := ((¬p25) ∨ (¬p26))
  let b64 : Prop := ((p3) ∨ (b63))
  let b65 : Prop := ((p2) ∧ (b64))
  let b66 : Prop := ((¬p28) ∨ (p29))
  let b67 : Prop := ((¬p27) ∨ (b66))
  let b68 : Prop := ((p1) ∨ (b67))
  let b69 : Prop := ((p12) ∧ (b68))
  let b70 : Prop := ((¬p32) ∨ (¬p33))
  let b71 : Prop := ((p31) ∨ (b70))
  let b72 : Prop := ((p30) ∨ (b71))
  let b73 : Prop := ((p7) ∧ (b72))
  let b74 : Prop := ((p6) ∧ (b73))
  let b75 : Prop := ((b69) ∨ (b74))
  let b76 : Prop := ((b65) ∨ (b75))
  let b77 : Prop := ((¬p34) ∨ (p35))
  let b78 : Prop := ((p2) ∧ (b77))
  let b79 : Prop := ((¬p36) ∨ (p37))
  let b80 : Prop := ((p6) ∧ (b79))
  let b81 : Prop := ((b78) ∨ (b80))
  let b82 : Prop := ((p13) ∧ (b76) ∨ ¬(p13) ∧ (b81))
  let b83 : Prop := ((¬p24) ∨ (b82))
  let b84 : Prop := ((b62) ∨ (b83))
  simp only [ite_prop_iff_or]
  change b84
  apply Classical.byContradiction
  intro bad
  have c92 : ¬b68 → p1 → False := gateRule8 p1 b67
  have c97 : ¬b69 → p12 → b68 → False := gateRule14 p12 b68
  have c113 : ¬b75 → b69 → False := gateRule8 b69 b74
  have c117 : ¬b76 → b75 → False := gateRule18 b65 b75
  have c134 : p13 → b76 → ¬b82 → False := gateRule17 p13 b76 b81
  have c138 : ¬b83 → ¬p24 → False := gateRule11 p24 b82
  have c139 : ¬b83 → b82 → False := gateRule12 p24 b82
  have c142 : ¬b84 → b83 → False := gateRule18 b62 b83
  have c144 : b84 → False := bad
  have c147 : ¬p13 → p24 → False := ar5_2_147 k r0 r1 r2 r3 dom
  have c150 : ¬p1 → p24 → False := ar5_2_150 k r0 r1 r2 r3 dom
  have c151 : ¬p12 → p24 → False := ar5_2_151 k r0 r1 r2 r3 dom
  have c153 : b83 → False := by
    intro h0
    have w0 : ¬b84 := fun hh => c144 hh
    exact c142 w0 h0
  have c154 : ¬p24 → False := by
    intro h0
    have w0 : ¬b83 := fun hh => c153 hh
    exact c138 w0 h0
  have c155 : b82 → False := by
    intro h0
    have w0 : ¬b83 := fun hh => c153 hh
    exact c139 w0 h0
  have c156 : ¬p13 → False := by
    intro h0
    have w0 : p24 := Classical.byContradiction (fun hh => c154 hh)
    exact c147 h0 w0
  have c158 : b76 → False := by
    intro h0
    have w0 : p13 := Classical.byContradiction (fun hh => c156 hh)
    have w1 : ¬b82 := fun hh => c155 hh
    exact c134 w0 h0 w1
  have c160 : b75 → False := by
    intro h0
    have w0 : ¬b76 := fun hh => c158 hh
    exact c117 w0 h0
  have c161 : b69 → False := by
    intro h0
    have w0 : ¬b75 := fun hh => c160 hh
    exact c113 w0 h0
  have c164 : ¬p1 → False := by
    intro h0
    have w0 : p24 := Classical.byContradiction (fun hh => c154 hh)
    exact c150 h0 w0
  have c166 : ¬b68 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c164 hh)
    exact c92 h0 w0
  have c169 : p12 → False := by
    intro h0
    have w0 : b68 := Classical.byContradiction (fun hh => c166 hh)
    have w1 : ¬b69 := fun hh => c161 hh
    exact c97 w1 h0 w0
  have c173 : False := by
    have w0 : ¬p12 := fun hh => c169 hh
    have w1 : p24 := Classical.byContradiction (fun hh => c154 hh)
    exact c151 w0 w1
  exact c173

private theorem ar5_3_195 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar5_3_196 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * k)) ≤ -1) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_3_197 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_3_199 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar5_3_200 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬((k + (2 * r1) + (-1 * r3)) ≤ 0) → False := by omega
theorem u5_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ 0) else ((¬((r1 + r2 + (-1 * k)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * k) + r2) ≤ 0) else ((¬((r1 + k + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 2)))))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)))))))) := by
  classical
  let p1 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p2 : Prop := (r0 ≤ 0)
  let p3 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p4 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p5 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p7 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p8 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p9 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p10 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p11 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 0)
  let p12 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p13 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p14 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p15 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p17 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p18 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p19 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p20 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p21 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 0)
  let p22 : Prop := ((r1 + k + (-1 * r2)) ≤ -2)
  let p23 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p24 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (-1 * r1)) ≤ 2)
  let p26 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p27 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p28 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p29 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p30 : Prop := (r0 ≤ 1)
  let p31 : Prop := (r2 ≤ 2)
  let p32 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p33 : Prop := (r1 ≤ 0)
  let p34 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p35 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p36 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p37 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p38 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p39 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p40 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p41 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p42 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p43 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p44 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p45 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p46 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p47 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let b48 : Prop := ((p4) ∧ (¬p5))
  let b49 : Prop := ((p3) ∧ (b48))
  let b50 : Prop := ((¬p13) ∨ (¬p14))
  let b51 : Prop := ((¬p12) ∨ (b50))
  let b52 : Prop := ((p10) ∧ (p11) ∨ ¬(p10) ∧ (b51))
  let b53 : Prop := ((p9) ∧ (b52))
  let b54 : Prop := ((p16) ∧ (¬p13) ∨ ¬(p16) ∧ (¬p17))
  let b55 : Prop := ((¬p15) ∧ (b54))
  let b56 : Prop := ((p8) ∧ (b53) ∨ ¬(p8) ∧ (b55))
  let b57 : Prop := ((p7) ∧ (b56))
  let b58 : Prop := ((p6) ∧ (b57))
  let b59 : Prop := ((¬p13) ∨ (¬p23))
  let b60 : Prop := ((¬p22) ∨ (b59))
  let b61 : Prop := ((p10) ∧ (p21) ∨ ¬(p10) ∧ (b60))
  let b62 : Prop := ((p20) ∧ (b61))
  let b63 : Prop := ((p24) ∧ (¬p13) ∨ ¬(p24) ∧ (¬p25))
  let b64 : Prop := ((¬p15) ∧ (b63))
  let b65 : Prop := ((p19) ∧ (b62) ∨ ¬(p19) ∧ (b64))
  let b66 : Prop := ((p18) ∧ (b65))
  let b67 : Prop := ((b58) ∨ (b66))
  let b68 : Prop := ((b49) ∨ (b67))
  let b69 : Prop := ((¬p28) ∨ (p29))
  let b70 : Prop := ((p27) ∧ (b69))
  let b71 : Prop := ((¬p15) ∧ (¬p31))
  let b72 : Prop := ((¬p9) ∧ (b71))
  let b73 : Prop := ((¬p8) ∧ (b72))
  let b74 : Prop := ((p7) ∧ (b73))
  let b75 : Prop := ((¬p33) ∧ (¬p34))
  let b76 : Prop := ((¬p32) ∧ (b75))
  let b77 : Prop := ((¬p5) ∧ (b76))
  let b78 : Prop := ((p3) ∧ (b77))
  let b79 : Prop := ((b74) ∨ (b78))
  let b80 : Prop := ((p30) ∧ (b79))
  let b81 : Prop := ((¬p37) ∨ (¬p38))
  let b82 : Prop := ((p35) ∧ (¬p36) ∨ ¬(p35) ∧ (b81))
  let b83 : Prop := ((¬p28) ∧ (¬p37))
  let b84 : Prop := ((¬p40) ∨ (p41))
  let b85 : Prop := ((p39) ∧ (b84))
  let b86 : Prop := ((p27) ∧ (p42))
  let b87 : Prop := ((p13) ∧ (¬p43))
  let b88 : Prop := ((p9) ∧ (b87))
  let b89 : Prop := ((p45) ∧ (¬p15))
  let b90 : Prop := ((p13) ∧ (b89))
  let b91 : Prop := ((p31) ∧ (¬p46) ∨ ¬(p31) ∧ (¬p47))
  let b92 : Prop := ((¬p15) ∧ (b91))
  let b93 : Prop := ((p44) ∧ (b90) ∨ ¬(p44) ∧ (b92))
  let b94 : Prop := ((p8) ∧ (b88) ∨ ¬(p8) ∧ (b93))
  let b95 : Prop := ((p7) ∧ (b94))
  let b96 : Prop := ((b95) ∨ (b49))
  let b97 : Prop := ((p30) ∧ (b96))
  let b98 : Prop := ((b86) ∨ (b97))
  let b99 : Prop := ((b85) ∨ (b98))
  let b100 : Prop := ((b83) ∨ (b99))
  let b101 : Prop := ((b82) ∨ (b100))
  let b102 : Prop := ((b80) ∨ (b101))
  let b103 : Prop := ((b70) ∨ (b102))
  let b104 : Prop := ((p26) ∨ (b103))
  let b105 : Prop := ((p2) ∧ (¬b68) ∨ ¬(p2) ∧ (b104))
  let b106 : Prop := ((¬p1) ∨ (b105))
  simp only [ite_prop_iff_or]
  change b106
  apply Classical.byContradiction
  intro bad
  have c4 : b49 → ¬p3 → False := gateRule0 p3 b48
  have c34 : b58 → ¬p6 → False := gateRule0 p6 b57
  have c47 : b62 → ¬p20 → False := gateRule0 p20 b61
  have c54 : b64 → p15 → False := gateRule19 p15 b63
  have c58 : p19 → ¬b62 → b65 → False := gateRule5 p19 b62 b64
  have c60 : ¬p19 → ¬b64 → b65 → False := gateRule6 p19 b62 b64
  have c62 : b66 → ¬b65 → False := gateRule3 p18 b65
  have c66 : b67 → ¬b58 → ¬b66 → False := gateRule4 b58 b66
  have c69 : b68 → ¬b49 → ¬b67 → False := gateRule4 b49 b67
  have c182 : p2 → ¬b68 → ¬b105 → False := gateRule9 p2 b68 b104
  have c186 : ¬b106 → ¬p1 → False := gateRule11 p1 b105
  have c187 : ¬b106 → b105 → False := gateRule12 p1 b105
  have c189 : b106 → False := bad
  have c195 : p1 → ¬p2 → False := ar5_3_195 k r0 r1 r2 r3 dom
  have c196 : p6 → p1 → False := ar5_3_196 k r0 r1 r2 r3 dom
  have c197 : p3 → p1 → False := ar5_3_197 k r0 r1 r2 r3 dom
  have c199 : p20 → False := ar5_3_199 k r0 r1 r2 r3 dom
  have c200 : p1 → ¬p15 → False := ar5_3_200 k r0 r1 r2 r3 dom
  have c201 : ¬p1 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c189 hh
    exact c186 w0 h0
  have c202 : b105 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c189 hh
    exact c187 w0 h0
  have c205 : ¬p2 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c201 hh)
    exact c195 w0 h0
  have c206 : ¬b68 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c205 hh)
    have w1 : ¬b105 := fun hh => c202 hh
    exact c182 w0 h0 w1
  have c207 : p6 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c201 hh)
    exact c196 h0 w0
  have c208 : b58 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c207 hh
    exact c34 h0 w0
  have c209 : p3 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c201 hh)
    exact c197 h0 w0
  have c210 : b49 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c209 hh
    exact c4 h0 w0
  have c213 : ¬b67 → False := by
    intro h0
    have w0 : ¬b49 := fun hh => c210 hh
    have w1 : b68 := Classical.byContradiction (fun hh => c206 hh)
    exact c69 w1 w0 h0
  have c214 : ¬b66 → False := by
    intro h0
    have w0 : b67 := Classical.byContradiction (fun hh => c213 hh)
    have w1 : ¬b58 := fun hh => c208 hh
    exact c66 w0 w1 h0
  have c216 : ¬b65 → False := by
    intro h0
    have w0 : b66 := Classical.byContradiction (fun hh => c214 hh)
    exact c62 w0 h0
  have c218 : b62 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c199 hh
    exact c47 h0 w0
  have c219 : p19 → False := by
    intro h0
    have w0 : ¬b62 := fun hh => c218 hh
    have w1 : b65 := Classical.byContradiction (fun hh => c216 hh)
    exact c58 h0 w0 w1
  have c220 : ¬b64 → False := by
    intro h0
    have w0 : ¬p19 := fun hh => c219 hh
    have w1 : b65 := Classical.byContradiction (fun hh => c216 hh)
    exact c60 w0 h0 w1
  have c221 : p15 → False := by
    intro h0
    have w0 : b64 := Classical.byContradiction (fun hh => c220 hh)
    exact c54 w0 h0
  have c223 : False := by
    have w0 : p1 := Classical.byContradiction (fun hh => c201 hh)
    have w1 : ¬p15 := fun hh => c221 hh
    exact c200 w0 w1
  exact c223

private theorem ar5_4_198 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_4_199 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬((k + (2 * r0) + (-1 * r3)) ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar5_4_200 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar5_4_201 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ((r3 + (-1 * k)) ≤ -1) → False := by omega
theorem u5_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (if (r1 ≤ 0) then (¬((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3)) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 0) then (((r0 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)))))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ ((r1 + (-1 * r0)) ≤ 0))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)))))) := by
  classical
  let p1 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p2 : Prop := (r1 ≤ 0)
  let p3 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p4 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p5 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p6 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p7 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p8 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p9 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p10 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p11 : Prop := (r2 ≤ 2)
  let p12 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p13 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p14 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p15 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p16 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p17 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p18 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p19 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p20 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p21 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p22 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p23 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p24 : Prop := (r1 ≤ 1)
  let p25 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p26 : Prop := (r0 ≤ 0)
  let p27 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p28 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p30 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p31 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p32 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p33 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p34 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p35 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p36 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p37 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p38 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p39 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p40 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p41 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p42 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p43 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p44 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p45 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p46 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p47 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p48 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p49 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p50 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p51 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p52 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p53 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p54 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p55 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let b56 : Prop := ((p6) ∧ (¬p7))
  let b57 : Prop := ((p5) ∧ (b56))
  let b58 : Prop := ((p9) ∧ (¬p10))
  let b59 : Prop := ((p6) ∧ (b58))
  let b60 : Prop := ((p11) ∧ (¬p12) ∨ ¬(p11) ∧ (¬p13))
  let b61 : Prop := ((¬p10) ∧ (b60))
  let b62 : Prop := ((p8) ∧ (b59) ∨ ¬(p8) ∧ (b61))
  let b63 : Prop := ((p4) ∧ (b57) ∨ ¬(p4) ∧ (b62))
  let b64 : Prop := ((p3) ∧ (b63))
  let b65 : Prop := ((p15) ∧ (¬p16))
  let b66 : Prop := ((p14) ∧ (b65))
  let b67 : Prop := ((b64) ∨ (b66))
  let b68 : Prop := ((p17) ∧ (p18))
  let b69 : Prop := ((p19) ∧ (p20))
  let b70 : Prop := ((p17) ∧ (b69))
  let b71 : Prop := ((¬p22) ∨ (p23))
  let b72 : Prop := ((p19) ∧ (b71))
  let b73 : Prop := ((p21) ∧ (b72))
  let b74 : Prop := ((p25) ∧ (¬p26))
  let b75 : Prop := ((p28) ∧ (¬p26))
  let b76 : Prop := ((p29) ∧ (¬p30) ∨ ¬(p29) ∧ (¬p13))
  let b77 : Prop := ((¬p26) ∧ (b76))
  let b78 : Prop := ((p27) ∧ (b75) ∨ ¬(p27) ∧ (b77))
  let b79 : Prop := ((p16) ∧ (b74) ∨ ¬(p16) ∧ (b78))
  let b80 : Prop := ((¬p32) ∧ (p21))
  let b81 : Prop := ((p31) ∧ (b80))
  let b82 : Prop := ((p24) ∧ (b79) ∨ ¬(p24) ∧ (b81))
  let b83 : Prop := ((¬p6) ∨ (¬p39))
  let b84 : Prop := ((¬p38) ∨ (b83))
  let b85 : Prop := ((p36) ∧ (p37) ∨ ¬(p36) ∧ (b84))
  let b86 : Prop := ((p35) ∧ (b85))
  let b87 : Prop := ((p41) ∧ (¬p6) ∨ ¬(p41) ∧ (¬p42))
  let b88 : Prop := ((¬p40) ∧ (b87))
  let b89 : Prop := ((p34) ∧ (b86) ∨ ¬(p34) ∧ (b88))
  let b90 : Prop := ((p33) ∧ (b89))
  let b91 : Prop := ((¬p6) ∨ (¬p48))
  let b92 : Prop := ((¬p47) ∨ (b91))
  let b93 : Prop := ((p36) ∧ (p46) ∨ ¬(p36) ∧ (b92))
  let b94 : Prop := ((p45) ∧ (b93))
  let b95 : Prop := ((p49) ∧ (¬p6) ∨ ¬(p49) ∧ (¬p50))
  let b96 : Prop := ((¬p40) ∧ (b95))
  let b97 : Prop := ((p44) ∧ (b94) ∨ ¬(p44) ∧ (b96))
  let b98 : Prop := ((p3) ∧ (b97))
  let b99 : Prop := ((p43) ∧ (b98))
  let b100 : Prop := ((p51) ∧ (¬p52))
  let b101 : Prop := ((p14) ∧ (b100))
  let b102 : Prop := ((b99) ∨ (b101))
  let b103 : Prop := ((b90) ∨ (b102))
  let b104 : Prop := ((p26) ∧ (b103))
  let b105 : Prop := ((¬p54) ∨ (p55))
  let b106 : Prop := ((p53) ∧ (b105))
  let b107 : Prop := ((p21) ∧ (b106))
  let b108 : Prop := ((b104) ∨ (b107))
  let b109 : Prop := ((b82) ∨ (b108))
  let b110 : Prop := ((b73) ∨ (b109))
  let b111 : Prop := ((b70) ∨ (b110))
  let b112 : Prop := ((b68) ∨ (b111))
  let b113 : Prop := ((p2) ∧ (¬b67) ∨ ¬(p2) ∧ (b112))
  let b114 : Prop := ((¬p1) ∨ (b113))
  simp only [ite_prop_iff_or]
  change b114
  apply Classical.byContradiction
  intro bad
  have c4 : b57 → ¬p5 → False := gateRule0 p5 b56
  have c8 : b58 → p10 → False := gateRule20 p9 p10
  have c11 : b59 → ¬b58 → False := gateRule3 p6 b58
  have c17 : b61 → p10 → False := gateRule19 p10 b60
  have c21 : p8 → ¬b59 → b62 → False := gateRule5 p8 b59 b61
  have c23 : ¬p8 → ¬b61 → b62 → False := gateRule6 p8 b59 b61
  have c25 : p4 → ¬b57 → b63 → False := gateRule5 p4 b57 b62
  have c27 : ¬p4 → ¬b62 → b63 → False := gateRule6 p4 b57 b62
  have c28 : b64 → ¬p3 → False := gateRule0 p3 b63
  have c29 : b64 → ¬b63 → False := gateRule3 p3 b63
  have c34 : b66 → ¬p14 → False := gateRule0 p14 b65
  have c39 : b67 → ¬b64 → ¬b66 → False := gateRule4 b64 b66
  have c185 : p2 → ¬b67 → ¬b113 → False := gateRule9 p2 b67 b112
  have c189 : ¬b114 → ¬p1 → False := gateRule11 p1 b113
  have c190 : ¬b114 → b113 → False := gateRule12 p1 b113
  have c192 : b114 → False := bad
  have c198 : ¬p2 → p1 → False := ar5_4_198 k r0 r1 r2 r3 dom
  have c199 : p2 → ¬p10 → p3 → False := ar5_4_199 k r0 r1 r2 r3 dom
  have c200 : p5 → False := ar5_4_200 k r0 r1 r2 r3 dom
  have c201 : p1 → p14 → False := ar5_4_201 k r0 r1 r2 r3 dom
  have c202 : ¬p1 → False := by
    intro h0
    have w0 : ¬b114 := fun hh => c192 hh
    exact c189 w0 h0
  have c203 : b113 → False := by
    intro h0
    have w0 : ¬b114 := fun hh => c192 hh
    exact c190 w0 h0
  have c213 : ¬p2 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c202 hh)
    exact c198 h0 w0
  have c214 : ¬b67 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c213 hh)
    have w1 : ¬b113 := fun hh => c203 hh
    exact c185 w0 h0 w1
  have c215 : ¬p10 → p3 → False := by
    intro h0 h1
    have w0 : p2 := Classical.byContradiction (fun hh => c213 hh)
    exact c199 w0 h0 h1
  have c216 : b57 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c200 hh
    exact c4 h0 w0
  have c217 : p14 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c202 hh)
    exact c201 w0 h0
  have c218 : b66 → False := by
    intro h0
    have w0 : ¬p14 := fun hh => c217 hh
    exact c34 h0 w0
  have c220 : ¬b64 → False := by
    intro h0
    have w0 : ¬b66 := fun hh => c218 hh
    have w1 : b67 := Classical.byContradiction (fun hh => c214 hh)
    exact c39 w1 h0 w0
  have c221 : ¬p3 → False := by
    intro h0
    have w0 : b64 := Classical.byContradiction (fun hh => c220 hh)
    exact c28 w0 h0
  have c222 : ¬b63 → False := by
    intro h0
    have w0 : b64 := Classical.byContradiction (fun hh => c220 hh)
    exact c29 w0 h0
  have c223 : ¬p10 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c221 hh)
    exact c215 h0 w0
  have c224 : p4 → False := by
    intro h0
    have w0 : b63 := Classical.byContradiction (fun hh => c222 hh)
    have w1 : ¬b57 := fun hh => c216 hh
    exact c25 h0 w1 w0
  have c225 : b58 → False := by
    intro h0
    have w0 : p10 := Classical.byContradiction (fun hh => c223 hh)
    exact c8 h0 w0
  have c226 : b61 → False := by
    intro h0
    have w0 : p10 := Classical.byContradiction (fun hh => c223 hh)
    exact c17 h0 w0
  have c227 : ¬b62 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c224 hh
    have w1 : b63 := Classical.byContradiction (fun hh => c222 hh)
    exact c27 w0 h0 w1
  have c228 : b59 → False := by
    intro h0
    have w0 : ¬b58 := fun hh => c225 hh
    exact c11 h0 w0
  have c229 : ¬p8 → False := by
    intro h0
    have w0 : ¬b61 := fun hh => c226 hh
    have w1 : b62 := Classical.byContradiction (fun hh => c227 hh)
    exact c23 h0 w0 w1
  have c230 : False := by
    have w0 : p8 := Classical.byContradiction (fun hh => c229 hh)
    have w1 : ¬b59 := fun hh => c228 hh
    have w2 : b62 := Classical.byContradiction (fun hh => c227 hh)
    exact c21 w0 w1 w2
  exact c230

private theorem ar5_5_400 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar5_5_401 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar5_5_405 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_5_406 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → False := by omega
private theorem ar5_5_409 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar5_5_411 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → (r2 ≤ 1) → False := by omega
private theorem ar5_5_413 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
theorem u5_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ -1) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -1))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r2) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∧ (¬((r2 + r1) ≥ 0))) else ((((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r2 + r1) ≥ -2) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (¬((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ -1)) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ ((r1 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0)))))))) := by
  classical
  let p1 : Prop := (r0 ≤ 0)
  let p2 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p3 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p4 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p5 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p6 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p7 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p8 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p9 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p10 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p11 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p12 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p13 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p14 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p15 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p16 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p17 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p18 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p19 : Prop := (r2 ≤ 1)
  let p20 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p21 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ -1)
  let p22 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p23 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p24 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p26 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p27 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p28 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p29 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p30 : Prop := ((k + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p31 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p32 : Prop := ((r2 + r1) ≥ 0)
  let p33 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p34 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 2)
  let p35 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p36 : Prop := ((r2 + r1) ≥ -2)
  let p37 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p38 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p39 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p40 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p41 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p42 : Prop := ((r1 + r2) ≥ 0)
  let p43 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p44 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p45 : Prop := ((r1 + r2) ≥ -2)
  let p46 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p47 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p48 : Prop := (r1 ≤ 0)
  let p49 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p50 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p51 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p52 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p53 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p54 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p55 : Prop := (r1 ≤ 2)
  let p56 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p57 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p58 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p59 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p60 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p61 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p62 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p63 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p64 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p65 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p66 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p67 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p68 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p69 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p70 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p71 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p72 : Prop := (r1 ≤ 1)
  let p73 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p74 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p75 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ -1)
  let p76 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p77 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p78 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 1)
  let p79 : Prop := ((r0 + r2 + (-1 * k)) ≤ 0)
  let p80 : Prop := (r2 ≤ 3)
  let p81 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p82 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p83 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p84 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p85 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p86 : Prop := (r2 ≤ 2)
  let p87 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p88 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p89 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let b90 : Prop := ((¬p4) ∧ (¬p5))
  let b91 : Prop := ((¬p3) ∧ (b90))
  let b92 : Prop := ((p2) ∧ (b91))
  let b93 : Prop := ((p7) ∧ (p8) ∨ ¬(p7) ∧ (¬p9))
  let b94 : Prop := ((p6) ∧ (b93))
  let b95 : Prop := ((b92) ∨ (b94))
  let b96 : Prop := ((¬p12) ∨ (¬p13))
  let b97 : Prop := ((p10) ∧ (¬p11) ∨ ¬(p10) ∧ (b96))
  let b98 : Prop := ((p1) ∧ (b95) ∨ ¬(p1) ∧ (b97))
  let b99 : Prop := ((p15) ∧ (¬p7))
  let b100 : Prop := ((p6) ∧ (b99))
  let b101 : Prop := ((p14) ∧ (b100))
  let b102 : Prop := ((¬p18) ∧ (¬p19))
  let b103 : Prop := ((p17) ∧ (b102))
  let b104 : Prop := ((p6) ∧ (b103))
  let b105 : Prop := ((p16) ∧ (b104))
  let b106 : Prop := ((¬p23) ∨ (¬p24))
  let b107 : Prop := ((¬p22) ∨ (b106))
  let b108 : Prop := ((p20) ∧ (p21) ∨ ¬(p20) ∧ (b107))
  let b109 : Prop := ((p4) ∧ (b108))
  let b110 : Prop := ((p26) ∧ (¬p23) ∨ ¬(p26) ∧ (¬p27))
  let b111 : Prop := ((¬p25) ∧ (b110))
  let b112 : Prop := ((p3) ∧ (b109) ∨ ¬(p3) ∧ (b111))
  let b113 : Prop := ((p2) ∧ (b112))
  let b114 : Prop := ((p14) ∧ (b113))
  let b115 : Prop := ((¬p31) ∧ (¬p32))
  let b116 : Prop := ((p23) ∧ (b115))
  let b117 : Prop := ((p33) ∧ (¬p34))
  let b118 : Prop := ((p30) ∧ (b116) ∨ ¬(p30) ∧ (b117))
  let b119 : Prop := ((p37) ∧ (¬p38))
  let b120 : Prop := ((p36) ∧ (b119))
  let b121 : Prop := ((p35) ∧ (b120))
  let b122 : Prop := ((p29) ∧ (b118) ∨ ¬(p29) ∧ (b121))
  let b123 : Prop := ((¬p39) ∧ (¬p40))
  let b124 : Prop := ((p28) ∧ (b122) ∨ ¬(p28) ∧ (b123))
  let b125 : Prop := ((p2) ∧ (b124))
  let b126 : Prop := ((p16) ∧ (b125))
  let b127 : Prop := ((b114) ∨ (b126))
  let b128 : Prop := ((b105) ∨ (b127))
  let b129 : Prop := ((b101) ∨ (b128))
  let b130 : Prop := ((p1) ∧ (b129))
  let b131 : Prop := ((¬p22) ∧ (¬p42))
  let b132 : Prop := ((p23) ∧ (b131))
  let b133 : Prop := ((p43) ∧ (¬p44))
  let b134 : Prop := ((p41) ∧ (b132) ∨ ¬(p41) ∧ (b133))
  let b135 : Prop := ((p26) ∧ (¬p46))
  let b136 : Prop := ((p45) ∧ (b135))
  let b137 : Prop := ((p35) ∧ (b136))
  let b138 : Prop := ((p29) ∧ (b134) ∨ ¬(p29) ∧ (b137))
  let b139 : Prop := ((¬p47) ∧ (¬p25))
  let b140 : Prop := ((p3) ∧ (b138) ∨ ¬(p3) ∧ (b139))
  let b141 : Prop := ((p2) ∧ (b140))
  let b142 : Prop := ((¬p7) ∧ (¬p48))
  let b143 : Prop := ((p15) ∧ (b142))
  let b144 : Prop := ((p6) ∧ (b143))
  let b145 : Prop := ((b141) ∨ (b144))
  let b146 : Prop := ((p1) ∧ (b145))
  let b147 : Prop := ((p23) ∧ (¬p51))
  let b148 : Prop := ((p50) ∧ (b147))
  let b149 : Prop := ((p53) ∧ (¬p54))
  let b150 : Prop := ((p23) ∧ (b149))
  let b151 : Prop := ((p55) ∧ (¬p56) ∨ ¬(p55) ∧ (¬p57))
  let b152 : Prop := ((¬p54) ∧ (b151))
  let b153 : Prop := ((p52) ∧ (b150) ∨ ¬(p52) ∧ (b152))
  let b154 : Prop := ((p49) ∧ (b148) ∨ ¬(p49) ∧ (b153))
  let b155 : Prop := ((p2) ∧ (b154))
  let b156 : Prop := ((p58) ∧ (¬p59))
  let b157 : Prop := ((p6) ∧ (b156))
  let b158 : Prop := ((b155) ∨ (b157))
  let b159 : Prop := ((¬p62) ∨ (¬p63))
  let b160 : Prop := ((p12) ∧ (¬p61) ∨ ¬(p12) ∧ (b159))
  let b161 : Prop := ((¬p66) ∨ (¬p67))
  let b162 : Prop := ((p64) ∧ (¬p65) ∨ ¬(p64) ∧ (b161))
  let b163 : Prop := ((p60) ∧ (b160) ∨ ¬(p60) ∧ (b162))
  let b164 : Prop := ((p14) ∧ (b163))
  let b165 : Prop := ((¬p69) ∧ (¬p70))
  let b166 : Prop := ((p16) ∧ (b165))
  let b167 : Prop := ((p68) ∧ (b166))
  let b168 : Prop := ((b164) ∨ (b167))
  let b169 : Prop := ((p19) ∧ (b158) ∨ ¬(p19) ∧ (b168))
  let b170 : Prop := ((p72) ∧ (¬p48))
  let b171 : Prop := ((¬p50) ∧ (¬p54))
  let b172 : Prop := ((p49) ∧ (b170) ∨ ¬(p49) ∧ (b171))
  let b173 : Prop := ((p2) ∧ (b172))
  let b174 : Prop := ((p73) ∧ (¬p5))
  let b175 : Prop := ((¬p74) ∧ (¬p1))
  let b176 : Prop := ((p59) ∧ (b174) ∨ ¬(p59) ∧ (b175))
  let b177 : Prop := ((p6) ∧ (b176))
  let b178 : Prop := ((b173) ∨ (b177))
  let b179 : Prop := ((p19) ∧ (b178))
  let b180 : Prop := ((p14) ∧ (p75))
  let b181 : Prop := ((p77) ∧ (b147))
  let b182 : Prop := ((p79) ∧ (¬p54))
  let b183 : Prop := ((p23) ∧ (b182))
  let b184 : Prop := ((p80) ∧ (¬p56) ∨ ¬(p80) ∧ (¬p81))
  let b185 : Prop := ((¬p54) ∧ (b184))
  let b186 : Prop := ((p78) ∧ (b183) ∨ ¬(p78) ∧ (b185))
  let b187 : Prop := ((p76) ∧ (b181) ∨ ¬(p76) ∧ (b186))
  let b188 : Prop := ((p2) ∧ (b187))
  let b189 : Prop := ((p82) ∧ (¬p83))
  let b190 : Prop := ((p6) ∧ (b189))
  let b191 : Prop := ((b188) ∨ (b190))
  let b192 : Prop := ((¬p84) ∧ (¬p85))
  let b193 : Prop := ((p63) ∧ (b192))
  let b194 : Prop := ((p48) ∧ (b191) ∨ ¬(p48) ∧ (b193))
  let b195 : Prop := ((p86) ∧ (¬p19))
  let b196 : Prop := ((¬p77) ∧ (¬p54))
  let b197 : Prop := ((p76) ∧ (b195) ∨ ¬(p76) ∧ (b196))
  let b198 : Prop := ((p2) ∧ (b197))
  let b199 : Prop := ((p87) ∧ (¬p88))
  let b200 : Prop := ((¬p89) ∧ (¬p1))
  let b201 : Prop := ((p83) ∧ (b199) ∨ ¬(p83) ∧ (b200))
  let b202 : Prop := ((p6) ∧ (b201))
  let b203 : Prop := ((b198) ∨ (b202))
  let b204 : Prop := ((p48) ∧ (b203))
  let b205 : Prop := ((b194) ∨ (b204))
  let b206 : Prop := ((b180) ∨ (b205))
  let b207 : Prop := ((b179) ∨ (b206))
  let b208 : Prop := ((¬p71) ∨ (b207))
  let b209 : Prop := ((b169) ∨ (b208))
  let b210 : Prop := ((b146) ∨ (b209))
  let b211 : Prop := ((b130) ∨ (b210))
  let b212 : Prop := ((b98) ∨ (b211))
  simp only [ite_prop_iff_or]
  change b212
  apply Classical.byContradiction
  intro bad
  have c224 : ¬b159 → ¬p63 → False := gateRule16 p62 p63
  have c228 : ¬p12 → b159 → ¬b160 → False := gateRule10 p12 p61 b159
  have c231 : ¬b161 → ¬p67 → False := gateRule16 p66 p67
  have c235 : ¬p64 → b161 → ¬b162 → False := gateRule10 p64 p65 b161
  have c237 : p60 → b160 → ¬b163 → False := gateRule17 p60 b160 b162
  have c239 : ¬p60 → b162 → ¬b163 → False := gateRule15 p60 b160 b162
  have c243 : ¬b164 → p14 → b163 → False := gateRule14 p14 b163
  have c253 : ¬b168 → b164 → False := gateRule8 b164 b167
  have c258 : ¬p19 → b168 → ¬b169 → False := gateRule15 p19 b158 b168
  have c382 : ¬b208 → ¬p71 → False := gateRule11 p71 b207
  have c385 : ¬b209 → b169 → False := gateRule8 b169 b208
  have c386 : ¬b209 → b208 → False := gateRule18 b169 b208
  have c389 : ¬b210 → b209 → False := gateRule18 b146 b209
  have c392 : ¬b211 → b210 → False := gateRule18 b130 b210
  have c395 : ¬b212 → b211 → False := gateRule18 b98 b211
  have c397 : b212 → False := bad
  have c400 : p71 → ¬p14 → False := ar5_5_400 k r0 r1 r2 r3 dom
  have c401 : p71 → ¬p48 → False := ar5_5_401 k r0 r1 r2 r3 dom
  have c405 : p48 → p64 → False := ar5_5_405 k r0 r1 r2 r3 dom
  have c406 : p48 → ¬p60 → p67 → False := ar5_5_406 k r0 r1 r2 r3 dom
  have c409 : p48 → p63 → False := ar5_5_409 k r0 r1 r2 r3 dom
  have c411 : p71 → p19 → False := ar5_5_411 k r0 r1 r2 r3 dom
  have c413 : p71 → p12 → False := ar5_5_413 k r0 r1 r2 r3 dom
  have c415 : b211 → False := by
    intro h0
    have w0 : ¬b212 := fun hh => c397 hh
    exact c395 w0 h0
  have c417 : b210 → False := by
    intro h0
    have w0 : ¬b211 := fun hh => c415 hh
    exact c392 w0 h0
  have c419 : b209 → False := by
    intro h0
    have w0 : ¬b210 := fun hh => c417 hh
    exact c389 w0 h0
  have c420 : b169 → False := by
    intro h0
    have w0 : ¬b209 := fun hh => c419 hh
    exact c385 w0 h0
  have c421 : b208 → False := by
    intro h0
    have w0 : ¬b209 := fun hh => c419 hh
    exact c386 w0 h0
  have c422 : ¬p71 → False := by
    intro h0
    have w0 : ¬b208 := fun hh => c421 hh
    exact c382 w0 h0
  have c430 : ¬p14 → False := by
    intro h0
    have w0 : p71 := Classical.byContradiction (fun hh => c422 hh)
    exact c400 w0 h0
  have c432 : ¬p48 → False := by
    intro h0
    have w0 : p71 := Classical.byContradiction (fun hh => c422 hh)
    exact c401 w0 h0
  have c461 : p64 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c432 hh)
    exact c405 w0 h0
  have c462 : ¬p60 → p67 → False := by
    intro h0 h1
    have w0 : p48 := Classical.byContradiction (fun hh => c432 hh)
    exact c406 w0 h0 h1
  have c464 : p63 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c432 hh)
    exact c409 w0 h0
  have c465 : ¬b159 → False := by
    intro h0
    have w0 : ¬p63 := fun hh => c464 hh
    exact c224 h0 w0
  have c468 : p19 → False := by
    intro h0
    have w0 : p71 := Classical.byContradiction (fun hh => c422 hh)
    exact c411 w0 h0
  have c469 : b168 → False := by
    intro h0
    have w0 : ¬p19 := fun hh => c468 hh
    have w1 : ¬b169 := fun hh => c420 hh
    exact c258 w0 h0 w1
  have c470 : b164 → False := by
    intro h0
    have w0 : ¬b168 := fun hh => c469 hh
    exact c253 w0 h0
  have c472 : b163 → False := by
    intro h0
    have w0 : ¬b164 := fun hh => c470 hh
    have w1 : p14 := Classical.byContradiction (fun hh => c430 hh)
    exact c243 w0 w1 h0
  have c474 : p12 → False := by
    intro h0
    have w0 : p71 := Classical.byContradiction (fun hh => c422 hh)
    exact c413 w0 h0
  have c476 : ¬b160 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c474 hh
    have w1 : b159 := Classical.byContradiction (fun hh => c465 hh)
    exact c228 w0 w1 h0
  have c477 : p60 → False := by
    intro h0
    have w0 : b160 := Classical.byContradiction (fun hh => c476 hh)
    have w1 : ¬b163 := fun hh => c472 hh
    exact c237 h0 w0 w1
  have c478 : b162 → False := by
    intro h0
    have w0 : ¬p60 := fun hh => c477 hh
    have w1 : ¬b163 := fun hh => c472 hh
    exact c239 w0 h0 w1
  have c479 : p67 → False := by
    intro h0
    have w0 : ¬p60 := fun hh => c477 hh
    exact c462 w0 h0
  have c480 : b161 → False := by
    intro h0
    have w0 : ¬b162 := fun hh => c478 hh
    have w1 : ¬p64 := fun hh => c461 hh
    exact c235 w1 h0 w0
  have c481 : False := by
    have w0 : ¬b161 := fun hh => c480 hh
    have w1 : ¬p67 := fun hh => c479 hh
    exact c231 w0 w1
  exact c481

private theorem ar5_6_1166 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar5_6_1167 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1174 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar5_6_1175 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1177 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r3)) ≤ 3) → ¬(r1 ≤ 0) → False := by omega
private theorem ar5_6_1179 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → (r0 ≤ 0) → ((r1 + (-1 * r0)) ≤ 0) → False := by omega
private theorem ar5_6_1181 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ 1) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1182 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r2 + k + r3) % 2) = 0) → False := by omega
private theorem ar5_6_1183 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3) → False := by omega
private theorem ar5_6_1185 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar5_6_1186 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1188 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r2)) ≤ 0) → ((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1189 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → (r0 ≤ 0) → False := by omega
private theorem ar5_6_1191 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → False := by omega
private theorem ar5_6_1192 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1193 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → (((r1 + k + r2 + r3) % 2) = 0) → False := by omega
private theorem ar5_6_1194 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar5_6_1195 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + k + r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1196 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ 0) → ¬((k + (2 * r1) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar5_6_1198 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r2 ≤ 1) → False := by omega
private theorem ar5_6_1199 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar5_6_1200 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar5_6_1201 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1203 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4) → False := by omega
private theorem ar5_6_1204 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ¬(((r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 1) → False := by omega
private theorem ar5_6_1205 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar5_6_1207 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → ((k + r0 + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar5_6_1208 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar5_6_1209 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar5_6_1210 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar5_6_1211 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r0 ≤ 1) → ¬(((r1 + r2 + k + r3) % 2) = 0) → False := by omega
private theorem ar5_6_1212 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar5_6_1213 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → ((r2 + (-1 * r3)) ≤ -1) → ((k + r0 + r1 + (-1 * r2)) ≤ 2) → False := by omega
private theorem ar5_6_1214 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2)) ≤ 1) → ((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1215 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar5_6_1217 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(((1 + r0 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar5_6_1218 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar5_6_1219 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar5_6_1221 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r2 + r1 + k + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar5_6_1222 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar5_6_1223 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2)) ≤ 0) → (r2 ≤ 1) → False := by omega
private theorem ar5_6_1225 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
private theorem ar5_6_1226 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar5_6_1227 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (2 * r0) + (-1 * r3)) ≤ 0) → (r0 ≤ 0) → False := by omega
private theorem ar5_6_1228 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar5_6_1229 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → (r1 ≤ 0) → ¬(r2 ≤ 1) → ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar5_6_1231 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + r1 + (-1 * r2)) ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1232 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 2) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1233 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r2 ≤ 1) → ((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar5_6_1234 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * k)) ≤ -1) → ((r3 + (-1 * r2)) ≤ 0) → ((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar5_6_1235 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((r1 + k + r2 + r3) % 2) = 0) → (((r1 + r2 + r3 + k) % 2) = 0) → False := by omega
theorem u5_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((¬(((r1 + r2 + r3 + k) % 2) = 0)) ∨ (r2 ≤ 1) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 1)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (if (((2 * r2) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 1)) ∧ (¬((r1 + k + (-1 * r2)) ≤ -2))) else (((k + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + k + r2 + (-1 * r3)) ≤ 0) ∧ (¬(((2 * r1) + k + (-1 * r2)) ≤ -1)) ∧ (¬((r1 + k + r2 + (-1 * r3)) ≤ -2))))) else ((¬((r1 + k + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))))) else (((k + r0 + r1 + (-1 * r2)) ≤ 2) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 3))))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))))) ∧ (((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) ∨ (if ((k + (2 * r1) + (-1 * r3)) ≤ -1) then (¬(((2 * r1) + r2) ≤ 2)) else (((k + r1 + (-1 * r2)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0)))) ∨ (if (r0 ≤ 0) then ((((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2) ≥ 2)) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)))))) else ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 8))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r0 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r0 + r2) ≥ -2) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r0 ≤ 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r0 + r2) ≥ 2)) ∧ (¬((r0 + r2 + (-1 * k)) ≤ -1))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ -1) ∨ ((((2 * k) + (-1 * r3)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + k + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r0) + r2 + (-1 * k)) ≤ 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -1))))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r2 ≤ 2) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 0)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 8))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)))))) ∧ ((if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r0) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r0 ≤ 0) ∨ ((r0 + (-1 * r3)) ≥ -1) ∨ (¬(((1 + r0 + r3 + k + r2) % 2) = 0)) ∨ (¬((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)))))) ∧ (if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ 0) else ((¬((r1 + r2 + (-1 * k)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * k) + r2) ≤ 0) else ((¬((r1 + k + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 2)))))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))))) ∧ (if (r1 ≤ 0) then (¬((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((k + (2 * r2) + (-1 * r3)) ≤ 3)) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r1 + (3 * r2)) ≤ 5))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 0) then (((r0 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)))))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)) ∧ ((r1 + (-1 * r0)) ≤ 0))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * k) + r2) ≤ 2) else ((¬((r1 + k + (-1 * r2)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 1)))))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 3) then (((2 * r1) + (-1 * r2) + k) ≤ 2) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 2)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4))))) ∧ ((if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ -1) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -1))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r2) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∧ (¬((r2 + r1) ≥ 0))) else ((((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r2 + r1) ≥ -2) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ -1)) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ ((r1 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0)))))))))) ∨ ((k + r0 + r1 + (-1 * r2)) ≤ 0)) := by
  classical
  let p1 : Prop := (r0 ≤ 0)
  let p2 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p3 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p4 : Prop := (r2 ≤ 1)
  let p5 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ 0)
  let p6 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p7 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p8 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p9 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p10 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p11 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ -1)
  let p12 : Prop := ((r1 + r2) ≥ 1)
  let p13 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p14 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p15 : Prop := (((2 * k) + (-1 * r3)) ≤ 1)
  let p16 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p18 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p19 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p20 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p21 : Prop := (((2 * r2) + (-1 * r3)) ≤ -1)
  let p22 : Prop := (((2 * r1) + k + (-1 * r2)) ≤ -1)
  let p23 : Prop := ((r1 + k + (-1 * r2)) ≤ -2)
  let p24 : Prop := ((k + (-1 * r1)) ≤ 0)
  let p25 : Prop := (((2 * r2) + (-1 * r3)) ≤ 1)
  let p26 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ 0)
  let p27 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p28 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 2)
  let p29 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p30 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -1)
  let p31 : Prop := (((2 * r1) + r2) ≤ 1)
  let p32 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p33 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 3)
  let p34 : Prop := (r0 ≤ 1)
  let p35 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p36 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p37 : Prop := (r2 ≤ 2)
  let p38 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p39 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p40 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p41 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p42 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p43 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((r1 + r2) ≥ 0)
  let p45 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p46 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p47 : Prop := ((r1 + r2) ≥ -2)
  let p48 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p49 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p50 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p51 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p52 : Prop := (r1 ≤ 0)
  let p53 : Prop := (((2 * r1) + r2) ≤ 2)
  let p54 : Prop := ((k + r1 + (-1 * r2)) ≤ 0)
  let p55 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p56 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 0)
  let p57 : Prop := ((r1 + r2) ≥ 2)
  let p58 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p59 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p60 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p61 : Prop := ((r0 + (3 * r2)) ≤ 8)
  let p62 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p63 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p64 : Prop := ((r0 + r2 + (-1 * k)) ≤ -1)
  let p65 : Prop := ((r0 + r2) ≥ 0)
  let p66 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 1)
  let p67 : Prop := ((r0 + r2) ≥ -2)
  let p68 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 0)
  let p69 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 1)
  let p70 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p71 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p72 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p73 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p74 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p75 : Prop := (((2 * r0) + r2 + (-1 * k)) ≤ 0)
  let p76 : Prop := ((r0 + r2) ≥ 2)
  let p77 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ -1)
  let p78 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p79 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p80 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 0)
  let p81 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p82 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p83 : Prop := ((r1 + (3 * r2)) ≤ 8)
  let p84 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p85 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p86 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p87 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p88 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p89 : Prop := (r1 ≤ 2)
  let p90 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p91 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p92 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p93 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p94 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p95 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p96 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p97 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p98 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p99 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p100 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p101 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p102 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p103 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p104 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p105 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p106 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p107 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p108 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p109 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p110 : Prop := ((r0 + (-1 * r3)) ≥ -1)
  let p111 : Prop := (((1 + r0 + r3 + k + r2) % 2) = 0)
  let p112 : Prop := ((r0 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p113 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p114 : Prop := ((r1 + (3 * r2)) ≤ 5)
  let p115 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p116 : Prop := (((2 * k) + r0 + r3 + (-2 * r2)) ≤ 4)
  let p117 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p118 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p119 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p120 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p121 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p122 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p123 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p124 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p125 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p126 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p127 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p128 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 0)
  let p129 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p130 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p131 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 0)
  let p132 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p133 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p134 : Prop := ((k + (-1 * r1)) ≤ 2)
  let p135 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p136 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p137 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p138 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p139 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p140 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p141 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p142 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p143 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p144 : Prop := (r1 ≤ 1)
  let p145 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p146 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p147 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p148 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p149 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p150 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p151 : Prop := (((1 + r1 + k + r2 + r3) % 2) = 0)
  let p152 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p153 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 2)
  let p154 : Prop := ((r1 + k + (-1 * r2)) ≤ -1)
  let p155 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 2)
  let p156 : Prop := ((k + (-1 * r1)) ≤ 1)
  let p157 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 2)
  let p158 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p159 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p160 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p161 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ -1)
  let p162 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p163 : Prop := ((k + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p164 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p165 : Prop := ((r2 + r1) ≥ 0)
  let p166 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p167 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 2)
  let p168 : Prop := ((r2 + r1) ≥ -2)
  let p169 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p170 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p171 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p172 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p173 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p174 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p175 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ -1)
  let p176 : Prop := ((r0 + r2 + (-1 * k)) ≤ 0)
  let p177 : Prop := (r2 ≤ 3)
  let p178 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p179 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p180 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p181 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let b182 : Prop := ((p4) ∨ (¬p5))
  let b183 : Prop := ((¬p3) ∨ (b182))
  let b184 : Prop := ((p2) ∧ (b183))
  let b185 : Prop := ((¬p12) ∧ (¬p13))
  let b186 : Prop := ((¬p11) ∧ (b185))
  let b187 : Prop := ((p10) ∧ (b186))
  let b188 : Prop := ((¬p11) ∧ (¬p17))
  let b189 : Prop := ((p16) ∧ (b188))
  let b190 : Prop := ((p10) ∧ (b189))
  let b191 : Prop := ((p15) ∧ (b190))
  let b192 : Prop := ((p14) ∨ (b191))
  let b193 : Prop := ((p9) ∧ (b187) ∨ ¬(p9) ∧ (b192))
  let b194 : Prop := ((¬p16) ∧ (¬p18))
  let b195 : Prop := ((p8) ∧ (b193) ∨ ¬(p8) ∧ (b194))
  let b196 : Prop := ((p7) ∧ (b195))
  let b197 : Prop := ((p6) ∧ (b196))
  let b198 : Prop := ((¬p12) ∧ (¬p23))
  let b199 : Prop := ((¬p22) ∧ (b198))
  let b200 : Prop := ((p10) ∧ (b199))
  let b201 : Prop := ((¬p22) ∧ (¬p27))
  let b202 : Prop := ((p26) ∧ (b201))
  let b203 : Prop := ((p10) ∧ (b202))
  let b204 : Prop := ((p25) ∧ (b203))
  let b205 : Prop := ((p24) ∨ (b204))
  let b206 : Prop := ((p21) ∧ (b200) ∨ ¬(p21) ∧ (b205))
  let b207 : Prop := ((¬p26) ∧ (¬p18))
  let b208 : Prop := ((p20) ∧ (b206) ∨ ¬(p20) ∧ (b207))
  let b209 : Prop := ((p19) ∧ (b208))
  let b210 : Prop := ((b197) ∨ (b209))
  let b211 : Prop := ((b184) ∨ (b210))
  let b212 : Prop := ((p32) ∧ (¬p33))
  let b213 : Prop := ((p30) ∧ (¬p31) ∨ ¬(p30) ∧ (b212))
  let b214 : Prop := ((p29) ∧ (b213))
  let b215 : Prop := ((p10) ∧ (¬p35))
  let b216 : Prop := ((p17) ∧ (b215))
  let b217 : Prop := ((p36) ∧ (¬p18))
  let b218 : Prop := ((p10) ∧ (b217))
  let b219 : Prop := ((p37) ∧ (¬p38) ∨ ¬(p37) ∧ (¬p39))
  let b220 : Prop := ((¬p18) ∧ (b219))
  let b221 : Prop := ((p16) ∧ (b218) ∨ ¬(p16) ∧ (b220))
  let b222 : Prop := ((p8) ∧ (b216) ∨ ¬(p8) ∧ (b221))
  let b223 : Prop := ((p7) ∧ (b222))
  let b224 : Prop := ((p40) ∧ (¬p3))
  let b225 : Prop := ((p2) ∧ (b224))
  let b226 : Prop := ((b223) ∨ (b225))
  let b227 : Prop := ((p34) ∧ (b226))
  let b228 : Prop := ((b214) ∨ (b227))
  let b229 : Prop := ((p28) ∨ (b228))
  let b230 : Prop := ((p1) ∧ (¬b211) ∨ ¬(p1) ∧ (b229))
  let b231 : Prop := ((¬p36) ∧ (¬p44))
  let b232 : Prop := ((p10) ∧ (b231))
  let b233 : Prop := ((p45) ∧ (¬p46))
  let b234 : Prop := ((p43) ∧ (b232) ∨ ¬(p43) ∧ (b233))
  let b235 : Prop := ((p16) ∧ (¬p48))
  let b236 : Prop := ((p47) ∧ (b235))
  let b237 : Prop := ((p9) ∧ (b236))
  let b238 : Prop := ((p42) ∧ (b234) ∨ ¬(p42) ∧ (b237))
  let b239 : Prop := ((¬p49) ∧ (¬p18))
  let b240 : Prop := ((p41) ∧ (b238) ∨ ¬(p41) ∧ (b239))
  let b241 : Prop := ((p7) ∧ (b240))
  let b242 : Prop := ((¬p51) ∧ (¬p52))
  let b243 : Prop := ((p50) ∧ (b242))
  let b244 : Prop := ((p2) ∧ (b243))
  let b245 : Prop := ((b241) ∨ (b244))
  let b246 : Prop := ((p1) ∧ (b245))
  let b247 : Prop := ((p54) ∧ (¬p55))
  let b248 : Prop := ((p30) ∧ (¬p53) ∨ ¬(p30) ∧ (b247))
  let b249 : Prop := ((¬p51) ∨ (¬p40))
  let b250 : Prop := ((p37) ∨ (b249))
  let b251 : Prop := ((p2) ∧ (b250))
  let b252 : Prop := ((¬p57) ∧ (¬p36))
  let b253 : Prop := ((¬p56) ∧ (b252))
  let b254 : Prop := ((p10) ∧ (b253))
  let b255 : Prop := ((¬p56) ∧ (¬p59))
  let b256 : Prop := ((p49) ∧ (b255))
  let b257 : Prop := ((p10) ∧ (b256))
  let b258 : Prop := ((p15) ∧ (b257))
  let b259 : Prop := ((p58) ∨ (b258))
  let b260 : Prop := ((p9) ∧ (b254) ∨ ¬(p9) ∧ (b259))
  let b261 : Prop := ((p41) ∧ (b260) ∨ ¬(p41) ∧ (b239))
  let b262 : Prop := ((p7) ∧ (b261))
  let b263 : Prop := ((b251) ∨ (b262))
  let b264 : Prop := ((¬p60) ∨ (p61))
  let b265 : Prop := ((p1) ∧ (b263) ∨ ¬(p1) ∧ (b264))
  let b266 : Prop := ((¬p64) ∧ (¬p65))
  let b267 : Prop := ((p10) ∧ (b266))
  let b268 : Prop := ((p45) ∧ (¬p66))
  let b269 : Prop := ((p63) ∧ (b267) ∨ ¬(p63) ∧ (b268))
  let b270 : Prop := ((p68) ∧ (¬p48))
  let b271 : Prop := ((p67) ∧ (b270))
  let b272 : Prop := ((p9) ∧ (b271))
  let b273 : Prop := ((p42) ∧ (b269) ∨ ¬(p42) ∧ (b272))
  let b274 : Prop := ((¬p69) ∧ (¬p70))
  let b275 : Prop := ((p62) ∧ (b273) ∨ ¬(p62) ∧ (b274))
  let b276 : Prop := ((p7) ∧ (b275))
  let b277 : Prop := ((¬p72) ∧ (¬p1))
  let b278 : Prop := ((p71) ∧ (b277))
  let b279 : Prop := ((p2) ∧ (b278))
  let b280 : Prop := ((b276) ∨ (b279))
  let b281 : Prop := ((p73) ∧ (p74))
  let b282 : Prop := ((p52) ∧ (b280) ∨ ¬(p52) ∧ (b281))
  let b283 : Prop := ((¬p76) ∧ (¬p64))
  let b284 : Prop := ((¬p75) ∧ (b283))
  let b285 : Prop := ((p10) ∧ (b284))
  let b286 : Prop := ((¬p75) ∧ (¬p78))
  let b287 : Prop := ((p69) ∧ (b286))
  let b288 : Prop := ((p10) ∧ (b287))
  let b289 : Prop := ((p15) ∧ (b288))
  let b290 : Prop := ((p77) ∨ (b289))
  let b291 : Prop := ((p9) ∧ (b285) ∨ ¬(p9) ∧ (b290))
  let b292 : Prop := ((p62) ∧ (b291) ∨ ¬(p62) ∧ (b274))
  let b293 : Prop := ((p7) ∧ (b292))
  let b294 : Prop := ((¬p72) ∨ (¬p79))
  let b295 : Prop := ((p37) ∨ (b294))
  let b296 : Prop := ((p2) ∧ (b295))
  let b297 : Prop := ((b293) ∨ (b296))
  let b298 : Prop := ((p73) ∧ (p80))
  let b299 : Prop := ((¬p82) ∨ (p83))
  let b300 : Prop := ((p81) ∧ (b299))
  let b301 : Prop := ((b298) ∨ (b300))
  let b302 : Prop := ((p52) ∧ (b297) ∨ ¬(p52) ∧ (b301))
  let b303 : Prop := ((p10) ∧ (¬p86))
  let b304 : Prop := ((p85) ∧ (b303))
  let b305 : Prop := ((p88) ∧ (¬p70))
  let b306 : Prop := ((p10) ∧ (b305))
  let b307 : Prop := ((p89) ∧ (¬p90) ∨ ¬(p89) ∧ (¬p91))
  let b308 : Prop := ((¬p70) ∧ (b307))
  let b309 : Prop := ((p87) ∧ (b306) ∨ ¬(p87) ∧ (b308))
  let b310 : Prop := ((p84) ∧ (b304) ∨ ¬(p84) ∧ (b309))
  let b311 : Prop := ((p7) ∧ (b310))
  let b312 : Prop := ((p92) ∧ (¬p93))
  let b313 : Prop := ((p2) ∧ (b312))
  let b314 : Prop := ((b311) ∨ (b313))
  let b315 : Prop := ((¬p98) ∨ (¬p73))
  let b316 : Prop := ((p96) ∧ (¬p97) ∨ ¬(p96) ∧ (b315))
  let b317 : Prop := ((¬p100) ∨ (¬p101))
  let b318 : Prop := ((p63) ∧ (¬p99) ∨ ¬(p63) ∧ (b317))
  let b319 : Prop := ((p95) ∧ (b316) ∨ ¬(p95) ∧ (b318))
  let b320 : Prop := ((p94) ∧ (b319))
  let b321 : Prop := ((¬p104) ∧ (¬p105))
  let b322 : Prop := ((p103) ∧ (b321))
  let b323 : Prop := ((p102) ∧ (b322))
  let b324 : Prop := ((b320) ∨ (b323))
  let b325 : Prop := ((p4) ∧ (b314) ∨ ¬(p4) ∧ (b324))
  let b326 : Prop := ((b302) ∨ (b325))
  let b327 : Prop := ((b282) ∨ (b326))
  let b328 : Prop := ((b265) ∨ (b327))
  let b329 : Prop := ((b248) ∨ (b328))
  let b330 : Prop := ((b246) ∨ (b329))
  let b331 : Prop := ((p4) ∨ (b294))
  let b332 : Prop := ((p29) ∧ (b331))
  let b333 : Prop := ((¬p108) ∨ (¬p109))
  let b334 : Prop := ((p107) ∨ (b333))
  let b335 : Prop := ((p55) ∨ (b334))
  let b336 : Prop := ((p6) ∧ (b335))
  let b337 : Prop := ((p106) ∧ (b336))
  let b338 : Prop := ((¬p111) ∨ (¬p112))
  let b339 : Prop := ((p110) ∨ (b338))
  let b340 : Prop := ((p1) ∨ (b339))
  let b341 : Prop := ((p19) ∧ (b340))
  let b342 : Prop := ((b337) ∨ (b341))
  let b343 : Prop := ((b332) ∨ (b342))
  let b344 : Prop := ((p29) ∧ (p113))
  let b345 : Prop := ((p73) ∧ (b344))
  let b346 : Prop := ((¬p82) ∨ (p114))
  let b347 : Prop := ((p29) ∧ (b346))
  let b348 : Prop := ((p81) ∧ (b347))
  let b349 : Prop := ((¬p115) ∨ (p116))
  let b350 : Prop := ((p106) ∧ (b349))
  let b351 : Prop := ((p81) ∧ (b350))
  let b352 : Prop := ((b348) ∨ (b351))
  let b353 : Prop := ((b345) ∨ (b352))
  let b354 : Prop := ((p52) ∧ (b343) ∨ ¬(p52) ∧ (b353))
  let b355 : Prop := ((p4) ∨ (b249))
  let b356 : Prop := ((p29) ∧ (b355))
  let b357 : Prop := ((¬p118) ∨ (p119))
  let b358 : Prop := ((¬p117) ∨ (b357))
  let b359 : Prop := ((p52) ∨ (b358))
  let b360 : Prop := ((p19) ∧ (b359))
  let b361 : Prop := ((¬p122) ∨ (¬p123))
  let b362 : Prop := ((p121) ∨ (b361))
  let b363 : Prop := ((p120) ∨ (b362))
  let b364 : Prop := ((p6) ∧ (b363))
  let b365 : Prop := ((p106) ∧ (b364))
  let b366 : Prop := ((b360) ∨ (b365))
  let b367 : Prop := ((b356) ∨ (b366))
  let b368 : Prop := ((¬p60) ∨ (p124))
  let b369 : Prop := ((p29) ∧ (b368))
  let b370 : Prop := ((¬p125) ∨ (p126))
  let b371 : Prop := ((p106) ∧ (b370))
  let b372 : Prop := ((b369) ∨ (b371))
  let b373 : Prop := ((p1) ∧ (b367) ∨ ¬(p1) ∧ (b372))
  let b374 : Prop := ((b354) ∨ (b373))
  let b375 : Prop := ((¬p10) ∨ (¬p129))
  let b376 : Prop := ((¬p13) ∨ (b375))
  let b377 : Prop := ((p127) ∧ (p128) ∨ ¬(p127) ∧ (b376))
  let b378 : Prop := ((p17) ∧ (b377))
  let b379 : Prop := ((p59) ∧ (¬p10) ∨ ¬(p59) ∧ (¬p130))
  let b380 : Prop := ((¬p18) ∧ (b379))
  let b381 : Prop := ((p8) ∧ (b378) ∨ ¬(p8) ∧ (b380))
  let b382 : Prop := ((p7) ∧ (b381))
  let b383 : Prop := ((p6) ∧ (b382))
  let b384 : Prop := ((¬p10) ∨ (¬p132))
  let b385 : Prop := ((¬p23) ∨ (b384))
  let b386 : Prop := ((p127) ∧ (p131) ∨ ¬(p127) ∧ (b385))
  let b387 : Prop := ((p27) ∧ (b386))
  let b388 : Prop := ((p133) ∧ (¬p10) ∨ ¬(p133) ∧ (¬p134))
  let b389 : Prop := ((¬p18) ∧ (b388))
  let b390 : Prop := ((p20) ∧ (b387) ∨ ¬(p20) ∧ (b389))
  let b391 : Prop := ((p19) ∧ (b390))
  let b392 : Prop := ((b383) ∨ (b391))
  let b393 : Prop := ((b225) ∨ (b392))
  let b394 : Prop := ((¬p18) ∧ (¬p37))
  let b395 : Prop := ((¬p17) ∧ (b394))
  let b396 : Prop := ((¬p8) ∧ (b395))
  let b397 : Prop := ((p7) ∧ (b396))
  let b398 : Prop := ((¬p52) ∧ (¬p136))
  let b399 : Prop := ((¬p135) ∧ (b398))
  let b400 : Prop := ((¬p3) ∧ (b399))
  let b401 : Prop := ((p2) ∧ (b400))
  let b402 : Prop := ((b397) ∨ (b401))
  let b403 : Prop := ((p34) ∧ (b402))
  let b404 : Prop := ((¬p96) ∨ (¬p139))
  let b405 : Prop := ((p137) ∧ (¬p138) ∨ ¬(p137) ∧ (b404))
  let b406 : Prop := ((¬p60) ∧ (¬p96))
  let b407 : Prop := ((b344) ∨ (b227))
  let b408 : Prop := ((b371) ∨ (b407))
  let b409 : Prop := ((b406) ∨ (b408))
  let b410 : Prop := ((b405) ∨ (b409))
  let b411 : Prop := ((b403) ∨ (b410))
  let b412 : Prop := ((b369) ∨ (b411))
  let b413 : Prop := ((p74) ∨ (b412))
  let b414 : Prop := ((p1) ∧ (¬b393) ∨ ¬(p1) ∧ (b413))
  let b415 : Prop := ((p141) ∧ (b303))
  let b416 : Prop := ((p64) ∧ (¬p70))
  let b417 : Prop := ((p10) ∧ (b416))
  let b418 : Prop := ((p37) ∧ (¬p90) ∨ ¬(p37) ∧ (¬p142))
  let b419 : Prop := ((¬p70) ∧ (b418))
  let b420 : Prop := ((p68) ∧ (b417) ∨ ¬(p68) ∧ (b419))
  let b421 : Prop := ((p140) ∧ (b415) ∨ ¬(p140) ∧ (b420))
  let b422 : Prop := ((p7) ∧ (b421))
  let b423 : Prop := ((p79) ∧ (¬p143))
  let b424 : Prop := ((p2) ∧ (b423))
  let b425 : Prop := ((b422) ∨ (b424))
  let b426 : Prop := ((p145) ∧ (¬p1))
  let b427 : Prop := ((p147) ∧ (¬p1))
  let b428 : Prop := ((p136) ∧ (¬p148) ∨ ¬(p136) ∧ (¬p142))
  let b429 : Prop := ((¬p1) ∧ (b428))
  let b430 : Prop := ((p146) ∧ (b427) ∨ ¬(p146) ∧ (b429))
  let b431 : Prop := ((p143) ∧ (b426) ∨ ¬(p143) ∧ (b430))
  let b432 : Prop := ((¬p150) ∧ (p81))
  let b433 : Prop := ((p149) ∧ (b432))
  let b434 : Prop := ((p144) ∧ (b431) ∨ ¬(p144) ∧ (b433))
  let b435 : Prop := ((¬p154) ∨ (b384))
  let b436 : Prop := ((p152) ∧ (p153) ∨ ¬(p152) ∧ (b435))
  let b437 : Prop := ((p133) ∧ (b436))
  let b438 : Prop := ((p26) ∧ (¬p10) ∨ ¬(p26) ∧ (¬p156))
  let b439 : Prop := ((¬p155) ∧ (b438))
  let b440 : Prop := ((p151) ∧ (b437) ∨ ¬(p151) ∧ (b439))
  let b441 : Prop := ((p19) ∧ (b440))
  let b442 : Prop := ((¬p36) ∨ (b375))
  let b443 : Prop := ((p152) ∧ (p157) ∨ ¬(p152) ∧ (b442))
  let b444 : Prop := ((p59) ∧ (b443))
  let b445 : Prop := ((p16) ∧ (¬p10) ∨ ¬(p16) ∧ (¬p39))
  let b446 : Prop := ((¬p155) ∧ (b445))
  let b447 : Prop := ((p41) ∧ (b444) ∨ ¬(p41) ∧ (b446))
  let b448 : Prop := ((p7) ∧ (b447))
  let b449 : Prop := ((p6) ∧ (b448))
  let b450 : Prop := ((p5) ∧ (¬p51))
  let b451 : Prop := ((p2) ∧ (b450))
  let b452 : Prop := ((b449) ∨ (b451))
  let b453 : Prop := ((b441) ∨ (b452))
  let b454 : Prop := ((p1) ∧ (b453))
  let b455 : Prop := ((b454) ∨ (b351))
  let b456 : Prop := ((b434) ∨ (b455))
  let b457 : Prop := ((b348) ∨ (b456))
  let b458 : Prop := ((b345) ∨ (b457))
  let b459 : Prop := ((b281) ∨ (b458))
  let b460 : Prop := ((p52) ∧ (¬b425) ∨ ¬(p52) ∧ (b459))
  let b461 : Prop := ((¬p59) ∧ (¬p35))
  let b462 : Prop := ((¬p41) ∧ (b461))
  let b463 : Prop := ((p7) ∧ (b462))
  let b464 : Prop := ((p51) ∧ (p158) ∨ ¬(p51) ∧ (¬p74))
  let b465 : Prop := ((p2) ∧ (b464))
  let b466 : Prop := ((b463) ∨ (b465))
  let b467 : Prop := ((p1) ∧ (b466) ∨ ¬(p1) ∧ (b405))
  let b468 : Prop := ((p50) ∧ (¬p51))
  let b469 : Prop := ((p2) ∧ (b468))
  let b470 : Prop := ((p94) ∧ (b469))
  let b471 : Prop := ((¬p160) ∧ (¬p4))
  let b472 : Prop := ((p159) ∧ (b471))
  let b473 : Prop := ((p2) ∧ (b472))
  let b474 : Prop := ((p103) ∧ (b473))
  let b475 : Prop := ((¬p10) ∨ (¬p29))
  let b476 : Prop := ((¬p36) ∨ (b475))
  let b477 : Prop := ((p127) ∧ (p161) ∨ ¬(p127) ∧ (b476))
  let b478 : Prop := ((p59) ∧ (b477))
  let b479 : Prop := ((¬p18) ∧ (b445))
  let b480 : Prop := ((p41) ∧ (b478) ∨ ¬(p41) ∧ (b479))
  let b481 : Prop := ((p7) ∧ (b480))
  let b482 : Prop := ((p94) ∧ (b481))
  let b483 : Prop := ((¬p164) ∧ (¬p165))
  let b484 : Prop := ((p10) ∧ (b483))
  let b485 : Prop := ((p166) ∧ (¬p167))
  let b486 : Prop := ((p163) ∧ (b484) ∨ ¬(p163) ∧ (b485))
  let b487 : Prop := ((p169) ∧ (¬p170))
  let b488 : Prop := ((p168) ∧ (b487))
  let b489 : Prop := ((p9) ∧ (b488))
  let b490 : Prop := ((p42) ∧ (b486) ∨ ¬(p42) ∧ (b489))
  let b491 : Prop := ((¬p171) ∧ (¬p172))
  let b492 : Prop := ((p162) ∧ (b490) ∨ ¬(p162) ∧ (b491))
  let b493 : Prop := ((p7) ∧ (b492))
  let b494 : Prop := ((p103) ∧ (b493))
  let b495 : Prop := ((b482) ∨ (b494))
  let b496 : Prop := ((b474) ∨ (b495))
  let b497 : Prop := ((b470) ∨ (b496))
  let b498 : Prop := ((p1) ∧ (b497))
  let b499 : Prop := ((p144) ∧ (¬p52))
  let b500 : Prop := ((¬p85) ∧ (¬p70))
  let b501 : Prop := ((p84) ∧ (b499) ∨ ¬(p84) ∧ (b500))
  let b502 : Prop := ((p7) ∧ (b501))
  let b503 : Prop := ((p173) ∧ (¬p35))
  let b504 : Prop := ((¬p174) ∧ (¬p1))
  let b505 : Prop := ((p93) ∧ (b503) ∨ ¬(p93) ∧ (b504))
  let b506 : Prop := ((p2) ∧ (b505))
  let b507 : Prop := ((b502) ∨ (b506))
  let b508 : Prop := ((p4) ∧ (b507))
  let b509 : Prop := ((p94) ∧ (p175))
  let b510 : Prop := ((p78) ∧ (b303))
  let b511 : Prop := ((p176) ∧ (¬p70))
  let b512 : Prop := ((p10) ∧ (b511))
  let b513 : Prop := ((p177) ∧ (¬p90) ∨ ¬(p177) ∧ (¬p178))
  let b514 : Prop := ((¬p70) ∧ (b513))
  let b515 : Prop := ((p69) ∧ (b512) ∨ ¬(p69) ∧ (b514))
  let b516 : Prop := ((p62) ∧ (b510) ∨ ¬(p62) ∧ (b515))
  let b517 : Prop := ((p7) ∧ (b516))
  let b518 : Prop := ((p71) ∧ (¬p72))
  let b519 : Prop := ((p2) ∧ (b518))
  let b520 : Prop := ((b517) ∨ (b519))
  let b521 : Prop := ((¬p60) ∧ (¬p179))
  let b522 : Prop := ((p73) ∧ (b521))
  let b523 : Prop := ((p52) ∧ (b520) ∨ ¬(p52) ∧ (b522))
  let b524 : Prop := ((p37) ∧ (¬p4))
  let b525 : Prop := ((¬p78) ∧ (¬p70))
  let b526 : Prop := ((p62) ∧ (b524) ∨ ¬(p62) ∧ (b525))
  let b527 : Prop := ((p7) ∧ (b526))
  let b528 : Prop := ((p136) ∧ (¬p180))
  let b529 : Prop := ((¬p181) ∧ (¬p1))
  let b530 : Prop := ((p72) ∧ (b528) ∨ ¬(p72) ∧ (b529))
  let b531 : Prop := ((p2) ∧ (b530))
  let b532 : Prop := ((b527) ∨ (b531))
  let b533 : Prop := ((p52) ∧ (b532))
  let b534 : Prop := ((b523) ∨ (b533))
  let b535 : Prop := ((b509) ∨ (b534))
  let b536 : Prop := ((b508) ∨ (b535))
  let b537 : Prop := ((b325) ∨ (b536))
  let b538 : Prop := ((b246) ∨ (b537))
  let b539 : Prop := ((b498) ∨ (b538))
  let b540 : Prop := ((b467) ∨ (b539))
  let b541 : Prop := ((b460) ∧ (b540))
  let b542 : Prop := ((b414) ∧ (b541))
  let b543 : Prop := ((b374) ∧ (b542))
  let b544 : Prop := ((b330) ∧ (b543))
  let b545 : Prop := ((b230) ∧ (b544))
  let b546 : Prop := ((¬b545) ∨ (p80))
  simp only [ite_prop_iff_or]
  change b546
  apply Classical.byContradiction
  intro bad
  have c4 : ¬b183 → ¬p3 → False := gateRule11 p3 b182
  have c9 : ¬b184 → p2 → b183 → False := gateRule14 p2 b183
  have c81 : ¬b207 → ¬p26 → ¬p18 → False := gateRule21 p26 p18
  have c84 : ¬p20 → b207 → ¬b208 → False := gateRule15 p20 b206 b207
  have c88 : ¬b209 → p19 → b208 → False := gateRule14 p19 b208
  have c90 : ¬b210 → b209 → False := gateRule18 b197 b209
  have c92 : ¬b211 → b184 → False := gateRule8 b184 b210
  have c93 : ¬b211 → b210 → False := gateRule18 b184 b210
  have c95 : b212 → ¬p32 → False := gateRule22 p32 p33
  have c101 : ¬p30 → ¬b212 → b213 → False := gateRule23 p30 p31 b212
  have c102 : b214 → ¬p29 → False := gateRule0 p29 b213
  have c103 : b214 → ¬b213 → False := gateRule3 p29 b213
  have c108 : b216 → ¬p17 → False := gateRule0 p17 b215
  have c129 : p8 → ¬b216 → b222 → False := gateRule5 p8 b216 b221
  have c132 : b223 → ¬p7 → False := gateRule0 p7 b222
  have c133 : b223 → ¬b222 → False := gateRule3 p7 b222
  have c136 : b224 → p3 → False := gateRule20 p40 p3
  have c138 : b225 → ¬p2 → False := gateRule0 p2 b224
  have c139 : b225 → ¬b224 → False := gateRule3 p2 b224
  have c143 : b226 → ¬b223 → ¬b225 → False := gateRule4 b223 b225
  have c144 : b227 → ¬p34 → False := gateRule0 p34 b226
  have c145 : b227 → ¬b226 → False := gateRule3 p34 b226
  have c149 : b228 → ¬b214 → ¬b227 → False := gateRule4 b214 b227
  have c152 : b229 → ¬p28 → ¬b228 → False := gateRule4 p28 b228
  have c154 : p1 → b211 → b230 → False := gateRule24 p1 b211 b229
  have c156 : ¬p1 → ¬b229 → b230 → False := gateRule23 p1 b211 b229
  have c176 : b237 → ¬p9 → False := gateRule0 p9 b236
  have c182 : ¬p42 → ¬b237 → b238 → False := gateRule6 p42 b234 b237
  have c187 : p41 → ¬b238 → b240 → False := gateRule5 p41 b238 b239
  have c191 : b241 → ¬b240 → False := gateRule3 p7 b240
  have c199 : b244 → ¬p2 → False := gateRule0 p2 b243
  have c204 : b245 → ¬b241 → ¬b244 → False := gateRule4 b241 b244
  have c206 : b246 → ¬b245 → False := gateRule3 p1 b245
  have c208 : b247 → ¬p54 → False := gateRule22 p54 p55
  have c214 : ¬p30 → ¬b247 → b248 → False := gateRule23 p30 p53 b247
  have c217 : b249 → p51 → p40 → False := gateRule25 p51 p40
  have c221 : b251 → ¬p2 → False := gateRule0 p2 b250
  have c242 : b258 → ¬p15 → False := gateRule0 p15 b257
  have c247 : b259 → ¬p58 → ¬b258 → False := gateRule4 p58 b258
  have c251 : ¬p9 → ¬b259 → b260 → False := gateRule6 p9 b254 b259
  have c253 : p41 → ¬b260 → b261 → False := gateRule5 p41 b260 b239
  have c257 : b262 → ¬b261 → False := gateRule3 p7 b261
  have c261 : b263 → ¬b251 → ¬b262 → False := gateRule4 b251 b262
  have c266 : p1 → ¬b263 → b265 → False := gateRule5 p1 b263 b264
  have c318 : b281 → ¬p74 → False := gateRule3 p73 p74
  have c323 : ¬p52 → ¬b281 → b282 → False := gateRule6 p52 b280 b281
  have c361 : b294 → p72 → p79 → False := gateRule25 p72 p79
  have c372 : b298 → ¬p80 → False := gateRule3 p73 p80
  have c377 : b300 → ¬p81 → False := gateRule0 p81 b299
  have c382 : b301 → ¬b298 → ¬b300 → False := gateRule4 b298 b300
  have c386 : ¬p52 → ¬b301 → b302 → False := gateRule6 p52 b297 b301
  have c390 : b304 → ¬p85 → False := gateRule0 p85 b303
  have c394 : b305 → p70 → False := gateRule20 p88 p70
  have c397 : b306 → ¬b305 → False := gateRule3 p10 b305
  have c403 : b308 → p70 → False := gateRule19 p70 b307
  have c407 : p87 → ¬b306 → b309 → False := gateRule5 p87 b306 b308
  have c409 : ¬p87 → ¬b308 → b309 → False := gateRule6 p87 b306 b308
  have c411 : p84 → ¬b304 → b310 → False := gateRule5 p84 b304 b309
  have c413 : ¬p84 → ¬b309 → b310 → False := gateRule6 p84 b304 b309
  have c415 : b311 → ¬b310 → False := gateRule3 p7 b310
  have c420 : b313 → ¬p2 → False := gateRule0 p2 b312
  have c425 : b314 → ¬b311 → ¬b313 → False := gateRule4 b311 b313
  have c428 : b315 → p98 → p73 → False := gateRule25 p98 p73
  have c430 : p96 → p97 → b316 → False := gateRule24 p96 p97 b315
  have c432 : ¬p96 → ¬b315 → b316 → False := gateRule23 p96 p97 b315
  have c435 : b317 → p100 → p101 → False := gateRule25 p100 p101
  have c439 : ¬p63 → ¬b317 → b318 → False := gateRule23 p63 p99 b317
  have c441 : p95 → ¬b316 → b319 → False := gateRule5 p95 b316 b318
  have c443 : ¬p95 → ¬b318 → b319 → False := gateRule6 p95 b316 b318
  have c445 : b320 → ¬b319 → False := gateRule3 p94 b319
  have c450 : b322 → ¬p103 → False := gateRule0 p103 b321
  have c454 : b323 → ¬b322 → False := gateRule3 p102 b322
  have c458 : b324 → ¬b320 → ¬b323 → False := gateRule4 b320 b323
  have c460 : p4 → ¬b314 → b325 → False := gateRule5 p4 b314 b324
  have c462 : ¬p4 → ¬b324 → b325 → False := gateRule6 p4 b314 b324
  have c465 : b326 → ¬b302 → ¬b325 → False := gateRule4 b302 b325
  have c468 : b327 → ¬b282 → ¬b326 → False := gateRule4 b282 b326
  have c471 : b328 → ¬b265 → ¬b327 → False := gateRule4 b265 b327
  have c474 : b329 → ¬b248 → ¬b328 → False := gateRule4 b248 b328
  have c477 : b330 → ¬b246 → ¬b329 → False := gateRule4 b246 b329
  have c480 : b331 → ¬p4 → ¬b294 → False := gateRule4 p4 b294
  have c482 : b332 → ¬b331 → False := gateRule3 p29 b331
  have c496 : b337 → ¬p106 → False := gateRule0 p106 b336
  have c508 : b341 → ¬p19 → False := gateRule0 p19 b340
  have c513 : b342 → ¬b337 → ¬b341 → False := gateRule4 b337 b341
  have c516 : b343 → ¬b332 → ¬b342 → False := gateRule4 b332 b342
  have c517 : b344 → ¬p29 → False := gateRule0 p29 p113
  have c518 : b344 → ¬p113 → False := gateRule3 p29 p113
  have c521 : b345 → ¬b344 → False := gateRule3 p73 b344
  have c529 : b348 → ¬p81 → False := gateRule0 p81 b347
  have c538 : b351 → ¬p81 → False := gateRule0 p81 b350
  have c548 : p52 → ¬b343 → b354 → False := gateRule5 p52 b343 b353
  have c553 : b355 → ¬p4 → ¬b249 → False := gateRule4 p4 b249
  have c555 : b356 → ¬b355 → False := gateRule3 p29 b355
  have c566 : b360 → ¬p19 → False := gateRule0 p19 b359
  have c581 : b365 → ¬p106 → False := gateRule0 p106 b364
  have c586 : b366 → ¬b360 → ¬b365 → False := gateRule4 b360 b365
  have c589 : b367 → ¬b356 → ¬b366 → False := gateRule4 b356 b366
  have c593 : b369 → ¬p29 → False := gateRule0 p29 b368
  have c598 : b370 → p125 → ¬p126 → False := gateRule26 p125 p126
  have c600 : b371 → ¬b370 → False := gateRule3 p106 b370
  have c602 : ¬b372 → b369 → False := gateRule8 b369 b371
  have c603 : ¬b372 → b371 → False := gateRule18 b369 b371
  have c604 : b372 → ¬b369 → ¬b371 → False := gateRule4 b369 b371
  have c606 : p1 → ¬b367 → b373 → False := gateRule5 p1 b367 b372
  have c611 : b374 → ¬b354 → ¬b373 → False := gateRule4 b354 b373
  have c681 : b396 → p8 → False := gateRule19 p8 b395
  have c684 : b397 → ¬p7 → False := gateRule0 p7 b396
  have c685 : b397 → ¬b396 → False := gateRule3 p7 b396
  have c693 : b400 → p3 → False := gateRule19 p3 b399
  have c696 : b401 → ¬p2 → False := gateRule0 p2 b400
  have c697 : b401 → ¬b400 → False := gateRule3 p2 b400
  have c701 : b402 → ¬b397 → ¬b401 → False := gateRule4 b397 b401
  have c702 : b403 → ¬p34 → False := gateRule0 p34 b402
  have c703 : b403 → ¬b402 → False := gateRule3 p34 b402
  have c709 : p137 → p138 → b405 → False := gateRule24 p137 p138 b404
  have c712 : b406 → p60 → False := gateRule1 p60 p96
  have c717 : b407 → ¬b344 → ¬b227 → False := gateRule4 b344 b227
  have c720 : b408 → ¬b371 → ¬b407 → False := gateRule4 b371 b407
  have c723 : b409 → ¬b406 → ¬b408 → False := gateRule4 b406 b408
  have c726 : b410 → ¬b405 → ¬b409 → False := gateRule4 b405 b409
  have c729 : b411 → ¬b403 → ¬b410 → False := gateRule4 b403 b410
  have c732 : b412 → ¬b369 → ¬b411 → False := gateRule4 b369 b411
  have c735 : b413 → ¬p74 → ¬b412 → False := gateRule4 p74 b412
  have c739 : ¬p1 → ¬b413 → b414 → False := gateRule23 p1 b393 b413
  have c777 : b426 → p1 → False := gateRule20 p145 p1
  have c780 : b427 → p1 → False := gateRule20 p147 p1
  have c786 : b429 → p1 → False := gateRule19 p1 b428
  have c790 : p146 → ¬b427 → b430 → False := gateRule5 p146 b427 b429
  have c792 : ¬p146 → ¬b429 → b430 → False := gateRule6 p146 b427 b429
  have c794 : p143 → ¬b426 → b431 → False := gateRule5 p143 b426 b430
  have c796 : ¬p143 → ¬b430 → b431 → False := gateRule6 p143 b426 b430
  have c798 : b432 → ¬p81 → False := gateRule2 p150 p81
  have c801 : b433 → ¬b432 → False := gateRule3 p149 b432
  have c804 : p144 → ¬b431 → b434 → False := gateRule5 p144 b431 b433
  have c806 : ¬p144 → ¬b433 → b434 → False := gateRule6 p144 b431 b433
  have c814 : b437 → ¬p133 → False := gateRule0 p133 b436
  have c821 : b439 → p155 → False := gateRule19 p155 b438
  have c825 : p151 → ¬b437 → b440 → False := gateRule5 p151 b437 b439
  have c827 : ¬p151 → ¬b439 → b440 → False := gateRule6 p151 b437 b439
  have c828 : b441 → ¬p19 → False := gateRule0 p19 b440
  have c829 : b441 → ¬b440 → False := gateRule3 p19 b440
  have c838 : b444 → ¬p59 → False := gateRule0 p59 b443
  have c849 : p41 → ¬b444 → b447 → False := gateRule5 p41 b444 b446
  have c853 : b448 → ¬b447 → False := gateRule3 p7 b447
  have c856 : b449 → ¬b448 → False := gateRule3 p6 b448
  have c861 : b451 → ¬p2 → False := gateRule0 p2 b450
  have c866 : b452 → ¬b449 → ¬b451 → False := gateRule4 b449 b451
  have c869 : b453 → ¬b441 → ¬b452 → False := gateRule4 b441 b452
  have c871 : b454 → ¬b453 → False := gateRule3 p1 b453
  have c875 : b455 → ¬b454 → ¬b351 → False := gateRule4 b454 b351
  have c878 : b456 → ¬b434 → ¬b455 → False := gateRule4 b434 b455
  have c881 : b457 → ¬b348 → ¬b456 → False := gateRule4 b348 b456
  have c884 : b458 → ¬b345 → ¬b457 → False := gateRule4 b345 b457
  have c887 : b459 → ¬b281 → ¬b458 → False := gateRule4 b281 b458
  have c891 : ¬p52 → ¬b459 → b460 → False := gateRule23 p52 b425 b459
  have c895 : b462 → p41 → False := gateRule19 p41 b461
  have c899 : b463 → ¬b462 → False := gateRule3 p7 b462
  have c905 : b465 → ¬p2 → False := gateRule0 p2 b464
  have c910 : b466 → ¬b463 → ¬b465 → False := gateRule4 b463 b465
  have c912 : p1 → ¬b466 → b467 → False := gateRule5 p1 b466 b405
  have c918 : b469 → ¬p2 → False := gateRule0 p2 b468
  have c922 : b470 → ¬b469 → False := gateRule3 p94 b469
  have c930 : b473 → ¬p2 → False := gateRule0 p2 b472
  have c934 : b474 → ¬b473 → False := gateRule3 p103 b473
  have c946 : b478 → ¬p59 → False := gateRule0 p59 b477
  have c953 : p41 → ¬b478 → b480 → False := gateRule5 p41 b478 b479
  have c957 : b481 → ¬b480 → False := gateRule3 p7 b480
  have c960 : b482 → ¬b481 → False := gateRule3 p94 b481
  have c981 : b489 → ¬p9 → False := gateRule0 p9 b488
  have c987 : ¬p42 → ¬b489 → b490 → False := gateRule6 p42 b486 b489
  have c992 : p162 → ¬b490 → b492 → False := gateRule5 p162 b490 b491
  have c996 : b493 → ¬b492 → False := gateRule3 p7 b492
  have c999 : b494 → ¬b493 → False := gateRule3 p103 b493
  have c1003 : b495 → ¬b482 → ¬b494 → False := gateRule4 b482 b494
  have c1006 : b496 → ¬b474 → ¬b495 → False := gateRule4 b474 b495
  have c1009 : b497 → ¬b470 → ¬b496 → False := gateRule4 b470 b496
  have c1011 : b498 → ¬b497 → False := gateRule3 p1 b497
  have c1014 : b499 → p52 → False := gateRule20 p144 p52
  have c1017 : b500 → p70 → False := gateRule7 p85 p70
  have c1020 : p84 → ¬b499 → b501 → False := gateRule5 p84 b499 b500
  have c1022 : ¬p84 → ¬b500 → b501 → False := gateRule6 p84 b499 b500
  have c1024 : b502 → ¬b501 → False := gateRule3 p7 b501
  have c1036 : b506 → ¬p2 → False := gateRule0 p2 b505
  have c1041 : b507 → ¬b502 → ¬b506 → False := gateRule4 b502 b506
  have c1042 : b508 → ¬p4 → False := gateRule0 p4 b507
  have c1043 : b508 → ¬b507 → False := gateRule3 p4 b507
  have c1046 : b509 → ¬p175 → False := gateRule3 p94 p175
  have c1048 : b510 → ¬p78 → False := gateRule0 p78 b303
  have c1052 : b511 → p70 → False := gateRule20 p176 p70
  have c1055 : b512 → ¬b511 → False := gateRule3 p10 b511
  have c1061 : b514 → p70 → False := gateRule19 p70 b513
  have c1065 : p69 → ¬b512 → b515 → False := gateRule5 p69 b512 b514
  have c1067 : ¬p69 → ¬b514 → b515 → False := gateRule6 p69 b512 b514
  have c1069 : p62 → ¬b510 → b516 → False := gateRule5 p62 b510 b515
  have c1071 : ¬p62 → ¬b515 → b516 → False := gateRule6 p62 b510 b515
  have c1073 : b517 → ¬b516 → False := gateRule3 p7 b516
  have c1078 : b519 → ¬p2 → False := gateRule0 p2 b518
  have c1083 : b520 → ¬b517 → ¬b519 → False := gateRule4 b517 b519
  have c1084 : b521 → p60 → False := gateRule1 p60 p179
  have c1088 : b522 → ¬b521 → False := gateRule3 p73 b521
  have c1091 : p52 → ¬b520 → b523 → False := gateRule5 p52 b520 b522
  have c1093 : ¬p52 → ¬b522 → b523 → False := gateRule6 p52 b520 b522
  have c1094 : b524 → ¬p37 → False := gateRule22 p37 p4
  have c1095 : b524 → p4 → False := gateRule20 p37 p4
  have c1098 : b525 → p70 → False := gateRule7 p78 p70
  have c1101 : p62 → ¬b524 → b526 → False := gateRule5 p62 b524 b525
  have c1103 : ¬p62 → ¬b525 → b526 → False := gateRule6 p62 b524 b525
  have c1105 : b527 → ¬b526 → False := gateRule3 p7 b526
  have c1117 : b531 → ¬p2 → False := gateRule0 p2 b530
  have c1122 : b532 → ¬b527 → ¬b531 → False := gateRule4 b527 b531
  have c1123 : b533 → ¬p52 → False := gateRule0 p52 b532
  have c1124 : b533 → ¬b532 → False := gateRule3 p52 b532
  have c1128 : b534 → ¬b523 → ¬b533 → False := gateRule4 b523 b533
  have c1131 : b535 → ¬b509 → ¬b534 → False := gateRule4 b509 b534
  have c1134 : b536 → ¬b508 → ¬b535 → False := gateRule4 b508 b535
  have c1137 : b537 → ¬b325 → ¬b536 → False := gateRule4 b325 b536
  have c1140 : b538 → ¬b246 → ¬b537 → False := gateRule4 b246 b537
  have c1143 : b539 → ¬b498 → ¬b538 → False := gateRule4 b498 b538
  have c1146 : b540 → ¬b467 → ¬b539 → False := gateRule4 b467 b539
  have c1147 : b541 → ¬b460 → False := gateRule0 b460 b540
  have c1148 : b541 → ¬b540 → False := gateRule3 b460 b540
  have c1150 : b542 → ¬b414 → False := gateRule0 b414 b541
  have c1151 : b542 → ¬b541 → False := gateRule3 b414 b541
  have c1153 : b543 → ¬b374 → False := gateRule0 b374 b542
  have c1154 : b543 → ¬b542 → False := gateRule3 b374 b542
  have c1156 : b544 → ¬b330 → False := gateRule0 b330 b543
  have c1157 : b544 → ¬b543 → False := gateRule3 b330 b543
  have c1159 : b545 → ¬b230 → False := gateRule0 b230 b544
  have c1160 : b545 → ¬b544 → False := gateRule3 b230 b544
  have c1162 : ¬b546 → ¬b545 → False := gateRule11 b545 p80
  have c1163 : ¬b546 → p80 → False := gateRule12 b545 p80
  have c1165 : b546 → False := bad
  have c1166 : p175 → False := ar5_6_1166 k r0 r1 r2 r3 dom
  have c1167 : p9 → False := ar5_6_1167 k r0 r1 r2 r3 dom
  have c1174 : p1 → ¬p51 → False := ar5_6_1174 k r0 r1 r2 r3 dom
  have c1175 : p7 → p2 → False := ar5_6_1175 k r0 r1 r2 r3 dom
  have c1177 : p74 → ¬p52 → False := ar5_6_1177 k r0 r1 r2 r3 dom
  have c1179 : ¬p52 → p1 → p81 → False := ar5_6_1179 k r0 r1 r2 r3 dom
  have c1181 : p113 → p29 → False := ar5_6_1181 k r0 r1 r2 r3 dom
  have c1182 : p1 → ¬p41 → False := ar5_6_1182 k r0 r1 r2 r3 dom
  have c1183 : ¬p97 → False := ar5_6_1183 k r0 r1 r2 r3 dom
  have c1185 : p58 → False := ar5_6_1185 k r0 r1 r2 r3 dom
  have c1186 : p59 → False := ar5_6_1186 k r0 r1 r2 r3 dom
  have c1188 : p19 → p6 → False := ar5_6_1188 k r0 r1 r2 r3 dom
  have c1189 : p63 → p1 → False := ar5_6_1189 k r0 r1 r2 r3 dom
  have c1191 : p1 → ¬p98 → p95 → False := ar5_6_1191 k r0 r1 r2 r3 dom
  have c1192 : ¬p101 → ¬p6 → False := ar5_6_1192 k r0 r1 r2 r3 dom
  have c1193 : p1 → p20 → False := ar5_6_1193 k r0 r1 r2 r3 dom
  have c1194 : p26 → False := ar5_6_1194 k r0 r1 r2 r3 dom
  have c1195 : p133 → False := ar5_6_1195 k r0 r1 r2 r3 dom
  have c1196 : p18 → ¬p155 → False := ar5_6_1196 k r0 r1 r2 r3 dom
  have c1198 : ¬p1 → p4 → False := ar5_6_1198 k r0 r1 r2 r3 dom
  have c1199 : p52 → ¬p1 → False := ar5_6_1199 k r0 r1 r2 r3 dom
  have c1200 : ¬p125 → p28 → False := ar5_6_1200 k r0 r1 r2 r3 dom
  have c1201 : p30 → False := ar5_6_1201 k r0 r1 r2 r3 dom
  have c1203 : p126 → False := ar5_6_1203 k r0 r1 r2 r3 dom
  have c1204 : ¬p1 → ¬p3 → p34 → False := ar5_6_1204 k r0 r1 r2 r3 dom
  have c1205 : ¬p60 → p28 → False := ar5_6_1205 k r0 r1 r2 r3 dom
  have c1207 : ¬p138 → p28 → False := ar5_6_1207 k r0 r1 r2 r3 dom
  have c1208 : ¬p137 → False := ar5_6_1208 k r0 r1 r2 r3 dom
  have c1209 : p7 → ¬p125 → False := ar5_6_1209 k r0 r1 r2 r3 dom
  have c1210 : p7 → ¬p60 → False := ar5_6_1210 k r0 r1 r2 r3 dom
  have c1211 : ¬p1 → p34 → ¬p8 → False := ar5_6_1211 k r0 r1 r2 r3 dom
  have c1212 : p17 → False := ar5_6_1212 k r0 r1 r2 r3 dom
  have c1213 : ¬p1 → p29 → p28 → False := ar5_6_1213 k r0 r1 r2 r3 dom
  have c1214 : p32 → p29 → False := ar5_6_1214 k r0 r1 r2 r3 dom
  have c1215 : ¬p2 → ¬p7 → False := ar5_6_1215 k r0 r1 r2 r3 dom
  have c1217 : p52 → ¬p72 → False := ar5_6_1217 k r0 r1 r2 r3 dom
  have c1218 : ¬p2 → ¬p79 → False := ar5_6_1218 k r0 r1 r2 r3 dom
  have c1219 : p85 → False := ar5_6_1219 k r0 r1 r2 r3 dom
  have c1221 : ¬p162 → p1 → False := ar5_6_1221 k r0 r1 r2 r3 dom
  have c1222 : p42 → False := ar5_6_1222 k r0 r1 r2 r3 dom
  have c1223 : p54 → p4 → False := ar5_6_1223 k r0 r1 r2 r3 dom
  have c1225 : ¬p2 → ¬p40 → False := ar5_6_1225 k r0 r1 r2 r3 dom
  have c1226 : p15 → False := ar5_6_1226 k r0 r1 r2 r3 dom
  have c1227 : ¬p2 → ¬p70 → p1 → False := ar5_6_1227 k r0 r1 r2 r3 dom
  have c1228 : p78 → False := ar5_6_1228 k r0 r1 r2 r3 dom
  have c1229 : ¬p2 → p52 → ¬p4 → ¬p100 → False := ar5_6_1229 k r0 r1 r2 r3 dom
  have c1231 : ¬p80 → ¬p73 → p1 → ¬p6 → False := ar5_6_1231 k r0 r1 r2 r3 dom
  have c1232 : p37 → ¬p6 → False := ar5_6_1232 k r0 r1 r2 r3 dom
  have c1233 : p52 → ¬p4 → p103 → False := ar5_6_1233 k r0 r1 r2 r3 dom
  have c1234 : ¬p2 → p106 → p6 → False := ar5_6_1234 k r0 r1 r2 r3 dom
  have c1235 : ¬p20 → p3 → False := ar5_6_1235 k r0 r1 r2 r3 dom
  have c1236 : ¬b545 → False := by
    intro h0
    have w0 : ¬b546 := fun hh => c1165 hh
    exact c1162 w0 h0
  have c1237 : p80 → False := by
    intro h0
    have w0 : ¬b546 := fun hh => c1165 hh
    exact c1163 w0 h0
  have c1238 : ¬b230 → False := by
    intro h0
    have w0 : b545 := Classical.byContradiction (fun hh => c1236 hh)
    exact c1159 w0 h0
  have c1239 : ¬b544 → False := by
    intro h0
    have w0 : b545 := Classical.byContradiction (fun hh => c1236 hh)
    exact c1160 w0 h0
  have c1240 : b298 → False := by
    intro h0
    have w0 : ¬p80 := fun hh => c1237 hh
    exact c372 h0 w0
  have c1241 : ¬b330 → False := by
    intro h0
    have w0 : b544 := Classical.byContradiction (fun hh => c1239 hh)
    exact c1156 w0 h0
  have c1242 : ¬b543 → False := by
    intro h0
    have w0 : b544 := Classical.byContradiction (fun hh => c1239 hh)
    exact c1157 w0 h0
  have c1243 : ¬b374 → False := by
    intro h0
    have w0 : b543 := Classical.byContradiction (fun hh => c1242 hh)
    exact c1153 w0 h0
  have c1244 : ¬b542 → False := by
    intro h0
    have w0 : b543 := Classical.byContradiction (fun hh => c1242 hh)
    exact c1154 w0 h0
  have c1245 : ¬b414 → False := by
    intro h0
    have w0 : b542 := Classical.byContradiction (fun hh => c1244 hh)
    exact c1150 w0 h0
  have c1246 : ¬b541 → False := by
    intro h0
    have w0 : b542 := Classical.byContradiction (fun hh => c1244 hh)
    exact c1151 w0 h0
  have c1247 : ¬b460 → False := by
    intro h0
    have w0 : b541 := Classical.byContradiction (fun hh => c1246 hh)
    exact c1147 w0 h0
  have c1248 : ¬b540 → False := by
    intro h0
    have w0 : b541 := Classical.byContradiction (fun hh => c1246 hh)
    exact c1148 w0 h0
  have c1249 : b509 → False := by
    intro h0
    have w0 : ¬p175 := fun hh => c1166 hh
    exact c1046 h0 w0
  have c1250 : b237 → False := by
    intro h0
    have w0 : ¬p9 := fun hh => c1167 hh
    exact c176 h0 w0
  have c1252 : b489 → False := by
    intro h0
    have w0 : ¬p9 := fun hh => c1167 hh
    exact c981 h0 w0
  have c1253 : b444 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c1186 hh
    exact c838 h0 w0
  have c1254 : b478 → False := by
    intro h0
    have w0 : ¬p59 := fun hh => c1186 hh
    exact c946 h0 w0
  have c1258 : b437 → False := by
    intro h0
    have w0 : ¬p133 := fun hh => c1195 hh
    exact c814 h0 w0
  have c1259 : b216 → False := by
    intro h0
    have w0 : ¬p17 := fun hh => c1212 hh
    exact c108 h0 w0
  have c1261 : b304 → False := by
    intro h0
    have w0 : ¬p85 := fun hh => c1219 hh
    exact c390 h0 w0
  have c1262 : b238 → False := by
    intro h0
    have w0 : ¬p42 := fun hh => c1222 hh
    have w1 : ¬b237 := fun hh => c1250 hh
    exact c182 w0 w1 h0
  have c1264 : b490 → False := by
    intro h0
    have w0 : ¬p42 := fun hh => c1222 hh
    have w1 : ¬b489 := fun hh => c1252 hh
    exact c987 w0 w1 h0
  have c1266 : b258 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c1226 hh
    exact c242 h0 w0
  have c1268 : b259 → False := by
    intro h0
    have w0 : ¬b258 := fun hh => c1266 hh
    have w1 : ¬p58 := fun hh => c1185 hh
    exact c247 h0 w1 w0
  have c1269 : b260 → False := by
    intro h0
    have w0 : ¬b259 := fun hh => c1268 hh
    have w1 : ¬p9 := fun hh => c1167 hh
    exact c251 w1 w0 h0
  have c1270 : b510 → False := by
    intro h0
    have w0 : ¬p78 := fun hh => c1228 hh
    exact c1048 h0 w0
  have c1271 : ¬p73 → p1 → ¬p6 → False := by
    intro h0 h1 h2
    have w0 : ¬p80 := fun hh => c1237 hh
    exact c1231 w0 h0 h1 h2
  have c1272 : b533 → False := by
    intro h0
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : b374 := Classical.byContradiction (fun hh => c1243 hh)
    have w2 : p52 := Classical.byContradiction (fun hh => c1123 h0 hh)
    have w3 : b532 := Classical.byContradiction (fun hh => c1124 h0 hh)
    have w4 : p1 := Classical.byContradiction (fun hh => c1199 w2 hh)
    have w5 : p72 := Classical.byContradiction (fun hh => c1217 w2 hh)
    have w6 : ¬b211 := fun hh => c154 w4 hh w0
    have w7 : p51 := Classical.byContradiction (fun hh => c1174 w4 hh)
    have w8 : ¬p20 := fun hh => c1193 w4 hh
    have w9 : ¬b184 := fun hh => c92 w6 hh
    have w10 : ¬p3 := fun hh => c1235 w8 hh
    have w11 : b183 := Classical.byContradiction (fun hh => c4 hh w10)
    have w12 : ¬p2 := fun hh => c9 w9 hh w11
    have w13 : ¬b531 := fun hh => c1117 hh w12
    have w14 : p79 := Classical.byContradiction (fun hh => c1218 w12 hh)
    have w15 : p40 := Classical.byContradiction (fun hh => c1225 w12 hh)
    have w16 : p70 := Classical.byContradiction (fun hh => c1227 w12 hh w4)
    have w17 : b527 := Classical.byContradiction (fun hh => c1122 w3 hh w13)
    have w18 : ¬b294 := fun hh => c361 hh w5 w14
    have w19 : ¬b249 := fun hh => c217 hh w7 w15
    have w20 : ¬b525 := fun hh => c1098 hh w16
    have w21 : b526 := Classical.byContradiction (fun hh => c1105 w17 hh)
    have w22 : p62 := Classical.byContradiction (fun hh => c1103 hh w20 w21)
    have w23 : b524 := Classical.byContradiction (fun hh => c1101 w22 hh w21)
    have w24 : p37 := Classical.byContradiction (fun hh => c1094 w23 hh)
    have w25 : ¬p4 := fun hh => c1095 w23 hh
    have w26 : p6 := Classical.byContradiction (fun hh => c1232 w24 hh)
    have w27 : ¬b331 := fun hh => c480 hh w25 w18
    have w28 : ¬b355 := fun hh => c553 hh w25 w19
    have w29 : ¬p19 := fun hh => c1188 hh w26
    have w30 : ¬p106 := fun hh => c1234 w12 hh w26
    have w31 : ¬b332 := fun hh => c482 hh w27
    have w32 : ¬b356 := fun hh => c555 hh w28
    have w33 : ¬b341 := fun hh => c508 hh w29
    have w34 : ¬b360 := fun hh => c566 hh w29
    have w35 : ¬b337 := fun hh => c496 hh w30
    have w36 : ¬b365 := fun hh => c581 hh w30
    have w37 : ¬b342 := fun hh => c513 hh w35 w33
    have w38 : ¬b366 := fun hh => c586 hh w34 w36
    have w39 : ¬b343 := fun hh => c516 hh w31 w37
    have w40 : ¬b367 := fun hh => c589 hh w32 w38
    have w41 : ¬b354 := fun hh => c548 w2 w39 hh
    have w42 : ¬b373 := fun hh => c606 w4 w40 hh
    exact c611 w1 w41 w42
  have c1273 : b515 → p70 → False := by
    intro h0 h1
    have w0 : ¬b511 := fun hh => c1052 hh h1
    have w1 : ¬b512 := fun hh => c1055 hh w0
    have w2 : ¬b514 := fun hh => c1061 hh h1
    have w3 : p69 := Classical.byContradiction (fun hh => c1067 hh w2 h0)
    exact c1065 w3 w1 h0
  have c1274 : b440 → ¬b439 → False := by
    intro h0 h1
    have w0 : ¬b437 := fun hh => c1258 hh
    have w1 : ¬p151 := fun hh => c825 hh w0 h0
    exact c827 w1 h1 h0
  have c1275 : ¬p1 → ¬b214 → ¬p60 → False := by
    intro h0 h1 h2
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : ¬p7 := fun hh => c1210 hh h2
    have w2 : ¬b223 := fun hh => c132 hh w1
    have w3 : ¬p28 := fun hh => c1205 h2 hh
    have w4 : b229 := Classical.byContradiction (fun hh => c156 h0 hh w0)
    have w5 : b228 := Classical.byContradiction (fun hh => c152 w4 w3 hh)
    have w6 : b227 := Classical.byContradiction (fun hh => c149 w5 h1 hh)
    have w7 : p34 := Classical.byContradiction (fun hh => c144 w6 hh)
    have w8 : b226 := Classical.byContradiction (fun hh => c145 w6 hh)
    have w9 : p3 := Classical.byContradiction (fun hh => c1204 h0 hh w7)
    have w10 : b225 := Classical.byContradiction (fun hh => c143 w8 w2 hh)
    have w11 : ¬b224 := fun hh => c136 hh w9
    exact c139 w10 w11
  have c1276 : b430 → p1 → False := by
    intro h0 h1
    have w0 : ¬b429 := fun hh => c786 hh h1
    have w1 : ¬b427 := fun hh => c780 hh h1
    have w2 : ¬p146 := fun hh => c790 hh w1 h0
    exact c792 w2 w0 h0
  have c1277 : b431 → p1 → False := by
    intro h0 h1
    have w0 : ¬b430 := fun hh => c1276 hh h1
    have w1 : ¬b426 := fun hh => c777 hh h1
    have w2 : ¬p143 := fun hh => c794 hh w1 h0
    exact c796 w2 w0 h0
  have c1278 : p1 → p2 → False := by
    intro h0 h1
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : ¬b211 := fun hh => c154 h0 hh w0
    have w2 : ¬p20 := fun hh => c1193 h0 hh
    have w3 : ¬b184 := fun hh => c92 w1 hh
    have w4 : ¬p3 := fun hh => c1235 w2 hh
    have w5 : ¬b183 := fun hh => c9 w3 h1 hh
    exact c4 w5 w4
  have c1279 : b214 → False := by
    intro h0
    have w0 : ¬p30 := fun hh => c1201 hh
    have w1 : p29 := Classical.byContradiction (fun hh => c102 h0 hh)
    have w2 : b213 := Classical.byContradiction (fun hh => c103 h0 hh)
    have w3 : ¬p32 := fun hh => c1214 hh w1
    have w4 : b212 := Classical.byContradiction (fun hh => c101 w0 hh w2)
    exact c95 w4 w3
  have c1280 : ¬p60 → False := by
    intro h0
    have w0 : ¬b214 := fun hh => c1279 hh
    have w1 : ¬p7 := fun hh => c1210 hh h0
    have w2 : p1 := Classical.byContradiction (fun hh => c1275 hh w0 h0)
    have w3 : p2 := Classical.byContradiction (fun hh => c1215 hh w1)
    exact c1278 w2 w3
  have c1281 : b406 → False := by
    intro h0
    have w0 : p60 := Classical.byContradiction (fun hh => c1280 hh)
    exact c712 h0 w0
  have c1282 : b521 → False := by
    intro h0
    have w0 : p60 := Classical.byContradiction (fun hh => c1280 hh)
    exact c1084 h0 w0
  have c1283 : b522 → False := by
    intro h0
    have w0 : ¬b521 := fun hh => c1282 hh
    exact c1088 h0 w0
  have c1284 : ¬b515 → b516 → False := by
    intro h0 h1
    have w0 : ¬b510 := fun hh => c1270 hh
    have w1 : p62 := Classical.byContradiction (fun hh => c1071 hh h0 h1)
    exact c1069 w1 w0 h1
  have c1285 : b523 → False := by
    intro h0
    have w0 : ¬b522 := fun hh => c1283 hh
    have w1 : p52 := Classical.byContradiction (fun hh => c1093 hh w0 h0)
    have w2 : p1 := Classical.byContradiction (fun hh => c1199 w1 hh)
    have w3 : b520 := Classical.byContradiction (fun hh => c1091 w1 hh h0)
    have w4 : ¬p2 := fun hh => c1278 w2 hh
    have w5 : ¬b519 := fun hh => c1078 hh w4
    have w6 : p70 := Classical.byContradiction (fun hh => c1227 w4 hh w2)
    have w7 : b517 := Classical.byContradiction (fun hh => c1083 w3 hh w5)
    have w8 : ¬b515 := fun hh => c1273 hh w6
    have w9 : b516 := Classical.byContradiction (fun hh => c1073 w7 hh)
    exact c1284 w8 w9
  have c1286 : b534 → False := by
    intro h0
    have w0 : ¬b523 := fun hh => c1285 hh
    have w1 : ¬b533 := fun hh => c1272 hh
    exact c1128 h0 w0 w1
  have c1287 : b535 → False := by
    intro h0
    have w0 : ¬b534 := fun hh => c1286 hh
    have w1 : ¬b509 := fun hh => c1249 hh
    exact c1131 h0 w1 w0
  have c1288 : b508 → False := by
    intro h0
    have w0 : ¬b238 := fun hh => c1262 hh
    have w1 : ¬b260 := fun hh => c1269 hh
    have w2 : ¬p30 := fun hh => c1201 hh
    have w3 : b330 := Classical.byContradiction (fun hh => c1241 hh)
    have w4 : ¬b304 := fun hh => c1261 hh
    have w5 : ¬b298 := fun hh => c1240 hh
    have w6 : p4 := Classical.byContradiction (fun hh => c1042 h0 hh)
    have w7 : b507 := Classical.byContradiction (fun hh => c1043 h0 hh)
    have w8 : p1 := Classical.byContradiction (fun hh => c1198 hh w6)
    have w9 : ¬p54 := fun hh => c1223 hh w6
    have w10 : p41 := Classical.byContradiction (fun hh => c1182 w8 hh)
    have w11 : ¬p2 := fun hh => c1278 w8 hh
    have w12 : ¬b247 := fun hh => c208 hh w9
    have w13 : ¬b240 := fun hh => c187 w10 w0 hh
    have w14 : ¬b261 := fun hh => c253 w10 w1 hh
    have w15 : ¬b244 := fun hh => c199 hh w11
    have w16 : ¬b251 := fun hh => c221 hh w11
    have w17 : ¬b313 := fun hh => c420 hh w11
    have w18 : ¬b506 := fun hh => c1036 hh w11
    have w19 : p70 := Classical.byContradiction (fun hh => c1227 w11 hh w8)
    have w20 : ¬b248 := fun hh => c214 w2 w12 hh
    have w21 : ¬b241 := fun hh => c191 hh w13
    have w22 : ¬b262 := fun hh => c257 hh w14
    have w23 : ¬b263 := fun hh => c261 hh w16 w22
    have w24 : b502 := Classical.byContradiction (fun hh => c1041 w7 hh w18)
    have w25 : ¬b500 := fun hh => c1017 hh w19
    have w26 : ¬b245 := fun hh => c204 hh w21 w15
    have w27 : ¬b265 := fun hh => c266 w8 w23 hh
    have w28 : b501 := Classical.byContradiction (fun hh => c1024 w24 hh)
    have w29 : ¬b246 := fun hh => c206 hh w26
    have w30 : p84 := Classical.byContradiction (fun hh => c1022 hh w25 w28)
    have w31 : b329 := Classical.byContradiction (fun hh => c477 w3 w29 hh)
    have w32 : ¬b310 := fun hh => c411 w30 w4 hh
    have w33 : b499 := Classical.byContradiction (fun hh => c1020 w30 hh w28)
    have w34 : b328 := Classical.byContradiction (fun hh => c474 w31 w20 hh)
    have w35 : ¬b311 := fun hh => c415 hh w32
    have w36 : ¬p52 := fun hh => c1014 w33 hh
    have w37 : b327 := Classical.byContradiction (fun hh => c471 w34 w27 hh)
    have w38 : ¬b314 := fun hh => c425 hh w35 w17
    have w39 : ¬p74 := fun hh => c1177 hh w36
    have w40 : ¬p81 := fun hh => c1179 w36 w8 hh
    have w41 : ¬b325 := fun hh => c460 w6 w38 hh
    have w42 : ¬b281 := fun hh => c318 hh w39
    have w43 : ¬b300 := fun hh => c377 hh w40
    have w44 : ¬b282 := fun hh => c323 w36 w42 hh
    have w45 : ¬b301 := fun hh => c382 hh w5 w43
    have w46 : b326 := Classical.byContradiction (fun hh => c468 w37 w44 hh)
    have w47 : ¬b302 := fun hh => c386 w36 w45 hh
    exact c465 w46 w47 w41
  have c1289 : b536 → False := by
    intro h0
    have w0 : ¬b508 := fun hh => c1288 hh
    have w1 : ¬b535 := fun hh => c1287 hh
    exact c1134 h0 w0 w1
  have c1291 : ¬p52 → ¬b456 → ¬b345 → p1 → False := by
    intro h0 h1 h2 h3
    have w0 : b460 := Classical.byContradiction (fun hh => c1247 hh)
    have w1 : b459 := Classical.byContradiction (fun hh => c891 h0 hh w0)
    have w2 : ¬p74 := fun hh => c1177 hh h0
    have w3 : ¬p81 := fun hh => c1179 h0 h3 hh
    have w4 : ¬b281 := fun hh => c318 hh w2
    have w5 : ¬b348 := fun hh => c529 hh w3
    have w6 : b458 := Classical.byContradiction (fun hh => c887 w1 w4 hh)
    have w7 : ¬b457 := fun hh => c881 hh w5 h1
    exact c884 w6 h2 w7
  have c1293 : b344 → False := by
    intro h0
    have w0 : p29 := Classical.byContradiction (fun hh => c517 h0 hh)
    have w1 : p113 := Classical.byContradiction (fun hh => c518 h0 hh)
    exact c1181 w1 w0
  have c1294 : b345 → False := by
    intro h0
    have w0 : ¬b344 := fun hh => c1293 hh
    exact c521 h0 w0
  have c1295 : b441 → p1 → False := by
    intro h0 h1
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : ¬p26 := fun hh => c1194 hh
    have w2 : ¬b211 := fun hh => c154 h1 hh w0
    have w3 : ¬b210 := fun hh => c93 w2 hh
    have w4 : ¬b209 := fun hh => c90 w3 hh
    have w5 : ¬p20 := fun hh => c1193 h1 hh
    have w6 : p19 := Classical.byContradiction (fun hh => c828 h0 hh)
    have w7 : b440 := Classical.byContradiction (fun hh => c829 h0 hh)
    have w8 : ¬b208 := fun hh => c88 w4 w6 hh
    have w9 : b439 := Classical.byContradiction (fun hh => c1274 w7 hh)
    have w10 : ¬b207 := fun hh => c84 w5 hh w8
    have w11 : ¬p155 := fun hh => c821 w9 hh
    have w12 : p18 := Classical.byContradiction (fun hh => c81 w10 w1 hh)
    exact c1196 w12 w11
  have c1296 : ¬p4 → p52 → ¬b323 → p73 → p101 → p1 → b325 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have w0 : p97 := Classical.byContradiction (fun hh => c1183 hh)
    have w1 : ¬p2 := fun hh => c1278 h5 hh
    have w2 : ¬p63 := fun hh => c1189 hh h5
    have w3 : b324 := Classical.byContradiction (fun hh => c462 h0 hh h6)
    have w4 : p100 := Classical.byContradiction (fun hh => c1229 w1 h1 h0 hh)
    have w5 : b320 := Classical.byContradiction (fun hh => c458 w3 hh h2)
    have w6 : ¬b317 := fun hh => c435 hh w4 h4
    have w7 : b319 := Classical.byContradiction (fun hh => c445 w5 hh)
    have w8 : ¬b318 := fun hh => c439 w2 w6 hh
    have w9 : p95 := Classical.byContradiction (fun hh => c443 hh w8 w7)
    have w10 : b316 := Classical.byContradiction (fun hh => c441 w9 hh w7)
    have w11 : p98 := Classical.byContradiction (fun hh => c1191 h5 hh w9)
    have w12 : ¬p96 := fun hh => c430 hh w0 w10
    have w13 : ¬b315 := fun hh => c428 hh w11 h3
    exact c432 w12 w13 w10
  have c1297 : b309 → p70 → False := by
    intro h0 h1
    have w0 : ¬b305 := fun hh => c394 hh h1
    have w1 : ¬b306 := fun hh => c397 hh w0
    have w2 : ¬b308 := fun hh => c403 hh h1
    have w3 : p87 := Classical.byContradiction (fun hh => c409 hh w2 h0)
    exact c407 w3 w1 h0
  have c1298 : p6 → ¬b332 → p52 → ¬b356 → p1 → False := by
    intro h0 h1 h2 h3 h4
    have w0 : b374 := Classical.byContradiction (fun hh => c1243 hh)
    have w1 : ¬p2 := fun hh => c1278 h4 hh
    have w2 : ¬p19 := fun hh => c1188 hh h0
    have w3 : ¬p106 := fun hh => c1234 w1 hh h0
    have w4 : ¬b341 := fun hh => c508 hh w2
    have w5 : ¬b360 := fun hh => c566 hh w2
    have w6 : ¬b337 := fun hh => c496 hh w3
    have w7 : ¬b365 := fun hh => c581 hh w3
    have w8 : ¬b366 := fun hh => c586 hh w5 w7
    have w9 : ¬b342 := fun hh => c513 hh w6 w4
    have w10 : ¬b367 := fun hh => c589 hh h3 w8
    have w11 : ¬b343 := fun hh => c516 hh h1 w9
    have w12 : ¬b373 := fun hh => c606 h4 w10 hh
    have w13 : ¬b354 := fun hh => c548 h2 w11 hh
    exact c611 w0 w13 w12
  have c1299 : p52 → ¬p4 → p1 → b325 → False := by
    intro h0 h1 h2 h3
    have w0 : p51 := Classical.byContradiction (fun hh => c1174 h2 hh)
    have w1 : ¬p2 := fun hh => c1278 h2 hh
    have w2 : p40 := Classical.byContradiction (fun hh => c1225 w1 hh)
    have w3 : ¬b249 := fun hh => c217 hh w0 w2
    have w4 : ¬b355 := fun hh => c553 hh h1 w3
    have w5 : ¬b356 := fun hh => c555 hh w4
    have w6 : p79 := Classical.byContradiction (fun hh => c1218 w1 hh)
    have w7 : p72 := Classical.byContradiction (fun hh => c1217 h0 hh)
    have w8 : ¬p103 := fun hh => c1233 h0 h1 hh
    have w9 : ¬b294 := fun hh => c361 hh w7 w6
    have w10 : ¬b322 := fun hh => c450 hh w8
    have w11 : ¬b331 := fun hh => c480 hh h1 w9
    have w12 : ¬b323 := fun hh => c454 hh w10
    have w13 : ¬b332 := fun hh => c482 hh w11
    have w14 : ¬p6 := fun hh => c1298 hh w13 h0 w5 h2
    have w15 : p101 := Classical.byContradiction (fun hh => c1192 hh w14)
    have w16 : p73 := Classical.byContradiction (fun hh => c1271 hh h2 w14)
    exact c1296 h1 h0 w12 w16 w15 h2 h3
  have c1300 : ¬p52 → ¬b434 → p1 → False := by
    intro h0 h1 h2
    have w0 : ¬b444 := fun hh => c1253 hh
    have w1 : ¬b345 := fun hh => c1294 hh
    have w2 : ¬p2 := fun hh => c1278 h2 hh
    have w3 : ¬b451 := fun hh => c861 hh w2
    have w4 : p41 := Classical.byContradiction (fun hh => c1182 h2 hh)
    have w5 : ¬b447 := fun hh => c849 w4 w0 hh
    have w6 : ¬b448 := fun hh => c853 hh w5
    have w7 : ¬b449 := fun hh => c856 hh w6
    have w8 : ¬b452 := fun hh => c866 hh w7 w3
    have w9 : ¬b441 := fun hh => c1295 hh h2
    have w10 : ¬b453 := fun hh => c869 hh w9 w8
    have w11 : ¬b454 := fun hh => c871 hh w10
    have w12 : ¬p81 := fun hh => c1179 h0 h2 hh
    have w13 : b456 := Classical.byContradiction (fun hh => c1291 h0 hh w1 h2)
    have w14 : ¬b351 := fun hh => c538 hh w12
    have w15 : b455 := Classical.byContradiction (fun hh => c878 w13 h1 hh)
    exact c875 w15 w11 w14
  have c1301 : b310 → ¬b309 → False := by
    intro h0 h1
    have w0 : ¬b304 := fun hh => c1261 hh
    have w1 : ¬p84 := fun hh => c411 hh w0 h0
    exact c413 w1 h1 h0
  have c1302 : p1 → b325 → False := by
    intro h0 h1
    have w0 : ¬b431 := fun hh => c1277 hh h0
    have w1 : ¬p2 := fun hh => c1278 h0 hh
    have w2 : ¬b313 := fun hh => c420 hh w1
    have w3 : p70 := Classical.byContradiction (fun hh => c1227 w1 hh h0)
    have w4 : ¬b309 := fun hh => c1297 hh w3
    have w5 : ¬b310 := fun hh => c1301 hh w4
    have w6 : ¬b311 := fun hh => c415 hh w5
    have w7 : ¬b314 := fun hh => c425 hh w6 w2
    have w8 : ¬p4 := fun hh => c460 hh w7 h1
    have w9 : ¬p52 := fun hh => c1299 hh w8 h0 h1
    have w10 : ¬p81 := fun hh => c1179 w9 h0 hh
    have w11 : b434 := Classical.byContradiction (fun hh => c1300 w9 hh h0)
    have w12 : ¬b432 := fun hh => c798 hh w10
    have w13 : ¬p144 := fun hh => c804 hh w0 w11
    have w14 : ¬b433 := fun hh => c801 hh w12
    exact c806 w13 w14 w11
  have c1303 : ¬p2 → b372 → ¬p1 → False := by
    intro h0 h1 h2
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : ¬p126 := fun hh => c1203 hh
    have w2 : ¬b214 := fun hh => c1279 hh
    have w3 : ¬b216 := fun hh => c1259 hh
    have w4 : b229 := Classical.byContradiction (fun hh => c156 h2 hh w0)
    have w5 : ¬b225 := fun hh => c138 hh h0
    have w6 : p7 := Classical.byContradiction (fun hh => c1215 h0 hh)
    have w7 : p125 := Classical.byContradiction (fun hh => c1209 w6 hh)
    have w8 : ¬b370 := fun hh => c598 hh w7 w1
    have w9 : ¬b371 := fun hh => c600 hh w8
    have w10 : b369 := Classical.byContradiction (fun hh => c604 h1 hh w9)
    have w11 : p29 := Classical.byContradiction (fun hh => c593 w10 hh)
    have w12 : ¬p28 := fun hh => c1213 h2 w11 hh
    have w13 : b228 := Classical.byContradiction (fun hh => c152 w4 w12 hh)
    have w14 : b227 := Classical.byContradiction (fun hh => c149 w13 w2 hh)
    have w15 : p34 := Classical.byContradiction (fun hh => c144 w14 hh)
    have w16 : b226 := Classical.byContradiction (fun hh => c145 w14 hh)
    have w17 : p8 := Classical.byContradiction (fun hh => c1211 h2 w15 hh)
    have w18 : b223 := Classical.byContradiction (fun hh => c143 w16 hh w5)
    have w19 : ¬b222 := fun hh => c129 w17 w3 hh
    exact c133 w18 w19
  have c1304 : b227 → ¬b223 → ¬p1 → False := by
    intro h0 h1 h2
    have w0 : p34 := Classical.byContradiction (fun hh => c144 h0 hh)
    have w1 : b226 := Classical.byContradiction (fun hh => c145 h0 hh)
    have w2 : p3 := Classical.byContradiction (fun hh => c1204 h2 hh w0)
    have w3 : b225 := Classical.byContradiction (fun hh => c143 w1 h1 hh)
    have w4 : ¬b224 := fun hh => c136 hh w2
    exact c139 w3 w4
  have c1305 : b372 → ¬p1 → False := by
    intro h0 h1
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : ¬b214 := fun hh => c1279 hh
    have w2 : ¬p126 := fun hh => c1203 hh
    have w3 : b229 := Classical.byContradiction (fun hh => c156 h1 hh w0)
    have w4 : p2 := Classical.byContradiction (fun hh => c1303 hh h0 h1)
    have w5 : ¬p7 := fun hh => c1175 hh w4
    have w6 : ¬b223 := fun hh => c132 hh w5
    have w7 : ¬b227 := fun hh => c1304 hh w6 h1
    have w8 : ¬b228 := fun hh => c149 hh w1 w7
    have w9 : p28 := Classical.byContradiction (fun hh => c152 w3 hh w8)
    have w10 : p125 := Classical.byContradiction (fun hh => c1200 hh w9)
    have w11 : ¬p29 := fun hh => c1213 h1 hh w9
    have w12 : ¬b370 := fun hh => c598 hh w10 w2
    have w13 : ¬b369 := fun hh => c593 hh w11
    have w14 : ¬b371 := fun hh => c600 hh w12
    exact c604 h0 w13 w14
  have c1306 : ¬p7 → ¬p1 → False := by
    intro h0 h1
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : b414 := Classical.byContradiction (fun hh => c1245 hh)
    have w2 : ¬b344 := fun hh => c1293 hh
    have w3 : ¬b214 := fun hh => c1279 hh
    have w4 : ¬b406 := fun hh => c1281 hh
    have w5 : p137 := Classical.byContradiction (fun hh => c1208 hh)
    have w6 : b413 := Classical.byContradiction (fun hh => c739 h1 hh w1)
    have w7 : ¬p52 := fun hh => c1199 hh h1
    have w8 : ¬p74 := fun hh => c1177 hh w7
    have w9 : b412 := Classical.byContradiction (fun hh => c735 w6 w8 hh)
    have w10 : ¬b372 := fun hh => c1305 hh h1
    have w11 : ¬b369 := fun hh => c602 w10 hh
    have w12 : b411 := Classical.byContradiction (fun hh => c732 w9 w11 hh)
    have w13 : ¬b371 := fun hh => c603 w10 hh
    have w14 : b229 := Classical.byContradiction (fun hh => c156 h1 hh w0)
    have w15 : ¬b223 := fun hh => c132 hh h0
    have w16 : ¬b397 := fun hh => c684 hh h0
    have w17 : ¬b227 := fun hh => c1304 hh w15 h1
    have w18 : ¬b407 := fun hh => c717 hh w2 w17
    have w19 : ¬b228 := fun hh => c149 hh w3 w17
    have w20 : ¬b408 := fun hh => c720 hh w13 w18
    have w21 : p28 := Classical.byContradiction (fun hh => c152 w14 hh w19)
    have w22 : ¬b409 := fun hh => c723 hh w4 w20
    have w23 : p138 := Classical.byContradiction (fun hh => c1207 hh w21)
    have w24 : ¬b405 := fun hh => c709 w5 w23 hh
    have w25 : ¬b410 := fun hh => c726 hh w24 w22
    have w26 : b403 := Classical.byContradiction (fun hh => c729 w12 hh w25)
    have w27 : p34 := Classical.byContradiction (fun hh => c702 w26 hh)
    have w28 : b402 := Classical.byContradiction (fun hh => c703 w26 hh)
    have w29 : p3 := Classical.byContradiction (fun hh => c1204 h1 hh w27)
    have w30 : b401 := Classical.byContradiction (fun hh => c701 w28 w16 hh)
    have w31 : ¬b400 := fun hh => c693 hh w29
    exact c697 w30 w31
  have c1307 : b403 → ¬p1 → False := by
    intro h0 h1
    have w0 : p7 := Classical.byContradiction (fun hh => c1306 hh h1)
    have w1 : ¬p2 := fun hh => c1175 w0 hh
    have w2 : ¬b401 := fun hh => c696 hh w1
    have w3 : p34 := Classical.byContradiction (fun hh => c702 h0 hh)
    have w4 : b402 := Classical.byContradiction (fun hh => c703 h0 hh)
    have w5 : p8 := Classical.byContradiction (fun hh => c1211 h1 w3 hh)
    have w6 : b397 := Classical.byContradiction (fun hh => c701 w4 hh w2)
    have w7 : ¬b396 := fun hh => c681 hh w5
    exact c685 w6 w7
  have c1308 : ¬b227 → ¬p1 → False := by
    intro h0 h1
    have w0 : b230 := Classical.byContradiction (fun hh => c1238 hh)
    have w1 : b414 := Classical.byContradiction (fun hh => c1245 hh)
    have w2 : ¬b344 := fun hh => c1293 hh
    have w3 : ¬b214 := fun hh => c1279 hh
    have w4 : ¬b406 := fun hh => c1281 hh
    have w5 : p137 := Classical.byContradiction (fun hh => c1208 hh)
    have w6 : b413 := Classical.byContradiction (fun hh => c739 h1 hh w1)
    have w7 : ¬p52 := fun hh => c1199 hh h1
    have w8 : ¬p74 := fun hh => c1177 hh w7
    have w9 : b412 := Classical.byContradiction (fun hh => c735 w6 w8 hh)
    have w10 : ¬b372 := fun hh => c1305 hh h1
    have w11 : ¬b369 := fun hh => c602 w10 hh
    have w12 : b411 := Classical.byContradiction (fun hh => c732 w9 w11 hh)
    have w13 : ¬b403 := fun hh => c1307 hh h1
    have w14 : b410 := Classical.byContradiction (fun hh => c729 w12 w13 hh)
    have w15 : ¬b371 := fun hh => c603 w10 hh
    have w16 : b229 := Classical.byContradiction (fun hh => c156 h1 hh w0)
    have w17 : ¬b407 := fun hh => c717 hh w2 h0
    have w18 : ¬b228 := fun hh => c149 hh w3 h0
    have w19 : ¬b408 := fun hh => c720 hh w15 w17
    have w20 : p28 := Classical.byContradiction (fun hh => c152 w16 hh w18)
    have w21 : ¬b409 := fun hh => c723 hh w4 w19
    have w22 : p138 := Classical.byContradiction (fun hh => c1207 hh w20)
    have w23 : b405 := Classical.byContradiction (fun hh => c726 w14 hh w21)
    exact c709 w5 w22 w23
  have c1309 : ¬p1 → False := by
    intro h0
    have w0 : ¬b216 := fun hh => c1259 hh
    have w1 : b227 := Classical.byContradiction (fun hh => c1308 hh h0)
    have w2 : p34 := Classical.byContradiction (fun hh => c144 w1 hh)
    have w3 : b223 := Classical.byContradiction (fun hh => c1304 w1 hh h0)
    have w4 : p8 := Classical.byContradiction (fun hh => c1211 h0 w2 hh)
    have w5 : b222 := Classical.byContradiction (fun hh => c133 w3 hh)
    exact c129 w4 w0 w5
  have c1320 : ¬p41 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1309 hh)
    exact c1182 w0 h0
  have c1324 : ¬p162 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1309 hh)
    exact c1221 h0 w0
  have c1327 : p2 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1309 hh)
    exact c1278 w0 h0
  have c1329 : b325 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c1309 hh)
    exact c1302 w0 h0
  have c1338 : b240 → False := by
    intro h0
    have w0 : p41 := Classical.byContradiction (fun hh => c1320 hh)
    have w1 : ¬b238 := fun hh => c1262 hh
    exact c187 w0 w1 h0
  have c1341 : b462 → False := by
    intro h0
    have w0 : p41 := Classical.byContradiction (fun hh => c1320 hh)
    exact c895 h0 w0
  have c1342 : b480 → False := by
    intro h0
    have w0 : p41 := Classical.byContradiction (fun hh => c1320 hh)
    have w1 : ¬b478 := fun hh => c1254 hh
    exact c953 w0 w1 h0
  have c1345 : b492 → False := by
    intro h0
    have w0 : p162 := Classical.byContradiction (fun hh => c1324 hh)
    have w1 : ¬b490 := fun hh => c1264 hh
    exact c992 w0 w1 h0
  have c1346 : b244 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1327 hh
    exact c199 h0 w0
  have c1354 : b465 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1327 hh
    exact c905 h0 w0
  have c1355 : b469 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1327 hh
    exact c918 h0 w0
  have c1356 : b473 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c1327 hh
    exact c930 h0 w0
  have c1365 : b537 → False := by
    intro h0
    have w0 : ¬b325 := fun hh => c1329 hh
    have w1 : ¬b536 := fun hh => c1289 hh
    exact c1137 h0 w0 w1
  have c1371 : b241 → False := by
    intro h0
    have w0 : ¬b240 := fun hh => c1338 hh
    exact c191 h0 w0
  have c1374 : b463 → False := by
    intro h0
    have w0 : ¬b462 := fun hh => c1341 hh
    exact c899 h0 w0
  have c1375 : b481 → False := by
    intro h0
    have w0 : ¬b480 := fun hh => c1342 hh
    exact c957 h0 w0
  have c1378 : b493 → False := by
    intro h0
    have w0 : ¬b492 := fun hh => c1345 hh
    exact c996 h0 w0
  have c1379 : b470 → False := by
    intro h0
    have w0 : ¬b469 := fun hh => c1355 hh
    exact c922 h0 w0
  have c1380 : b474 → False := by
    intro h0
    have w0 : ¬b473 := fun hh => c1356 hh
    exact c934 h0 w0
  have c1394 : b245 → False := by
    intro h0
    have w0 : ¬b241 := fun hh => c1371 hh
    have w1 : ¬b244 := fun hh => c1346 hh
    exact c204 h0 w0 w1
  have c1397 : b466 → False := by
    intro h0
    have w0 : ¬b463 := fun hh => c1374 hh
    have w1 : ¬b465 := fun hh => c1354 hh
    exact c910 h0 w0 w1
  have c1398 : b482 → False := by
    intro h0
    have w0 : ¬b481 := fun hh => c1375 hh
    exact c960 h0 w0
  have c1399 : b494 → False := by
    intro h0
    have w0 : ¬b493 := fun hh => c1378 hh
    exact c999 h0 w0
  have c1406 : b246 → False := by
    intro h0
    have w0 : ¬b245 := fun hh => c1394 hh
    exact c206 h0 w0
  have c1409 : b467 → False := by
    intro h0
    have w0 : ¬b466 := fun hh => c1397 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c1309 hh)
    exact c912 w1 w0 h0
  have c1410 : b495 → False := by
    intro h0
    have w0 : ¬b482 := fun hh => c1398 hh
    have w1 : ¬b494 := fun hh => c1399 hh
    exact c1003 h0 w0 w1
  have c1415 : b538 → False := by
    intro h0
    have w0 : ¬b246 := fun hh => c1406 hh
    have w1 : ¬b537 := fun hh => c1365 hh
    exact c1140 h0 w0 w1
  have c1417 : b496 → False := by
    intro h0
    have w0 : ¬b495 := fun hh => c1410 hh
    have w1 : ¬b474 := fun hh => c1380 hh
    exact c1006 h0 w1 w0
  have c1421 : b497 → False := by
    intro h0
    have w0 : ¬b496 := fun hh => c1417 hh
    have w1 : ¬b470 := fun hh => c1379 hh
    exact c1009 h0 w1 w0
  have c1422 : b498 → False := by
    intro h0
    have w0 : ¬b497 := fun hh => c1421 hh
    exact c1011 h0 w0
  have c1423 : ¬b539 → False := by
    intro h0
    have w0 : ¬b467 := fun hh => c1409 hh
    have w1 : b540 := Classical.byContradiction (fun hh => c1248 hh)
    exact c1146 w1 w0 h0
  have c1424 : False := by
    have w0 : ¬b538 := fun hh => c1415 hh
    have w1 : ¬b498 := fun hh => c1422 hh
    have w2 : b539 := Classical.byContradiction (fun hh => c1423 hh)
    exact c1143 w2 w1 w0
  exact c1424

end DirectQ4_5
#print axioms DirectQ4_5.u5_6
