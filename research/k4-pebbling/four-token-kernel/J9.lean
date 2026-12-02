import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_9
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule1 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule2 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule3 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule4 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule5 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule6 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule7 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule8 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule9 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule10 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule13 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule14 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule15 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule16 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule17 (x y z : Prop) : ¬x → ¬z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule18 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule19 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule20 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule21 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule22 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule23 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule24 (x y : Prop) : ¬((x) ∧ (¬y)) → x → ¬y → False := by tauto

private theorem gateRule25 (x y : Prop) : ((¬x) ∨ (y)) → x → ¬y → False := by tauto

private theorem gateRule26 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule27 (x y : Prop) : ((¬x) ∨ (¬y)) → x → y → False := by tauto

private theorem gateRule28 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule29 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (¬z)) → False := by tauto

private theorem gateRule30 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule31 (x y : Prop) : ¬((x) ∨ (¬y)) → x → False := by tauto

private theorem gateRule32 (x y : Prop) : ¬((x) ∨ (¬y)) → ¬y → False := by tauto
private theorem ar9_0_194 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_0_195 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_0_196 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_0_197 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
theorem u9_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ 0) else ((¬((r1 + r2 + (-1 * k)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * k) + r2) ≤ 0) else ((¬((r1 + k + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 2)))))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2)))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p3 : Prop := (r0 ≤ 0)
  let p4 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p5 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p6 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p7 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p8 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p9 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p10 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p11 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p12 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 0)
  let p13 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p14 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p15 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p16 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p18 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p19 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p20 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p21 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p22 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 0)
  let p23 : Prop := ((r1 + k + (-1 * r2)) ≤ -2)
  let p24 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p25 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p26 : Prop := ((k + (-1 * r1)) ≤ 2)
  let p27 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p28 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p30 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p31 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p32 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p33 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p34 : Prop := (r0 ≤ 1)
  let p35 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p36 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p37 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p38 : Prop := (r2 ≤ 2)
  let p39 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p40 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p41 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p42 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p43 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p44 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p45 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p46 : Prop := (r1 ≤ 0)
  let p47 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let b48 : Prop := ((¬p1) ∧ (¬p2))
  let b49 : Prop := ((p5) ∧ (¬p6))
  let b50 : Prop := ((p4) ∧ (b49))
  let b51 : Prop := ((¬p14) ∨ (¬p15))
  let b52 : Prop := ((¬p13) ∨ (b51))
  let b53 : Prop := ((p11) ∧ (p12) ∨ ¬(p11) ∧ (b52))
  let b54 : Prop := ((p10) ∧ (b53))
  let b55 : Prop := ((p17) ∧ (¬p14) ∨ ¬(p17) ∧ (¬p18))
  let b56 : Prop := ((¬p16) ∧ (b55))
  let b57 : Prop := ((p9) ∧ (b54) ∨ ¬(p9) ∧ (b56))
  let b58 : Prop := ((p8) ∧ (b57))
  let b59 : Prop := ((p7) ∧ (b58))
  let b60 : Prop := ((¬p14) ∨ (¬p24))
  let b61 : Prop := ((¬p23) ∨ (b60))
  let b62 : Prop := ((p11) ∧ (p22) ∨ ¬(p11) ∧ (b61))
  let b63 : Prop := ((p21) ∧ (b62))
  let b64 : Prop := ((p25) ∧ (¬p14) ∨ ¬(p25) ∧ (¬p26))
  let b65 : Prop := ((¬p16) ∧ (b64))
  let b66 : Prop := ((p20) ∧ (b63) ∨ ¬(p20) ∧ (b65))
  let b67 : Prop := ((p19) ∧ (b66))
  let b68 : Prop := ((b59) ∨ (b67))
  let b69 : Prop := ((b50) ∨ (b68))
  let b70 : Prop := ((¬p1) ∨ (p29))
  let b71 : Prop := ((p28) ∧ (b70))
  let b72 : Prop := ((¬p32) ∨ (¬p33))
  let b73 : Prop := ((p30) ∧ (¬p31) ∨ ¬(p30) ∧ (b72))
  let b74 : Prop := ((¬p1) ∧ (¬p32))
  let b75 : Prop := ((p14) ∧ (¬p35))
  let b76 : Prop := ((p10) ∧ (b75))
  let b77 : Prop := ((p37) ∧ (¬p16))
  let b78 : Prop := ((p14) ∧ (b77))
  let b79 : Prop := ((p38) ∧ (¬p39) ∨ ¬(p38) ∧ (¬p40))
  let b80 : Prop := ((¬p16) ∧ (b79))
  let b81 : Prop := ((p36) ∧ (b78) ∨ ¬(p36) ∧ (b80))
  let b82 : Prop := ((p9) ∧ (b76) ∨ ¬(p9) ∧ (b81))
  let b83 : Prop := ((p8) ∧ (b82))
  let b84 : Prop := ((b83) ∨ (b50))
  let b85 : Prop := ((p34) ∧ (b84))
  let b86 : Prop := ((¬p42) ∨ (p43))
  let b87 : Prop := ((p41) ∧ (b86))
  let b88 : Prop := ((p28) ∧ (p44))
  let b89 : Prop := ((¬p16) ∧ (¬p38))
  let b90 : Prop := ((¬p10) ∧ (b89))
  let b91 : Prop := ((¬p9) ∧ (b90))
  let b92 : Prop := ((p8) ∧ (b91))
  let b93 : Prop := ((¬p46) ∧ (¬p47))
  let b94 : Prop := ((¬p45) ∧ (b93))
  let b95 : Prop := ((¬p6) ∧ (b94))
  let b96 : Prop := ((p4) ∧ (b95))
  let b97 : Prop := ((b92) ∨ (b96))
  let b98 : Prop := ((p34) ∧ (b97))
  let b99 : Prop := ((b88) ∨ (b98))
  let b100 : Prop := ((b87) ∨ (b99))
  let b101 : Prop := ((b85) ∨ (b100))
  let b102 : Prop := ((b74) ∨ (b101))
  let b103 : Prop := ((b73) ∨ (b102))
  let b104 : Prop := ((b71) ∨ (b103))
  let b105 : Prop := ((p27) ∨ (b104))
  let b106 : Prop := ((p3) ∧ (¬b69) ∨ ¬(p3) ∧ (b105))
  let b107 : Prop := ((¬b48) ∨ (b106))
  simp only [ite_prop_iff_or]
  change b107
  apply Classical.byContradiction
  intro bad
  have c1 : b48 → p1 → False := gateRule0 p1 p2
  have c2 : b48 → p2 → False := gateRule1 p1 p2
  have c4 : b49 → ¬p5 → False := gateRule2 p5 p6
  have c8 : b50 → ¬b49 → False := gateRule3 p4 b49
  have c34 : b58 → ¬p8 → False := gateRule4 p8 b57
  have c38 : b59 → ¬b58 → False := gateRule3 p7 b58
  have c64 : b67 → ¬p19 → False := gateRule4 p19 b66
  have c69 : b68 → ¬b59 → ¬b67 → False := gateRule5 b59 b67
  have c72 : b69 → ¬b50 → ¬b68 → False := gateRule5 b50 b68
  have c88 : ¬b74 → ¬p1 → ¬p32 → False := gateRule6 p1 p32
  have c173 : ¬b102 → b74 → False := gateRule7 b74 b101
  have c177 : ¬b103 → b102 → False := gateRule8 b73 b102
  have c180 : ¬b104 → b103 → False := gateRule8 b71 b103
  have c183 : ¬b105 → b104 → False := gateRule8 p27 b104
  have c185 : p3 → ¬b69 → ¬b106 → False := gateRule9 p3 b69 b105
  have c187 : ¬p3 → b105 → ¬b106 → False := gateRule10 p3 b69 b105
  have c189 : ¬b107 → ¬b48 → False := gateRule11 b48 b106
  have c190 : ¬b107 → b106 → False := gateRule12 b48 b106
  have c192 : b107 → False := bad
  have c194 : p32 → ¬p2 → False := ar9_0_194 k r0 r1 r2 r3 dom
  have c195 : ¬p1 → p19 → False := ar9_0_195 k r0 r1 r2 r3 dom
  have c196 : ¬p1 → p8 → False := ar9_0_196 k r0 r1 r2 r3 dom
  have c197 : ¬p1 → p5 → False := ar9_0_197 k r0 r1 r2 r3 dom
  have c198 : ¬b48 → False := by
    intro h0
    have w0 : ¬b107 := fun hh => c192 hh
    exact c189 w0 h0
  have c199 : b106 → False := by
    intro h0
    have w0 : ¬b107 := fun hh => c192 hh
    exact c190 w0 h0
  have c200 : p1 → False := by
    intro h0
    have w0 : b48 := Classical.byContradiction (fun hh => c198 hh)
    exact c1 w0 h0
  have c201 : p2 → False := by
    intro h0
    have w0 : b48 := Classical.byContradiction (fun hh => c198 hh)
    exact c2 w0 h0
  have c203 : p32 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c201 hh
    exact c194 h0 w0
  have c205 : ¬b74 → False := by
    intro h0
    have w0 : ¬p32 := fun hh => c203 hh
    have w1 : ¬p1 := fun hh => c200 hh
    exact c88 h0 w1 w0
  have c206 : ¬b102 → False := by
    intro h0
    have w0 : b74 := Classical.byContradiction (fun hh => c205 hh)
    exact c173 h0 w0
  have c207 : ¬b103 → False := by
    intro h0
    have w0 : b102 := Classical.byContradiction (fun hh => c206 hh)
    exact c177 h0 w0
  have c208 : ¬b104 → False := by
    intro h0
    have w0 : b103 := Classical.byContradiction (fun hh => c207 hh)
    exact c180 h0 w0
  have c209 : ¬b105 → False := by
    intro h0
    have w0 : b104 := Classical.byContradiction (fun hh => c208 hh)
    exact c183 h0 w0
  have c210 : ¬p3 → False := by
    intro h0
    have w0 : b105 := Classical.byContradiction (fun hh => c209 hh)
    have w1 : ¬b106 := fun hh => c199 hh
    exact c187 h0 w0 w1
  have c211 : ¬b69 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c210 hh)
    have w1 : ¬b106 := fun hh => c199 hh
    exact c185 w0 h0 w1
  have c212 : p19 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c200 hh
    exact c195 w0 h0
  have c213 : b67 → False := by
    intro h0
    have w0 : ¬p19 := fun hh => c212 hh
    exact c64 h0 w0
  have c214 : p8 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c200 hh
    exact c196 w0 h0
  have c215 : b58 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c214 hh
    exact c34 h0 w0
  have c218 : b59 → False := by
    intro h0
    have w0 : ¬b58 := fun hh => c215 hh
    exact c38 h0 w0
  have c219 : b68 → False := by
    intro h0
    have w0 : ¬b59 := fun hh => c218 hh
    have w1 : ¬b67 := fun hh => c213 hh
    exact c69 h0 w0 w1
  have c220 : ¬b50 → False := by
    intro h0
    have w0 : ¬b68 := fun hh => c219 hh
    have w1 : b69 := Classical.byContradiction (fun hh => c211 hh)
    exact c72 w1 h0 w0
  have c222 : ¬b49 → False := by
    intro h0
    have w0 : b50 := Classical.byContradiction (fun hh => c220 hh)
    exact c8 w0 h0
  have c224 : ¬p5 → False := by
    intro h0
    have w0 : b49 := Classical.byContradiction (fun hh => c222 hh)
    exact c4 w0 h0
  have c226 : False := by
    have w0 : ¬p1 := fun hh => c200 hh
    have w1 : p5 := Classical.byContradiction (fun hh => c224 hh)
    exact c197 w0 w1
  exact c226

private theorem ar9_1_398 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar9_1_399 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → ¬((r0 + (-1 * r1)) ≤ -1) → ¬((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_1_400 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar9_1_401 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r3)) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_1_402 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_1_404 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar9_1_406 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → (r1 ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_1_407 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ -3) → (r1 ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_1_408 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ((k + (2 * r2) + (-1 * r3)) ≤ 3) → False := by omega
private theorem ar9_1_412 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ¬((r3 + (-1 * k)) ≤ -1) → (r2 ≤ 1) → False := by omega
private theorem ar9_1_413 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → False := by omega
private theorem ar9_1_415 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar9_1_416 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ -3) → (r2 ≤ 1) → False := by omega
theorem u9_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ -1)) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ -1) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -1))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r2) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∧ (¬((r2 + r1) ≥ 0))) else ((((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r2 + r1) ≥ -2) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r1 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0)))))) := by
  classical
  let p1 : Prop := (r2 ≤ 1)
  let p2 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p3 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p4 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p5 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p6 : Prop := ((k + r0 + (-1 * r3)) ≤ 0)
  let p7 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ 0)
  let p8 : Prop := ((r0 + r1 + (-1 * k)) ≤ -1)
  let p9 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p10 : Prop := (r1 ≤ 2)
  let p11 : Prop := ((r0 + (-1 * k) + r3) ≤ 1)
  let p12 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1)
  let p13 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p14 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p15 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p16 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p17 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p18 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p19 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p20 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p21 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p22 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p23 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p24 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p25 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p26 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p27 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p28 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p29 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p30 : Prop := (r1 ≤ 0)
  let p31 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p32 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p33 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 1)
  let p34 : Prop := ((r0 + r2 + (-1 * k)) ≤ 0)
  let p35 : Prop := (r2 ≤ 3)
  let p36 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p37 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p38 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p39 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p40 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p41 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ -1)
  let p42 : Prop := (r0 ≤ 0)
  let p43 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p44 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p45 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p46 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p47 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p48 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p49 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p50 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ -1)
  let p51 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p52 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p53 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p54 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p55 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p56 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p57 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p58 : Prop := ((k + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p59 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p60 : Prop := ((r2 + r1) ≥ 0)
  let p61 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p62 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 2)
  let p63 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p64 : Prop := ((r2 + r1) ≥ -2)
  let p65 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p66 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p67 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p68 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p69 : Prop := (r1 ≤ 1)
  let p70 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p71 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p72 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p73 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p74 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p75 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p76 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p77 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p78 : Prop := (r2 ≤ 2)
  let p79 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p80 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p81 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p82 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p83 : Prop := ((r1 + r2) ≥ 0)
  let p84 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p85 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p86 : Prop := ((r1 + r2) ≥ -2)
  let p87 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p88 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let b89 : Prop := ((p5) ∧ (¬p6))
  let b90 : Prop := ((p4) ∧ (b89))
  let b91 : Prop := ((p8) ∧ (¬p9))
  let b92 : Prop := ((p5) ∧ (b91))
  let b93 : Prop := ((p10) ∧ (¬p11) ∨ ¬(p10) ∧ (¬p12))
  let b94 : Prop := ((¬p9) ∧ (b93))
  let b95 : Prop := ((p7) ∧ (b92) ∨ ¬(p7) ∧ (b94))
  let b96 : Prop := ((p3) ∧ (b90) ∨ ¬(p3) ∧ (b95))
  let b97 : Prop := ((p2) ∧ (b96))
  let b98 : Prop := ((p14) ∧ (¬p15))
  let b99 : Prop := ((p13) ∧ (b98))
  let b100 : Prop := ((b97) ∨ (b99))
  let b101 : Prop := ((¬p20) ∨ (¬p21))
  let b102 : Prop := ((p18) ∧ (¬p19) ∨ ¬(p18) ∧ (b101))
  let b103 : Prop := ((¬p24) ∨ (¬p25))
  let b104 : Prop := ((p22) ∧ (¬p23) ∨ ¬(p22) ∧ (b103))
  let b105 : Prop := ((p17) ∧ (b102) ∨ ¬(p17) ∧ (b104))
  let b106 : Prop := ((p16) ∧ (b105))
  let b107 : Prop := ((¬p28) ∧ (¬p29))
  let b108 : Prop := ((p27) ∧ (b107))
  let b109 : Prop := ((p26) ∧ (b108))
  let b110 : Prop := ((b106) ∨ (b109))
  let b111 : Prop := ((p1) ∧ (b100) ∨ ¬(p1) ∧ (b110))
  let b112 : Prop := ((p32) ∧ (b89))
  let b113 : Prop := ((p34) ∧ (¬p9))
  let b114 : Prop := ((p5) ∧ (b113))
  let b115 : Prop := ((p35) ∧ (¬p11) ∨ ¬(p35) ∧ (¬p36))
  let b116 : Prop := ((¬p9) ∧ (b115))
  let b117 : Prop := ((p33) ∧ (b114) ∨ ¬(p33) ∧ (b116))
  let b118 : Prop := ((p31) ∧ (b112) ∨ ¬(p31) ∧ (b117))
  let b119 : Prop := ((p2) ∧ (b118))
  let b120 : Prop := ((p37) ∧ (¬p38))
  let b121 : Prop := ((p13) ∧ (b120))
  let b122 : Prop := ((b119) ∨ (b121))
  let b123 : Prop := ((¬p39) ∧ (¬p40))
  let b124 : Prop := ((p21) ∧ (b123))
  let b125 : Prop := ((p30) ∧ (b122) ∨ ¬(p30) ∧ (b124))
  let b126 : Prop := ((p16) ∧ (p41))
  let b127 : Prop := ((p43) ∧ (¬p44))
  let b128 : Prop := ((p13) ∧ (b127))
  let b129 : Prop := ((p16) ∧ (b128))
  let b130 : Prop := ((¬p46) ∧ (¬p1))
  let b131 : Prop := ((p45) ∧ (b130))
  let b132 : Prop := ((p13) ∧ (b131))
  let b133 : Prop := ((p27) ∧ (b132))
  let b134 : Prop := ((¬p5) ∨ (¬p52))
  let b135 : Prop := ((¬p51) ∨ (b134))
  let b136 : Prop := ((p49) ∧ (p50) ∨ ¬(p49) ∧ (b135))
  let b137 : Prop := ((p48) ∧ (b136))
  let b138 : Prop := ((p54) ∧ (¬p5) ∨ ¬(p54) ∧ (¬p55))
  let b139 : Prop := ((¬p53) ∧ (b138))
  let b140 : Prop := ((p47) ∧ (b137) ∨ ¬(p47) ∧ (b139))
  let b141 : Prop := ((p2) ∧ (b140))
  let b142 : Prop := ((p16) ∧ (b141))
  let b143 : Prop := ((¬p59) ∧ (¬p60))
  let b144 : Prop := ((p5) ∧ (b143))
  let b145 : Prop := ((p61) ∧ (¬p62))
  let b146 : Prop := ((p58) ∧ (b144) ∨ ¬(p58) ∧ (b145))
  let b147 : Prop := ((p65) ∧ (¬p66))
  let b148 : Prop := ((p64) ∧ (b147))
  let b149 : Prop := ((p63) ∧ (b148))
  let b150 : Prop := ((p57) ∧ (b146) ∨ ¬(p57) ∧ (b149))
  let b151 : Prop := ((¬p67) ∧ (¬p68))
  let b152 : Prop := ((p56) ∧ (b150) ∨ ¬(p56) ∧ (b151))
  let b153 : Prop := ((p2) ∧ (b152))
  let b154 : Prop := ((p27) ∧ (b153))
  let b155 : Prop := ((b142) ∨ (b154))
  let b156 : Prop := ((b133) ∨ (b155))
  let b157 : Prop := ((b129) ∨ (b156))
  let b158 : Prop := ((p42) ∧ (b157))
  let b159 : Prop := ((p69) ∧ (¬p30))
  let b160 : Prop := ((¬p4) ∧ (¬p9))
  let b161 : Prop := ((p3) ∧ (b159) ∨ ¬(p3) ∧ (b160))
  let b162 : Prop := ((p2) ∧ (b161))
  let b163 : Prop := ((p70) ∧ (¬p71))
  let b164 : Prop := ((¬p72) ∧ (¬p42))
  let b165 : Prop := ((p15) ∧ (b163) ∨ ¬(p15) ∧ (b164))
  let b166 : Prop := ((p13) ∧ (b165))
  let b167 : Prop := ((b162) ∨ (b166))
  let b168 : Prop := ((p1) ∧ (b167))
  let b169 : Prop := ((¬p48) ∧ (¬p71))
  let b170 : Prop := ((¬p47) ∧ (b169))
  let b171 : Prop := ((p2) ∧ (b170))
  let b172 : Prop := ((p44) ∧ (p73) ∨ ¬(p44) ∧ (¬p74))
  let b173 : Prop := ((p13) ∧ (b172))
  let b174 : Prop := ((b171) ∨ (b173))
  let b175 : Prop := ((¬p18) ∨ (¬p77))
  let b176 : Prop := ((p75) ∧ (¬p76) ∨ ¬(p75) ∧ (b175))
  let b177 : Prop := ((p42) ∧ (b174) ∨ ¬(p42) ∧ (b176))
  let b178 : Prop := ((p78) ∧ (¬p1))
  let b179 : Prop := ((¬p32) ∧ (¬p9))
  let b180 : Prop := ((p31) ∧ (b178) ∨ ¬(p31) ∧ (b179))
  let b181 : Prop := ((p2) ∧ (b180))
  let b182 : Prop := ((p79) ∧ (¬p80))
  let b183 : Prop := ((¬p81) ∧ (¬p42))
  let b184 : Prop := ((p38) ∧ (b182) ∨ ¬(p38) ∧ (b183))
  let b185 : Prop := ((p13) ∧ (b184))
  let b186 : Prop := ((b181) ∨ (b185))
  let b187 : Prop := ((p30) ∧ (b186))
  let b188 : Prop := ((¬p51) ∧ (¬p83))
  let b189 : Prop := ((p5) ∧ (b188))
  let b190 : Prop := ((p84) ∧ (¬p85))
  let b191 : Prop := ((p82) ∧ (b189) ∨ ¬(p82) ∧ (b190))
  let b192 : Prop := ((p54) ∧ (¬p87))
  let b193 : Prop := ((p86) ∧ (b192))
  let b194 : Prop := ((p63) ∧ (b193))
  let b195 : Prop := ((p57) ∧ (b191) ∨ ¬(p57) ∧ (b194))
  let b196 : Prop := ((¬p88) ∧ (¬p53))
  let b197 : Prop := ((p47) ∧ (b195) ∨ ¬(p47) ∧ (b196))
  let b198 : Prop := ((p2) ∧ (b197))
  let b199 : Prop := ((¬p44) ∧ (¬p30))
  let b200 : Prop := ((p43) ∧ (b199))
  let b201 : Prop := ((p13) ∧ (b200))
  let b202 : Prop := ((b198) ∨ (b201))
  let b203 : Prop := ((p42) ∧ (b202))
  let b204 : Prop := ((b187) ∨ (b203))
  let b205 : Prop := ((b177) ∨ (b204))
  let b206 : Prop := ((b168) ∨ (b205))
  let b207 : Prop := ((b158) ∨ (b206))
  let b208 : Prop := ((¬b123) ∨ (b207))
  let b209 : Prop := ((b126) ∨ (b208))
  let b210 : Prop := ((b125) ∨ (b209))
  let b211 : Prop := ((b111) ∨ (b210))
  simp only [ite_prop_iff_or]
  change b211
  apply Classical.byContradiction
  intro bad
  have c47 : ¬b103 → ¬p24 → False := gateRule13 p24 p25
  have c52 : ¬p22 → b103 → ¬b104 → False := gateRule10 p22 p23 b103
  have c56 : ¬p17 → b104 → ¬b105 → False := gateRule14 p17 b102 b104
  have c60 : ¬b106 → p16 → b105 → False := gateRule15 p16 b105
  have c70 : ¬b110 → b106 → False := gateRule7 b106 b109
  have c75 : ¬p1 → b110 → ¬b111 → False := gateRule14 p1 b100 b110
  have c113 : b123 → p39 → False := gateRule0 p39 p40
  have c114 : b123 → p40 → False := gateRule1 p39 p40
  have c118 : ¬b124 → p21 → b123 → False := gateRule15 p21 b123
  have c121 : ¬p30 → b124 → ¬b125 → False := gateRule14 p30 b122 b124
  have c269 : p44 → p73 → ¬b172 → False := gateRule16 p44 p73 p74
  have c271 : ¬p44 → ¬p74 → ¬b172 → False := gateRule17 p44 p73 p74
  have c275 : ¬b173 → p13 → b172 → False := gateRule15 p13 b172
  have c277 : ¬b174 → b173 → False := gateRule8 b171 b173
  have c282 : p75 → ¬p76 → ¬b176 → False := gateRule9 p75 p76 b175
  have c286 : p42 → b174 → ¬b177 → False := gateRule18 p42 b174 b176
  have c288 : ¬p42 → b176 → ¬b177 → False := gateRule14 p42 b174 b176
  have c376 : ¬b205 → b177 → False := gateRule7 b177 b204
  have c380 : ¬b206 → b205 → False := gateRule8 b168 b205
  have c383 : ¬b207 → b206 → False := gateRule8 b158 b206
  have c385 : ¬b208 → ¬b123 → False := gateRule11 b123 b207
  have c386 : ¬b208 → b207 → False := gateRule12 b123 b207
  have c389 : ¬b209 → b208 → False := gateRule8 b126 b208
  have c391 : ¬b210 → b125 → False := gateRule7 b125 b209
  have c392 : ¬b210 → b209 → False := gateRule8 b125 b209
  have c394 : ¬b211 → b111 → False := gateRule7 b111 b210
  have c395 : ¬b211 → b210 → False := gateRule8 b111 b210
  have c397 : b211 → False := bad
  have c398 : ¬p75 → False := ar9_1_398 k r0 r1 r2 r3 dom
  have c399 : ¬p40 → p76 → ¬p21 → ¬p16 → False := ar9_1_399 k r0 r1 r2 r3 dom
  have c400 : ¬p39 → p24 → False := ar9_1_400 k r0 r1 r2 r3 dom
  have c401 : p22 → ¬p39 → False := ar9_1_401 k r0 r1 r2 r3 dom
  have c402 : p17 → ¬p39 → False := ar9_1_402 k r0 r1 r2 r3 dom
  have c404 : p30 → ¬p42 → False := ar9_1_404 k r0 r1 r2 r3 dom
  have c406 : ¬p1 → p30 → ¬p16 → False := ar9_1_406 k r0 r1 r2 r3 dom
  have c407 : ¬p40 → ¬p73 → p30 → ¬p16 → False := ar9_1_407 k r0 r1 r2 r3 dom
  have c408 : ¬p40 → p74 → False := ar9_1_408 k r0 r1 r2 r3 dom
  have c412 : ¬p40 → ¬p13 → p1 → False := ar9_1_412 k r0 r1 r2 r3 dom
  have c413 : ¬p30 → ¬p21 → p42 → False := ar9_1_413 k r0 r1 r2 r3 dom
  have c415 : p1 → ¬p42 → False := ar9_1_415 k r0 r1 r2 r3 dom
  have c416 : ¬p40 → ¬p73 → p1 → False := ar9_1_416 k r0 r1 r2 r3 dom
  have c417 : b111 → False := by
    intro h0
    have w0 : ¬b211 := fun hh => c397 hh
    exact c394 w0 h0
  have c418 : b210 → False := by
    intro h0
    have w0 : ¬b211 := fun hh => c397 hh
    exact c395 w0 h0
  have c419 : b125 → False := by
    intro h0
    have w0 : ¬b210 := fun hh => c418 hh
    exact c391 w0 h0
  have c420 : b209 → False := by
    intro h0
    have w0 : ¬b210 := fun hh => c418 hh
    exact c392 w0 h0
  have c422 : b208 → False := by
    intro h0
    have w0 : ¬b209 := fun hh => c420 hh
    exact c389 w0 h0
  have c423 : ¬b123 → False := by
    intro h0
    have w0 : ¬b208 := fun hh => c422 hh
    exact c385 w0 h0
  have c424 : b207 → False := by
    intro h0
    have w0 : ¬b208 := fun hh => c422 hh
    exact c386 w0 h0
  have c425 : p39 → False := by
    intro h0
    have w0 : b123 := Classical.byContradiction (fun hh => c423 hh)
    exact c113 w0 h0
  have c426 : p40 → False := by
    intro h0
    have w0 : b123 := Classical.byContradiction (fun hh => c423 hh)
    exact c114 w0 h0
  have c428 : b206 → False := by
    intro h0
    have w0 : ¬b207 := fun hh => c424 hh
    exact c383 w0 h0
  have c430 : b205 → False := by
    intro h0
    have w0 : ¬b206 := fun hh => c428 hh
    exact c380 w0 h0
  have c431 : b177 → False := by
    intro h0
    have w0 : ¬b205 := fun hh => c430 hh
    exact c376 w0 h0
  have c435 : p76 → ¬p21 → ¬p16 → False := by
    intro h0 h1 h2
    have w0 : ¬p40 := fun hh => c426 hh
    exact c399 w0 h0 h1 h2
  have c436 : p24 → False := by
    intro h0
    have w0 : ¬p39 := fun hh => c425 hh
    exact c400 w0 h0
  have c437 : ¬b103 → False := by
    intro h0
    have w0 : ¬p24 := fun hh => c436 hh
    exact c47 h0 w0
  have c438 : p22 → False := by
    intro h0
    have w0 : ¬p39 := fun hh => c425 hh
    exact c401 h0 w0
  have c439 : ¬b104 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c438 hh
    have w1 : b103 := Classical.byContradiction (fun hh => c437 hh)
    exact c52 w0 w1 h0
  have c440 : p17 → False := by
    intro h0
    have w0 : ¬p39 := fun hh => c425 hh
    exact c402 h0 w0
  have c441 : ¬b105 → False := by
    intro h0
    have w0 : ¬p17 := fun hh => c440 hh
    have w1 : b104 := Classical.byContradiction (fun hh => c439 hh)
    exact c56 w0 w1 h0
  have c442 : ¬p73 → p30 → ¬p16 → False := by
    intro h0 h1 h2
    have w0 : ¬p40 := fun hh => c426 hh
    exact c407 w0 h0 h1 h2
  have c443 : p74 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c426 hh
    exact c408 w0 h0
  have c444 : ¬p13 → p1 → False := by
    intro h0 h1
    have w0 : ¬p40 := fun hh => c426 hh
    exact c412 w0 h0 h1
  have c446 : ¬p73 → p1 → False := by
    intro h0 h1
    have w0 : ¬p40 := fun hh => c426 hh
    exact c416 w0 h0 h1
  have c447 : ¬p42 → False := by
    intro h0
    have w0 : ¬b177 := fun hh => c431 hh
    have w1 : p75 := Classical.byContradiction (fun hh => c398 hh)
    have w2 : ¬b125 := fun hh => c419 hh
    have w3 : ¬b111 := fun hh => c417 hh
    have w4 : b123 := Classical.byContradiction (fun hh => c423 hh)
    have w5 : b105 := Classical.byContradiction (fun hh => c441 hh)
    have w6 : ¬b176 := fun hh => c288 h0 hh w0
    have w7 : ¬p30 := fun hh => c404 hh h0
    have w8 : ¬p1 := fun hh => c415 hh h0
    have w9 : p76 := Classical.byContradiction (fun hh => c282 w1 hh w6)
    have w10 : ¬b124 := fun hh => c121 w7 hh w2
    have w11 : ¬b110 := fun hh => c75 w8 hh w3
    have w12 : ¬p21 := fun hh => c118 w10 hh w4
    have w13 : ¬b106 := fun hh => c70 w11 hh
    have w14 : p16 := Classical.byContradiction (fun hh => c435 w9 w12 hh)
    exact c60 w13 w14 w5
  have c450 : b174 → False := by
    intro h0
    have w0 : p42 := Classical.byContradiction (fun hh => c447 hh)
    have w1 : ¬b177 := fun hh => c431 hh
    exact c286 w0 h0 w1
  have c456 : b173 → False := by
    intro h0
    have w0 : ¬b174 := fun hh => c450 hh
    exact c277 w0 h0
  have c463 : ¬p30 → False := by
    intro h0
    have w0 : ¬b125 := fun hh => c419 hh
    have w1 : p42 := Classical.byContradiction (fun hh => c447 hh)
    have w2 : b123 := Classical.byContradiction (fun hh => c423 hh)
    have w3 : ¬b124 := fun hh => c121 h0 hh w0
    have w4 : p21 := Classical.byContradiction (fun hh => c413 h0 hh w1)
    exact c118 w3 w4 w2
  have c474 : ¬p73 → False := by
    intro h0
    have w0 : p30 := Classical.byContradiction (fun hh => c463 hh)
    have w1 : ¬b111 := fun hh => c417 hh
    have w2 : b105 := Classical.byContradiction (fun hh => c441 hh)
    have w3 : ¬p1 := fun hh => c446 h0 hh
    have w4 : p16 := Classical.byContradiction (fun hh => c442 h0 w0 hh)
    have w5 : ¬b110 := fun hh => c75 w3 hh w1
    have w6 : b106 := Classical.byContradiction (fun hh => c60 hh w4 w2)
    exact c70 w5 w6
  have c475 : ¬b172 → False := by
    intro h0
    have w0 : ¬p74 := fun hh => c443 hh
    have w1 : p73 := Classical.byContradiction (fun hh => c474 hh)
    have w2 : p44 := Classical.byContradiction (fun hh => c271 hh w0 h0)
    exact c269 w2 w1 h0
  have c476 : p13 → False := by
    intro h0
    have w0 : b172 := Classical.byContradiction (fun hh => c475 hh)
    have w1 : ¬b173 := fun hh => c456 hh
    exact c275 w1 h0 w0
  have c483 : p1 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c476 hh
    exact c444 w0 h0
  have c487 : b110 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c483 hh
    have w1 : ¬b111 := fun hh => c417 hh
    exact c75 w0 h0 w1
  have c488 : ¬p16 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c483 hh
    have w1 : p30 := Classical.byContradiction (fun hh => c463 hh)
    exact c406 w0 w1 h0
  have c489 : b106 → False := by
    intro h0
    have w0 : ¬b110 := fun hh => c487 hh
    exact c70 w0 h0
  have c491 : False := by
    have w0 : ¬b106 := fun hh => c489 hh
    have w1 : p16 := Classical.byContradiction (fun hh => c488 hh)
    have w2 : b105 := Classical.byContradiction (fun hh => c441 hh)
    exact c60 w0 w1 w2
  exact c491

private theorem ar9_2_233 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * r2)) ≤ 0) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar9_2_234 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_2_235 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r2)) ≤ 0) → ¬((r2 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_2_236 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≤ 0) → (r0 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar9_2_237 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_2_238 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_2_241 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → False := by omega
theorem u9_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 2) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 2)) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0)))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) then (((3 * r0) + r1 + (-1 * r2)) ≤ -2) else (((r0 + (-1 * r1) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r2)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0) then (¬(((2 * r3) + r1 + (-3 * r2)) ≤ -1)) else (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1))))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∧ (¬((r1 + (-1 * r3)) ≥ -2)) ∧ (¬(r1 ≤ 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0)))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p2 : Prop := (r0 ≤ 0)
  let p3 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := (r2 ≤ 1)
  let p5 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p7 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p8 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p9 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p10 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p11 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p12 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p13 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p14 : Prop := (r1 ≤ 0)
  let p15 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p16 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p17 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p18 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p19 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p20 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p21 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p22 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p23 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p24 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p25 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p26 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p27 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 2)
  let p28 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p29 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p30 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p31 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ -2)
  let p32 : Prop := ((r0 + (-1 * r1) + r3) ≤ 1)
  let p33 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2)
  let p34 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p35 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p36 : Prop := (r3 ≤ 1)
  let p37 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p38 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p39 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ -1)
  let p40 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p41 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p42 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0)
  let p43 : Prop := (((2 * r2) + (-1 * k)) ≤ 1)
  let p44 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ 0)
  let p45 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p46 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p47 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -2)
  let p48 : Prop := (((2 * r1) + r2) ≤ 1)
  let p49 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p50 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p51 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p52 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p53 : Prop := (((2 * r3) + r1 + (-3 * r2)) ≤ -1)
  let p54 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p55 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let p56 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p57 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p58 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p59 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p60 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let b61 : Prop := ((¬p5) ∨ (¬p6))
  let b62 : Prop := ((p4) ∨ (b61))
  let b63 : Prop := ((p3) ∧ (b62))
  let b64 : Prop := ((¬p11) ∨ (¬p12))
  let b65 : Prop := ((p10) ∨ (b64))
  let b66 : Prop := ((p9) ∨ (b65))
  let b67 : Prop := ((p8) ∧ (b66))
  let b68 : Prop := ((p7) ∧ (b67))
  let b69 : Prop := ((¬p16) ∨ (p17))
  let b70 : Prop := ((¬p15) ∨ (b69))
  let b71 : Prop := ((p14) ∨ (b70))
  let b72 : Prop := ((p13) ∧ (b71))
  let b73 : Prop := ((b68) ∨ (b72))
  let b74 : Prop := ((b63) ∨ (b73))
  let b75 : Prop := ((¬p18) ∨ (p19))
  let b76 : Prop := ((p3) ∧ (b75))
  let b77 : Prop := ((¬p20) ∨ (p21))
  let b78 : Prop := ((p7) ∧ (b77))
  let b79 : Prop := ((b76) ∨ (b78))
  let b80 : Prop := ((p2) ∧ (b74) ∨ ¬(p2) ∧ (b79))
  let b81 : Prop := ((¬p18) ∧ (¬p22))
  let b82 : Prop := ((p23) ∧ (¬p24))
  let b83 : Prop := ((p3) ∧ (b82))
  let b84 : Prop := ((¬p27) ∧ (¬p28))
  let b85 : Prop := ((¬p26) ∧ (b84))
  let b86 : Prop := ((p25) ∧ (b85))
  let b87 : Prop := ((p7) ∧ (b86))
  let b88 : Prop := ((b83) ∨ (b87))
  let b89 : Prop := ((p32) ∧ (p33))
  let b90 : Prop := ((p30) ∧ (p31) ∨ ¬(p30) ∧ (b89))
  let b91 : Prop := ((p20) ∧ (b90) ∨ ¬(p20) ∧ (¬p34))
  let b92 : Prop := ((p7) ∧ (b91))
  let b93 : Prop := ((p29) ∧ (b92))
  let b94 : Prop := ((¬p18) ∧ (¬p35))
  let b95 : Prop := ((p3) ∧ (b94))
  let b96 : Prop := ((p29) ∧ (b95))
  let b97 : Prop := ((b93) ∨ (b96))
  let b98 : Prop := ((p14) ∧ (b88) ∨ ¬(p14) ∧ (b97))
  let b99 : Prop := ((¬p40) ∧ (¬p41))
  let b100 : Prop := ((¬p39) ∧ (b99))
  let b101 : Prop := ((¬p39) ∧ (¬p45))
  let b102 : Prop := ((p44) ∧ (b101))
  let b103 : Prop := ((p43) ∧ (b102))
  let b104 : Prop := ((p42) ∨ (b103))
  let b105 : Prop := ((p38) ∧ (b100) ∨ ¬(p38) ∧ (b104))
  let b106 : Prop := ((¬p44) ∧ (¬p2))
  let b107 : Prop := ((p37) ∧ (b105) ∨ ¬(p37) ∧ (b106))
  let b108 : Prop := ((p49) ∧ (¬p50))
  let b109 : Prop := ((p47) ∧ (¬p48) ∨ ¬(p47) ∧ (b108))
  let b110 : Prop := ((p46) ∧ (b109))
  let b111 : Prop := ((p54) ∧ (¬p55))
  let b112 : Prop := ((p52) ∧ (¬p53) ∨ ¬(p52) ∧ (b111))
  let b113 : Prop := ((p51) ∧ (b112))
  let b114 : Prop := ((b110) ∨ (b113))
  let b115 : Prop := ((p36) ∧ (b107) ∨ ¬(p36) ∧ (b114))
  let b116 : Prop := ((p56) ∧ (¬p5))
  let b117 : Prop := ((p3) ∧ (b116))
  let b118 : Prop := ((¬p58) ∧ (¬p14))
  let b119 : Prop := ((¬p15) ∧ (b118))
  let b120 : Prop := ((p57) ∧ (b119))
  let b121 : Prop := ((p13) ∧ (b120))
  let b122 : Prop := ((¬p60) ∧ (¬p9))
  let b123 : Prop := ((¬p11) ∧ (b122))
  let b124 : Prop := ((p59) ∧ (b123))
  let b125 : Prop := ((p8) ∧ (b124))
  let b126 : Prop := ((p7) ∧ (b125))
  let b127 : Prop := ((b121) ∨ (b126))
  let b128 : Prop := ((b117) ∨ (b127))
  let b129 : Prop := ((p2) ∧ (b128))
  let b130 : Prop := ((b115) ∨ (b129))
  let b131 : Prop := ((b98) ∨ (b130))
  let b132 : Prop := ((¬b81) ∨ (b131))
  let b133 : Prop := ((b80) ∨ (b132))
  let b134 : Prop := ((p1) ∨ (b133))
  simp only [ite_prop_iff_or]
  change b134
  apply Classical.byContradiction
  intro bad
  have c2 : ¬b61 → ¬p6 → False := gateRule19 p5 p6
  have c5 : ¬b62 → b61 → False := gateRule8 p4 b61
  have c9 : ¬b63 → p3 → b62 → False := gateRule15 p3 b62
  have c11 : ¬b64 → ¬p12 → False := gateRule19 p11 p12
  have c14 : ¬b65 → b64 → False := gateRule8 p10 b64
  have c17 : ¬b66 → b65 → False := gateRule8 p9 b65
  have c21 : ¬b67 → p8 → b66 → False := gateRule15 p8 b66
  have c24 : ¬b68 → p7 → b67 → False := gateRule15 p7 b67
  have c31 : ¬b71 → p14 → False := gateRule7 p14 b70
  have c36 : ¬b72 → p13 → b71 → False := gateRule15 p13 b71
  have c37 : ¬b73 → b68 → False := gateRule7 b68 b72
  have c38 : ¬b73 → b72 → False := gateRule8 b68 b72
  have c40 : ¬b74 → b63 → False := gateRule7 b63 b73
  have c41 : ¬b74 → b73 → False := gateRule8 b63 b73
  have c43 : ¬b75 → ¬p18 → False := gateRule11 p18 p19
  have c48 : ¬b76 → p3 → b75 → False := gateRule15 p3 b75
  have c49 : ¬b77 → ¬p20 → False := gateRule11 p20 p21
  have c54 : ¬b78 → p7 → b77 → False := gateRule15 p7 b77
  have c55 : ¬b79 → b76 → False := gateRule7 b76 b78
  have c56 : ¬b79 → b78 → False := gateRule8 b76 b78
  have c58 : p2 → b74 → ¬b80 → False := gateRule18 p2 b74 b79
  have c60 : ¬p2 → b79 → ¬b80 → False := gateRule14 p2 b74 b79
  have c62 : b81 → p18 → False := gateRule0 p18 p22
  have c63 : b81 → p22 → False := gateRule1 p18 p22
  have c95 : ¬p20 → ¬p34 → ¬b91 → False := gateRule17 p20 b90 p34
  have c99 : ¬b92 → p7 → b91 → False := gateRule15 p7 b91
  have c102 : ¬b93 → p29 → b92 → False := gateRule15 p29 b92
  have c112 : ¬b97 → b93 → False := gateRule7 b93 b96
  have c117 : ¬p14 → b97 → ¬b98 → False := gateRule14 p14 b88 b97
  have c220 : ¬b131 → b98 → False := gateRule7 b98 b130
  have c223 : ¬b132 → ¬b81 → False := gateRule11 b81 b131
  have c224 : ¬b132 → b131 → False := gateRule12 b81 b131
  have c226 : ¬b133 → b80 → False := gateRule7 b80 b132
  have c227 : ¬b133 → b132 → False := gateRule8 b80 b132
  have c230 : ¬b134 → b133 → False := gateRule8 p1 b133
  have c232 : b134 → False := bad
  have c233 : ¬p7 → ¬p3 → False := ar9_2_233 k r0 r1 r2 r3 dom
  have c234 : ¬p18 → p20 → False := ar9_2_234 k r0 r1 r2 r3 dom
  have c235 : ¬p13 → ¬p8 → False := ar9_2_235 k r0 r1 r2 r3 dom
  have c236 : ¬p14 → p2 → ¬p29 → False := ar9_2_236 k r0 r1 r2 r3 dom
  have c237 : p34 → ¬p22 → False := ar9_2_237 k r0 r1 r2 r3 dom
  have c238 : p12 → ¬p18 → False := ar9_2_238 k r0 r1 r2 r3 dom
  have c241 : ¬p18 → p6 → False := ar9_2_241 k r0 r1 r2 r3 dom
  have c243 : b133 → False := by
    intro h0
    have w0 : ¬b134 := fun hh => c232 hh
    exact c230 w0 h0
  have c244 : b80 → False := by
    intro h0
    have w0 : ¬b133 := fun hh => c243 hh
    exact c226 w0 h0
  have c245 : b132 → False := by
    intro h0
    have w0 : ¬b133 := fun hh => c243 hh
    exact c227 w0 h0
  have c246 : ¬b81 → False := by
    intro h0
    have w0 : ¬b132 := fun hh => c245 hh
    exact c223 w0 h0
  have c247 : b131 → False := by
    intro h0
    have w0 : ¬b132 := fun hh => c245 hh
    exact c224 w0 h0
  have c248 : p18 → False := by
    intro h0
    have w0 : b81 := Classical.byContradiction (fun hh => c246 hh)
    exact c62 w0 h0
  have c249 : p22 → False := by
    intro h0
    have w0 : b81 := Classical.byContradiction (fun hh => c246 hh)
    exact c63 w0 h0
  have c250 : b98 → False := by
    intro h0
    have w0 : ¬b131 := fun hh => c247 hh
    exact c220 w0 h0
  have c252 : ¬b75 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c248 hh
    exact c43 h0 w0
  have c255 : p20 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c248 hh
    exact c234 w0 h0
  have c256 : ¬b77 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c255 hh
    exact c49 h0 w0
  have c257 : p34 → False := by
    intro h0
    have w0 : ¬p22 := fun hh => c249 hh
    exact c237 h0 w0
  have c258 : ¬b91 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c257 hh
    have w1 : ¬p20 := fun hh => c255 hh
    exact c95 w1 w0 h0
  have c259 : p12 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c248 hh
    exact c238 h0 w0
  have c260 : ¬b64 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c259 hh
    exact c11 h0 w0
  have c261 : ¬b65 → False := by
    intro h0
    have w0 : b64 := Classical.byContradiction (fun hh => c260 hh)
    exact c14 h0 w0
  have c262 : ¬b66 → False := by
    intro h0
    have w0 : b65 := Classical.byContradiction (fun hh => c261 hh)
    exact c17 h0 w0
  have c265 : p6 → False := by
    intro h0
    have w0 : ¬p18 := fun hh => c248 hh
    exact c241 w0 h0
  have c266 : ¬b61 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c265 hh
    exact c2 h0 w0
  have c267 : ¬b62 → False := by
    intro h0
    have w0 : b61 := Classical.byContradiction (fun hh => c266 hh)
    exact c5 h0 w0
  have c268 : ¬b79 → False := by
    intro h0
    have w0 : b75 := Classical.byContradiction (fun hh => c252 hh)
    have w1 : b77 := Classical.byContradiction (fun hh => c256 hh)
    have w2 : ¬b76 := fun hh => c55 h0 hh
    have w3 : ¬b78 := fun hh => c56 h0 hh
    have w4 : ¬p3 := fun hh => c48 w2 hh w0
    have w5 : ¬p7 := fun hh => c54 w3 hh w1
    exact c233 w5 w4
  have c269 : ¬p2 → False := by
    intro h0
    have w0 : b79 := Classical.byContradiction (fun hh => c268 hh)
    have w1 : ¬b80 := fun hh => c244 hh
    exact c60 h0 w0 w1
  have c270 : b74 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c269 hh)
    have w1 : ¬b80 := fun hh => c244 hh
    exact c58 w0 h0 w1
  have c273 : b63 → False := by
    intro h0
    have w0 : ¬b74 := fun hh => c270 hh
    exact c40 w0 h0
  have c274 : b73 → False := by
    intro h0
    have w0 : ¬b74 := fun hh => c270 hh
    exact c41 w0 h0
  have c277 : p3 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c273 hh
    have w1 : b62 := Classical.byContradiction (fun hh => c267 hh)
    exact c9 w0 h0 w1
  have c278 : b68 → False := by
    intro h0
    have w0 : ¬b73 := fun hh => c274 hh
    exact c37 w0 h0
  have c279 : b72 → False := by
    intro h0
    have w0 : ¬b73 := fun hh => c274 hh
    exact c38 w0 h0
  have c285 : ¬p7 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c277 hh
    exact c233 h0 w0
  have c286 : b67 → False := by
    intro h0
    have w0 : ¬b68 := fun hh => c278 hh
    have w1 : p7 := Classical.byContradiction (fun hh => c285 hh)
    exact c24 w0 w1 h0
  have c290 : ¬b92 → False := by
    intro h0
    have w0 : p7 := Classical.byContradiction (fun hh => c285 hh)
    have w1 : b91 := Classical.byContradiction (fun hh => c258 hh)
    exact c99 h0 w0 w1
  have c291 : p8 → False := by
    intro h0
    have w0 : ¬b67 := fun hh => c286 hh
    have w1 : b66 := Classical.byContradiction (fun hh => c262 hh)
    exact c21 w0 h0 w1
  have c292 : ¬p13 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c291 hh
    exact c235 h0 w0
  have c293 : b71 → False := by
    intro h0
    have w0 : p13 := Classical.byContradiction (fun hh => c292 hh)
    have w1 : ¬b72 := fun hh => c279 hh
    exact c36 w1 w0 h0
  have c295 : p14 → False := by
    intro h0
    have w0 : ¬b71 := fun hh => c293 hh
    exact c31 w0 h0
  have c297 : b97 → False := by
    intro h0
    have w0 : ¬p14 := fun hh => c295 hh
    have w1 : ¬b98 := fun hh => c250 hh
    exact c117 w0 h0 w1
  have c298 : ¬p29 → False := by
    intro h0
    have w0 : ¬p14 := fun hh => c295 hh
    have w1 : p2 := Classical.byContradiction (fun hh => c269 hh)
    exact c236 w0 w1 h0
  have c301 : b93 → False := by
    intro h0
    have w0 : ¬b97 := fun hh => c297 hh
    exact c112 w0 h0
  have c302 : False := by
    have w0 : p29 := Classical.byContradiction (fun hh => c298 hh)
    have w1 : ¬b93 := fun hh => c301 hh
    have w2 : b92 := Classical.byContradiction (fun hh => c290 hh)
    exact c102 w1 w0 w2
  exact c302

private theorem ar9_3_106 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → False := by omega
theorem u9_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (r0 ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 4) then (((3 * r0) + r1 + (-1 * r2)) ≤ 0) else (((r0 + (-1 * r1) + r3) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9) then (((2 * r0) + r1 + (-1 * r2)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r2)) ≤ 0))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ ((¬(r0 ≤ 1)) ∧ (¬((r0 + (-1 * r1)) ≤ 1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2)))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p2 : Prop := (r0 ≤ 0)
  let p3 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p5 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p6 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p7 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p8 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p9 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p10 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p11 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 4)
  let p12 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ 0)
  let p13 : Prop := ((r0 + (-1 * r1) + r3) ≤ 3)
  let p14 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -1)
  let p15 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p16 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9)
  let p17 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 3)
  let p18 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p19 : Prop := (((2 * r0) + (-1 * r2)) ≤ 0)
  let p20 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p21 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p22 : Prop := (r0 ≤ 1)
  let p23 : Prop := ((r0 + (-1 * r1)) ≤ 1)
  let p24 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p25 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p26 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p27 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p28 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p29 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p30 : Prop := (r2 ≤ 2)
  let p31 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p32 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p33 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p34 : Prop := (r1 ≤ 0)
  let p35 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let b36 : Prop := ((¬p4) ∧ (¬p5))
  let b37 : Prop := ((p3) ∧ (b36))
  let b38 : Prop := ((¬p5) ∨ (¬p8))
  let b39 : Prop := ((p6) ∧ (¬p7) ∨ ¬(p6) ∧ (b38))
  let b40 : Prop := ((p13) ∧ (p14))
  let b41 : Prop := ((p11) ∧ (p12) ∨ ¬(p11) ∧ (b40))
  let b42 : Prop := ((p10) ∧ (b41) ∨ ¬(p10) ∧ (¬p15))
  let b43 : Prop := ((p9) ∧ (b42))
  let b44 : Prop := ((p18) ∧ (p19))
  let b45 : Prop := ((p16) ∧ (p17) ∨ ¬(p16) ∧ (b44))
  let b46 : Prop := ((¬p20) ∧ (¬p21))
  let b47 : Prop := ((¬p24) ∨ (¬p25))
  let b48 : Prop := ((¬p23) ∧ (b47))
  let b49 : Prop := ((¬p22) ∧ (b48))
  let b50 : Prop := ((¬p29) ∧ (¬p30))
  let b51 : Prop := ((¬p28) ∧ (b50))
  let b52 : Prop := ((¬p27) ∧ (b51))
  let b53 : Prop := ((p26) ∧ (b52))
  let b54 : Prop := ((¬p34) ∧ (¬p35))
  let b55 : Prop := ((¬p33) ∧ (b54))
  let b56 : Prop := ((¬p32) ∧ (b55))
  let b57 : Prop := ((p31) ∧ (b56))
  let b58 : Prop := ((b53) ∨ (b57))
  let b59 : Prop := ((p22) ∧ (b58))
  let b60 : Prop := ((b49) ∨ (b59))
  let b61 : Prop := ((¬b46) ∨ (b60))
  let b62 : Prop := ((b45) ∨ (b61))
  let b63 : Prop := ((b43) ∨ (b62))
  let b64 : Prop := ((b39) ∨ (b63))
  let b65 : Prop := ((b37) ∨ (b64))
  let b66 : Prop := ((p2) ∨ (b65))
  let b67 : Prop := ((¬p1) ∨ (b66))
  simp only [ite_prop_iff_or]
  change b67
  apply Classical.byContradiction
  intro bad
  have c35 : b46 → p20 → False := gateRule0 p20 p21
  have c80 : ¬b61 → ¬b46 → False := gateRule11 b46 b60
  have c84 : ¬b62 → b61 → False := gateRule8 b45 b61
  have c87 : ¬b63 → b62 → False := gateRule8 b43 b62
  have c90 : ¬b64 → b63 → False := gateRule8 b39 b63
  have c93 : ¬b65 → b64 → False := gateRule8 b37 b64
  have c96 : ¬b66 → b65 → False := gateRule8 p2 b65
  have c98 : ¬b67 → ¬p1 → False := gateRule11 p1 b66
  have c99 : ¬b67 → b66 → False := gateRule12 p1 b66
  have c101 : b67 → False := bad
  have c106 : ¬p20 → p1 → False := ar9_3_106 k r0 r1 r2 r3 dom
  have c107 : ¬p1 → False := by
    intro h0
    have w0 : ¬b67 := fun hh => c101 hh
    exact c98 w0 h0
  have c108 : b66 → False := by
    intro h0
    have w0 : ¬b67 := fun hh => c101 hh
    exact c99 w0 h0
  have c110 : b65 → False := by
    intro h0
    have w0 : ¬b66 := fun hh => c108 hh
    exact c96 w0 h0
  have c112 : b64 → False := by
    intro h0
    have w0 : ¬b65 := fun hh => c110 hh
    exact c93 w0 h0
  have c114 : b63 → False := by
    intro h0
    have w0 : ¬b64 := fun hh => c112 hh
    exact c90 w0 h0
  have c116 : b62 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c114 hh
    exact c87 w0 h0
  have c118 : b61 → False := by
    intro h0
    have w0 : ¬b62 := fun hh => c116 hh
    exact c84 w0 h0
  have c119 : ¬b46 → False := by
    intro h0
    have w0 : ¬b61 := fun hh => c118 hh
    exact c80 w0 h0
  have c121 : p20 → False := by
    intro h0
    have w0 : b46 := Classical.byContradiction (fun hh => c119 hh)
    exact c35 w0 h0
  have c132 : False := by
    have w0 : ¬p20 := fun hh => c121 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c107 hh)
    exact c106 w0 w1
  exact c132

private theorem ar9_4_146 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_4_147 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_4_148 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r3)) ≤ 0) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_4_149 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r1 ≤ 0) → False := by omega
theorem u9_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (if (r1 ≤ 0) then (¬(if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 0) then (((r0 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) else ((if (r0 ≤ 0) then (((r3 + (-1 * k)) ≤ -1) ∨ ((k + (-1 * r2)) ≤ 0) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0))) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9) then (((2 * r0) + r1 + (-1 * r2)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r2)) ≤ 0))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) then (((3 * r0) + r1 + (-1 * r2)) ≤ -2) else (((r0 + (-1 * r1) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r1) + r2 + (-3 * r3)) ≤ -1)) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p3 : Prop := (r1 ≤ 0)
  let p4 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p5 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p6 : Prop := (r0 ≤ 0)
  let p7 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p8 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p10 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p11 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p12 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p13 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p14 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p15 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p17 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9)
  let p18 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 3)
  let p19 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p20 : Prop := (((2 * r0) + (-1 * r2)) ≤ 0)
  let p21 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p22 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p23 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p24 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p26 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p27 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p28 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p29 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ -2)
  let p30 : Prop := ((r0 + (-1 * r1) + r3) ≤ 1)
  let p31 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2)
  let p32 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p33 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p34 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p35 : Prop := (r1 ≤ 1)
  let p36 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p37 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p38 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p39 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -2)
  let p40 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p41 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p42 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p43 : Prop := (((2 * r1) + r2 + (-3 * r3)) ≤ -1)
  let b44 : Prop := ((¬p1) ∧ (¬p2))
  let b45 : Prop := ((p5) ∧ (¬p6))
  let b46 : Prop := ((p8) ∧ (¬p6))
  let b47 : Prop := ((p9) ∧ (¬p10) ∨ ¬(p9) ∧ (¬p11))
  let b48 : Prop := ((¬p6) ∧ (b47))
  let b49 : Prop := ((p7) ∧ (b46) ∨ ¬(p7) ∧ (b48))
  let b50 : Prop := ((p4) ∧ (b45) ∨ ¬(p4) ∧ (b49))
  let b51 : Prop := ((p14) ∧ (p15))
  let b52 : Prop := ((p13) ∨ (b51))
  let b53 : Prop := ((p12) ∨ (b52))
  let b54 : Prop := ((p19) ∧ (p20))
  let b55 : Prop := ((p17) ∧ (p18) ∨ ¬(p17) ∧ (b54))
  let b56 : Prop := ((¬p16) ∨ (b55))
  let b57 : Prop := ((p6) ∧ (b53) ∨ ¬(p6) ∧ (b56))
  let b58 : Prop := ((p23) ∧ (¬p24))
  let b59 : Prop := ((¬p22) ∧ (b58))
  let b60 : Prop := ((p21) ∧ (b59))
  let b61 : Prop := ((p30) ∧ (p31))
  let b62 : Prop := ((p28) ∧ (p29) ∨ ¬(p28) ∧ (b61))
  let b63 : Prop := ((p27) ∧ (b62) ∨ ¬(p27) ∧ (¬p32))
  let b64 : Prop := ((p26) ∧ (b63))
  let b65 : Prop := ((p25) ∧ (b64))
  let b66 : Prop := ((¬p1) ∧ (¬p34))
  let b67 : Prop := ((p33) ∧ (b66))
  let b68 : Prop := ((p25) ∧ (b67))
  let b69 : Prop := ((¬p38) ∧ (¬p39))
  let b70 : Prop := ((¬p37) ∧ (b69))
  let b71 : Prop := ((¬p37) ∧ (¬p5))
  let b72 : Prop := ((p7) ∧ (b71))
  let b73 : Prop := ((p41) ∧ (b72))
  let b74 : Prop := ((p40) ∨ (b73))
  let b75 : Prop := ((p36) ∧ (b70) ∨ ¬(p36) ∧ (b74))
  let b76 : Prop := ((¬p7) ∧ (¬p6))
  let b77 : Prop := ((p4) ∧ (b75) ∨ ¬(p4) ∧ (b76))
  let b78 : Prop := ((p21) ∧ (¬p24))
  let b79 : Prop := ((p22) ∧ (¬p43) ∨ ¬(p22) ∧ (b78))
  let b80 : Prop := ((p42) ∧ (b79))
  let b81 : Prop := ((p35) ∧ (b77) ∨ ¬(p35) ∧ (b80))
  let b82 : Prop := ((b68) ∨ (b81))
  let b83 : Prop := ((b65) ∨ (b82))
  let b84 : Prop := ((b60) ∨ (b83))
  let b85 : Prop := ((b57) ∨ (b84))
  let b86 : Prop := ((p3) ∧ (¬b50) ∨ ¬(p3) ∧ (b85))
  let b87 : Prop := ((¬b44) ∨ (b86))
  simp only [ite_prop_iff_or]
  change b87
  apply Classical.byContradiction
  intro bad
  have c2 : b44 → p2 → False := gateRule1 p1 p2
  have c5 : b45 → p6 → False := gateRule20 p5 p6
  have c8 : b46 → p6 → False := gateRule20 p8 p6
  have c14 : b48 → p6 → False := gateRule21 p6 b47
  have c18 : p7 → ¬b46 → b49 → False := gateRule22 p7 b46 b48
  have c20 : ¬p7 → ¬b48 → b49 → False := gateRule23 p7 b46 b48
  have c22 : p4 → ¬b45 → b50 → False := gateRule22 p4 b45 b49
  have c24 : ¬p4 → ¬b49 → b50 → False := gateRule23 p4 b45 b49
  have c27 : ¬b51 → p14 → p15 → False := gateRule15 p14 p15
  have c28 : ¬b52 → p13 → False := gateRule7 p13 b51
  have c29 : ¬b52 → b51 → False := gateRule8 p13 b51
  have c31 : ¬b53 → p12 → False := gateRule7 p12 b52
  have c32 : ¬b53 → b52 → False := gateRule8 p12 b52
  have c41 : ¬b56 → ¬p16 → False := gateRule11 p16 b55
  have c44 : p6 → b53 → ¬b57 → False := gateRule18 p6 b53 b56
  have c46 : ¬p6 → b56 → ¬b57 → False := gateRule14 p6 b53 b56
  have c135 : ¬b85 → b57 → False := gateRule7 b57 b84
  have c138 : p3 → ¬b50 → ¬b86 → False := gateRule9 p3 b50 b85
  have c140 : ¬p3 → b85 → ¬b86 → False := gateRule10 p3 b50 b85
  have c142 : ¬b87 → ¬b44 → False := gateRule11 b44 b86
  have c143 : ¬b87 → b86 → False := gateRule12 b44 b86
  have c145 : b87 → False := bad
  have c146 : p16 → ¬p2 → False := ar9_4_146 k r0 r1 r2 r3 dom
  have c147 : ¬p14 → ¬p13 → False := ar9_4_147 k r0 r1 r2 r3 dom
  have c148 : ¬p15 → ¬p12 → False := ar9_4_148 k r0 r1 r2 r3 dom
  have c149 : ¬p6 → p3 → False := ar9_4_149 k r0 r1 r2 r3 dom
  have c150 : ¬b44 → False := by
    intro h0
    have w0 : ¬b87 := fun hh => c145 hh
    exact c142 w0 h0
  have c151 : b86 → False := by
    intro h0
    have w0 : ¬b87 := fun hh => c145 hh
    exact c143 w0 h0
  have c153 : p2 → False := by
    intro h0
    have w0 : b44 := Classical.byContradiction (fun hh => c150 hh)
    exact c2 w0 h0
  have c154 : p16 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c153 hh
    exact c146 h0 w0
  have c155 : ¬b56 → False := by
    intro h0
    have w0 : ¬p16 := fun hh => c154 hh
    exact c41 h0 w0
  have c156 : p3 → False := by
    intro h0
    have w0 : ¬b86 := fun hh => c151 hh
    have w1 : b50 := Classical.byContradiction (fun hh => c138 h0 hh w0)
    have w2 : p6 := Classical.byContradiction (fun hh => c149 hh h0)
    have w3 : ¬b45 := fun hh => c5 hh w2
    have w4 : ¬b46 := fun hh => c8 hh w2
    have w5 : ¬b48 := fun hh => c14 hh w2
    have w6 : ¬p4 := fun hh => c22 hh w3 w1
    have w7 : b49 := Classical.byContradiction (fun hh => c24 w6 hh w1)
    have w8 : ¬p7 := fun hh => c18 hh w4 w7
    exact c20 w8 w5 w7
  have c157 : b85 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c156 hh
    have w1 : ¬b86 := fun hh => c151 hh
    exact c140 w0 h0 w1
  have c158 : b57 → False := by
    intro h0
    have w0 : ¬b85 := fun hh => c157 hh
    exact c135 w0 h0
  have c160 : ¬p6 → False := by
    intro h0
    have w0 : ¬b57 := fun hh => c158 hh
    have w1 : b56 := Classical.byContradiction (fun hh => c155 hh)
    exact c46 h0 w1 w0
  have c161 : b53 → False := by
    intro h0
    have w0 : ¬b57 := fun hh => c158 hh
    have w1 : p6 := Classical.byContradiction (fun hh => c160 hh)
    exact c44 w1 h0 w0
  have c168 : p12 → False := by
    intro h0
    have w0 : ¬b53 := fun hh => c161 hh
    exact c31 w0 h0
  have c169 : b52 → False := by
    intro h0
    have w0 : ¬b53 := fun hh => c161 hh
    exact c32 w0 h0
  have c172 : ¬p15 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c168 hh
    exact c148 h0 w0
  have c173 : p13 → False := by
    intro h0
    have w0 : ¬b52 := fun hh => c169 hh
    exact c28 w0 h0
  have c174 : b51 → False := by
    intro h0
    have w0 : ¬b52 := fun hh => c169 hh
    exact c29 w0 h0
  have c177 : ¬p14 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c173 hh
    exact c147 h0 w0
  have c178 : False := by
    have w0 : ¬b51 := fun hh => c174 hh
    have w1 : p14 := Classical.byContradiction (fun hh => c177 hh)
    have w2 : p15 := Classical.byContradiction (fun hh => c172 hh)
    exact c27 w0 w1 w2
  exact c178

private theorem ar9_5_300 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -2) → ¬((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar9_5_301 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_5_302 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_5_305 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r2 + (-1 * r1) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar9_5_307 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ -2) → ¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar9_5_308 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ¬((r1 + (-1 * r2)) ≤ -2) → ((k + (-1 * r0) + (-1 * r3)) ≤ -2) → False := by omega
theorem u9_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((k + (2 * r2) + (-1 * r3)) ≤ 2) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r2) + (2 * r1) + (-2 * r3)) ≤ -4)) else ((¬((k + r0 + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r2)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r1) + (-1 * r3)) ≤ -3)) else ((¬((k + r2 + (-1 * r1) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r2) + (-1 * r1) + (-1 * r3)) ≤ -6)))))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 1) then (((r0 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 3) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)))))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + (-1 * r1)) ≥ 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))) ∨ (¬((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (if (r2 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3) then (((3 * r0) + r1 + (-1 * r3)) ≤ -3) else (((r0 + (-1 * r1) + r2) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1) then (((3 * r0) + r2 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r2) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + (-1 * r1)) ≥ 0)) ∧ (¬(r2 ≤ 1)))))) := by
  classical
  let p1 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p2 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p3 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p5 : Prop := ((r0 + (-1 * r2) + (2 * r1) + (-2 * r3)) ≤ -4)
  let p6 : Prop := ((k + r0 + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p7 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p8 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p9 : Prop := (((3 * r0) + (-2 * r1) + (-1 * r3)) ≤ -3)
  let p10 : Prop := ((k + r2 + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p11 : Prop := ((k + (-1 * r0) + (-2 * r2) + (-1 * r1) + (-1 * r3)) ≤ -6)
  let p12 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p13 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p14 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p15 : Prop := (r1 ≤ 0)
  let p16 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p17 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p18 : Prop := (r0 ≤ 0)
  let p19 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 1)
  let p20 : Prop := ((r0 + r2 + (-1 * r3)) ≤ 0)
  let p21 : Prop := ((k + r2 + (-1 * r3)) ≤ 3)
  let p22 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p23 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p24 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p25 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p26 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p27 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0)
  let p29 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p30 : Prop := ((r2 + (-1 * r1)) ≥ 0)
  let p31 : Prop := (r2 ≤ 1)
  let p32 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p33 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p34 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p35 : Prop := ((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p36 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p37 : Prop := (r0 ≥ 1)
  let p38 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p39 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p40 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p41 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p42 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p43 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p44 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p45 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p46 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p47 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p48 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p49 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p50 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)
  let p51 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p52 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p53 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -3)
  let p54 : Prop := ((r0 + (-1 * r1) + r2) ≤ 3)
  let p55 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p56 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p57 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p58 : Prop := ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p59 : Prop := (((3 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p60 : Prop := ((r0 + (-1 * r2) + r1) ≤ -1)
  let p61 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1)
  let p62 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)
  let p63 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p64 : Prop := (r1 ≤ 1)
  let p65 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p66 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p67 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p68 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p69 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p70 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p71 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p72 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p73 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p74 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p75 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p76 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p77 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let b78 : Prop := ((¬p6) ∨ (¬p7))
  let b79 : Prop := ((p4) ∧ (¬p5) ∨ ¬(p4) ∧ (b78))
  let b80 : Prop := ((¬p10) ∨ (¬p11))
  let b81 : Prop := ((p8) ∧ (¬p9) ∨ ¬(p8) ∧ (b80))
  let b82 : Prop := ((p3) ∧ (b79) ∨ ¬(p3) ∧ (b81))
  let b83 : Prop := ((p2) ∧ (b82))
  let b84 : Prop := ((¬p13) ∧ (¬p14))
  let b85 : Prop := ((p12) ∧ (b84))
  let b86 : Prop := ((p17) ∧ (¬p18))
  let b87 : Prop := ((p20) ∧ (¬p18))
  let b88 : Prop := ((p21) ∧ (¬p22) ∨ ¬(p21) ∧ (¬p23))
  let b89 : Prop := ((¬p18) ∧ (b88))
  let b90 : Prop := ((p19) ∧ (b87) ∨ ¬(p19) ∧ (b89))
  let b91 : Prop := ((p16) ∧ (b86) ∨ ¬(p16) ∧ (b90))
  let b92 : Prop := ((¬p25) ∧ (p26))
  let b93 : Prop := ((p24) ∧ (b92))
  let b94 : Prop := ((p15) ∧ (b91) ∨ ¬(p15) ∧ (b93))
  let b95 : Prop := ((¬p30) ∧ (¬p31))
  let b96 : Prop := ((¬p29) ∧ (b95))
  let b97 : Prop := ((p28) ∧ (b96))
  let b98 : Prop := ((p27) ∧ (b97))
  let b99 : Prop := ((p2) ∧ (b98))
  let b100 : Prop := ((¬p35) ∧ (¬p1))
  let b101 : Prop := ((¬p34) ∧ (b100))
  let b102 : Prop := ((p33) ∧ (b101))
  let b103 : Prop := ((p32) ∧ (b102))
  let b104 : Prop := ((p2) ∧ (b103))
  let b105 : Prop := ((b99) ∨ (b104))
  let b106 : Prop := ((p18) ∧ (b105))
  let b107 : Prop := ((¬p38) ∧ (¬p39))
  let b108 : Prop := ((p40) ∧ (¬p41))
  let b109 : Prop := ((p37) ∧ (b107) ∨ ¬(p37) ∧ (b108))
  let b110 : Prop := ((p44) ∧ (¬p45))
  let b111 : Prop := ((p43) ∧ (b110))
  let b112 : Prop := ((p42) ∧ (b111))
  let b113 : Prop := ((p36) ∧ (b109) ∨ ¬(p36) ∧ (b112))
  let b114 : Prop := ((¬p19) ∧ (¬p18))
  let b115 : Prop := ((p16) ∧ (b113) ∨ ¬(p16) ∧ (b114))
  let b116 : Prop := ((p26) ∧ (¬p46))
  let b117 : Prop := ((¬p25) ∧ (b116))
  let b118 : Prop := ((p24) ∧ (b117))
  let b119 : Prop := ((p15) ∧ (b115) ∨ ¬(p15) ∧ (b118))
  let b120 : Prop := ((¬p47) ∧ (¬p14))
  let b121 : Prop := ((¬p50) ∧ (¬p51))
  let b122 : Prop := ((¬p49) ∧ (b121))
  let b123 : Prop := ((p48) ∧ (b122))
  let b124 : Prop := ((p54) ∧ (p55))
  let b125 : Prop := ((p52) ∧ (p53) ∨ ¬(p52) ∧ (b124))
  let b126 : Prop := ((p13) ∧ (b125) ∨ ¬(p13) ∧ (¬p56))
  let b127 : Prop := ((p12) ∧ (b126))
  let b128 : Prop := ((p60) ∧ (p61))
  let b129 : Prop := ((p58) ∧ (p59) ∨ ¬(p58) ∧ (b128))
  let b130 : Prop := ((p57) ∧ (b129) ∨ ¬(p57) ∧ (¬p62))
  let b131 : Prop := ((p2) ∧ (b130))
  let b132 : Prop := ((p7) ∧ (b131))
  let b133 : Prop := ((b127) ∨ (b132))
  let b134 : Prop := ((p31) ∧ (b123) ∨ ¬(p31) ∧ (b133))
  let b135 : Prop := ((p64) ∧ (¬p15))
  let b136 : Prop := ((¬p65) ∧ (¬p51))
  let b137 : Prop := ((p63) ∧ (b135) ∨ ¬(p63) ∧ (b136))
  let b138 : Prop := ((p27) ∧ (b137))
  let b139 : Prop := ((p66) ∧ (¬p67))
  let b140 : Prop := ((¬p68) ∧ (¬p18))
  let b141 : Prop := ((p49) ∧ (b139) ∨ ¬(p49) ∧ (b140))
  let b142 : Prop := ((p32) ∧ (b141))
  let b143 : Prop := ((b138) ∨ (b142))
  let b144 : Prop := ((p31) ∧ (b143))
  let b145 : Prop := ((¬p70) ∧ (¬p67))
  let b146 : Prop := ((¬p69) ∧ (b145))
  let b147 : Prop := ((p27) ∧ (b146))
  let b148 : Prop := ((p71) ∧ (p72) ∨ ¬(p71) ∧ (¬p73))
  let b149 : Prop := ((p32) ∧ (b148))
  let b150 : Prop := ((b147) ∨ (b149))
  let b151 : Prop := ((¬p76) ∨ (¬p77))
  let b152 : Prop := ((p74) ∧ (¬p75) ∨ ¬(p74) ∧ (b151))
  let b153 : Prop := ((p18) ∧ (b150) ∨ ¬(p18) ∧ (b152))
  let b154 : Prop := ((¬p34) ∧ (¬p31))
  let b155 : Prop := ((p33) ∧ (b154))
  let b156 : Prop := ((p32) ∧ (b155))
  let b157 : Prop := ((p2) ∧ (b156))
  let b158 : Prop := ((b157) ∨ (b99))
  let b159 : Prop := ((p18) ∧ (b158))
  let b160 : Prop := ((b153) ∨ (b159))
  let b161 : Prop := ((b144) ∨ (b160))
  let b162 : Prop := ((b134) ∨ (b161))
  let b163 : Prop := ((¬b120) ∨ (b162))
  let b164 : Prop := ((b119) ∨ (b163))
  let b165 : Prop := ((b106) ∨ (b164))
  let b166 : Prop := ((b94) ∨ (b165))
  let b167 : Prop := ((b85) ∨ (b166))
  let b168 : Prop := ((b83) ∨ (b167))
  let b169 : Prop := ((p1) ∨ (b168))
  simp only [ite_prop_iff_or]
  change b169
  apply Classical.byContradiction
  intro bad
  have c8 : ¬b80 → ¬p10 → False := gateRule13 p10 p11
  have c13 : ¬p8 → b80 → ¬b81 → False := gateRule10 p8 p9 b80
  have c17 : ¬p3 → b81 → ¬b82 → False := gateRule14 p3 b79 b81
  have c21 : ¬b83 → p2 → b82 → False := gateRule15 p2 b82
  have c24 : ¬b84 → ¬p13 → ¬p14 → False := gateRule6 p13 p14
  have c27 : ¬b85 → p12 → b84 → False := gateRule15 p12 b84
  have c138 : b120 → p47 → False := gateRule0 p47 p14
  have c139 : b120 → p14 → False := gateRule1 p47 p14
  have c277 : ¬b163 → ¬b120 → False := gateRule11 b120 b162
  have c281 : ¬b164 → b163 → False := gateRule8 b119 b163
  have c284 : ¬b165 → b164 → False := gateRule8 b106 b164
  have c287 : ¬b166 → b165 → False := gateRule8 b94 b165
  have c289 : ¬b167 → b85 → False := gateRule7 b85 b166
  have c290 : ¬b167 → b166 → False := gateRule8 b85 b166
  have c292 : ¬b168 → b83 → False := gateRule7 b83 b167
  have c293 : ¬b168 → b167 → False := gateRule8 b83 b167
  have c296 : ¬b169 → b168 → False := gateRule8 p1 b168
  have c298 : b169 → False := bad
  have c300 : ¬p12 → ¬p2 → False := ar9_5_300 k r0 r1 r2 r3 dom
  have c301 : p13 → ¬p47 → False := ar9_5_301 k r0 r1 r2 r3 dom
  have c302 : p57 → ¬p14 → False := ar9_5_302 k r0 r1 r2 r3 dom
  have c305 : p10 → False := ar9_5_305 k r0 r1 r2 r3 dom
  have c307 : p3 → ¬p57 → False := ar9_5_307 k r0 r1 r2 r3 dom
  have c308 : ¬p14 → ¬p12 → p8 → False := ar9_5_308 k r0 r1 r2 r3 dom
  have c310 : b168 → False := by
    intro h0
    have w0 : ¬b169 := fun hh => c298 hh
    exact c296 w0 h0
  have c311 : b83 → False := by
    intro h0
    have w0 : ¬b168 := fun hh => c310 hh
    exact c292 w0 h0
  have c312 : b167 → False := by
    intro h0
    have w0 : ¬b168 := fun hh => c310 hh
    exact c293 w0 h0
  have c313 : b85 → False := by
    intro h0
    have w0 : ¬b167 := fun hh => c312 hh
    exact c289 w0 h0
  have c314 : b166 → False := by
    intro h0
    have w0 : ¬b167 := fun hh => c312 hh
    exact c290 w0 h0
  have c316 : b165 → False := by
    intro h0
    have w0 : ¬b166 := fun hh => c314 hh
    exact c287 w0 h0
  have c318 : b164 → False := by
    intro h0
    have w0 : ¬b165 := fun hh => c316 hh
    exact c284 w0 h0
  have c320 : b163 → False := by
    intro h0
    have w0 : ¬b164 := fun hh => c318 hh
    exact c281 w0 h0
  have c321 : ¬b120 → False := by
    intro h0
    have w0 : ¬b163 := fun hh => c320 hh
    exact c277 w0 h0
  have c323 : p47 → False := by
    intro h0
    have w0 : b120 := Classical.byContradiction (fun hh => c321 hh)
    exact c138 w0 h0
  have c324 : p14 → False := by
    intro h0
    have w0 : b120 := Classical.byContradiction (fun hh => c321 hh)
    exact c139 w0 h0
  have c331 : p13 → False := by
    intro h0
    have w0 : ¬p47 := fun hh => c323 hh
    exact c301 h0 w0
  have c332 : ¬b84 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c331 hh
    have w1 : ¬p14 := fun hh => c324 hh
    exact c24 h0 w0 w1
  have c333 : p12 → False := by
    intro h0
    have w0 : b84 := Classical.byContradiction (fun hh => c332 hh)
    have w1 : ¬b85 := fun hh => c313 hh
    exact c27 w1 h0 w0
  have c335 : ¬p2 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c333 hh
    exact c300 w0 h0
  have c336 : b82 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c335 hh)
    have w1 : ¬b83 := fun hh => c311 hh
    exact c21 w1 w0 h0
  have c337 : p57 → False := by
    intro h0
    have w0 : ¬p14 := fun hh => c324 hh
    exact c302 h0 w0
  have c339 : ¬b80 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c305 hh
    exact c8 h0 w0
  have c341 : p3 → False := by
    intro h0
    have w0 : ¬p57 := fun hh => c337 hh
    exact c307 h0 w0
  have c342 : b81 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c341 hh
    have w1 : ¬b82 := fun hh => c336 hh
    exact c17 w0 h0 w1
  have c343 : ¬p8 → False := by
    intro h0
    have w0 : ¬b81 := fun hh => c342 hh
    have w1 : b80 := Classical.byContradiction (fun hh => c339 hh)
    exact c13 h0 w1 w0
  have c345 : False := by
    have w0 : ¬p14 := fun hh => c324 hh
    have w1 : ¬p12 := fun hh => c333 hh
    have w2 : p8 := Classical.byContradiction (fun hh => c343 hh)
    exact c308 w0 w1 w2
  exact c345

private theorem ar9_6_1165 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar9_6_1168 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → ((r1 + (-1 * r2)) ≤ -2) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1172 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) → False := by omega
private theorem ar9_6_1173 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≥ 0) → False := by omega
private theorem ar9_6_1174 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ((r2 + (-1 * r1)) ≤ 1) → ¬(r2 ≤ 1) → False := by omega
private theorem ar9_6_1175 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r0 + r2 + k + r3) % 2) = 0) → (((1 + r0 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1176 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ((k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1177 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r3) + (-1 * k)) ≤ -1) → ((k + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar9_6_1178 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → (r0 ≥ 1) → False := by omega
private theorem ar9_6_1179 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((2 * r0) + r2 + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar9_6_1181 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → ((k + (2 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar9_6_1182 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r3)) ≤ 0) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_6_1184 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6) → ((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_6_1191 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r0)) ≤ 0) → False := by omega
private theorem ar9_6_1192 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * k)) ≤ -1) → ¬((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_6_1194 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r1) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar9_6_1195 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r1 + (-1 * r2)) ≤ 1) → ((r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar9_6_1197 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r3 ≤ 1) → ¬(r2 ≤ 1) → False := by omega
private theorem ar9_6_1202 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar9_6_1203 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → (((r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1205 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + r3 + (-1 * k)) ≤ -3) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_6_1206 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar9_6_1208 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar9_6_1212 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → (((r1 + k + r2 + r3) % 2) = 0) → False := by omega
private theorem ar9_6_1213 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r3)) ≤ 2) → ¬(r2 ≤ 1) → False := by omega
private theorem ar9_6_1214 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 2) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_6_1215 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((1 + r0 + r2 + k + r3) % 2) = 0) → ¬(((1 + r0 + r3 + r2 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1217 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 2) → ((r3 + (-1 * r2)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1220 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → (r1 ≤ 0) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_6_1221 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r2)) ≤ 0) → ¬((k + (-2 * r2)) ≤ 1) → False := by omega
private theorem ar9_6_1223 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3) → False := by omega
private theorem ar9_6_1226 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3) → ((k + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar9_6_1227 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) → ((r0 + (-1 * r1) + r2) ≤ 3) → False := by omega
private theorem ar9_6_1228 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + k + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1229 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + r2 + k + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar9_6_1231 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + (2 * r0) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1232 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar9_6_1234 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r0 + r2 + r3 + k) % 2) = 0) → (r1 ≤ 0) → False := by omega
private theorem ar9_6_1236 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) → (r1 ≤ 0) → False := by omega
private theorem ar9_6_1237 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r3)) ≤ 0) → ((k + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar9_6_1239 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * k)) ≤ -1) → (((r0 + r1 + r3 + k) % 2) = 0) → ((k + r1 + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar9_6_1241 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + k + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar9_6_1243 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r2 + r1 + k + r3) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar9_6_1244 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar9_6_1245 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((r1 + k + r2 + r3) % 2) = 0) → (((r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1246 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r2 ≤ 1) → ¬(r1 ≤ 0) → False := by omega
private theorem ar9_6_1247 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1248 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r1)) ≤ 1) → ((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_6_1253 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ -1) → False := by omega
private theorem ar9_6_1255 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_6_1256 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4) → False := by omega
private theorem ar9_6_1257 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1259 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) → False := by omega
private theorem ar9_6_1262 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ((r1 + (-1 * r2)) ≤ -2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → False := by omega
private theorem ar9_6_1263 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r0)) ≤ 1) → ¬(((2 * r3) + r1 + (-3 * r2)) ≤ -1) → False := by omega
private theorem ar9_6_1264 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + r3) ≤ 1) → ((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar9_6_1265 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar9_6_1266 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3) → ((r1 + (-1 * r2)) ≤ -2) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_6_1267 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r3 + k + r2) % 2) = 0) → False := by omega
private theorem ar9_6_1269 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → False := by omega
private theorem ar9_6_1270 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r2)) ≤ 0) → ¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_6_1271 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ((r1 + (-1 * r2)) ≤ -2) → ¬((r3 + (-1 * k)) ≤ -1) → ¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar9_6_1272 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r3 + r2 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1273 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar9_6_1275 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * k)) ≤ -1) → ((r3 + (-1 * r2)) ≤ 0) → ¬((r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar9_6_1276 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar9_6_1277 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar9_6_1278 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (3 * r2)) ≤ 5) → ¬(r1 ≤ 0) → False := by omega
private theorem ar9_6_1279 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) → False := by omega
theorem u9_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4))) ∨ (¬((if (r0 ≤ 0) then (¬((((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ 0) else ((¬((r1 + r2 + (-1 * k)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)))))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ (if (((r1 + k + r2 + r3) % 2) = 0) then (((r1 + k + r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * k) + r2) ≤ 0) else ((¬((r1 + k + (-1 * r2)) ≤ -2)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬(((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + k + r2 + (-1 * r3)) ≤ -1) then (¬((k + (-1 * r3)) ≤ 1)) else (¬((k + (-1 * r1)) ≤ 2)))))))) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r1 + r2 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 2) then (¬((r1 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ 1)) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2))))))) ∧ ((if (r2 ≤ 1) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then (((r0 + r1 + k + (-1 * r3)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r1 + k + (-1 * r3)) ≤ 0) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r1 + (-1 * k)) ≤ -1) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r1 ≤ 2) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 1))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4) then (if ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)) else ((¬((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1)) ≤ -1)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -1) then (¬(((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)) else ((¬((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)) ∨ (¬((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)))))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then (((r0 + r2 + k + (-1 * r3)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3)) ≤ 0))) else (if ((r0 + r2 + k + (-1 * r3)) ≤ 1) then (((k + (-1 * r3)) ≤ 1) ∧ ((r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (if (r2 ≤ 3) then (¬((r0 + (-1 * k) + r3) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0))))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + r0 + r1 + (-1 * r2)) ≤ -1)) ∨ ((r0 ≤ 0) ∧ ((((r1 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (((r1 + r2 + k + (-1 * r3)) ≤ -1) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ 1) then (((2 * r1) + (-1 * r2) + k) ≤ -1) else ((¬((r1 + r2 + (-1 * k)) ≤ -1)) ∨ (¬((k + (-1 * r3)) ≤ 1)) ∨ (¬((r2 + (-1 * r3)) ≤ -1))))) else ((¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (if ((r1 + r2 + k + (-1 * r3)) ≤ 0) then (¬((k + (-1 * r3)) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r2 + r1 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r2) + (-1 * r3)) ≤ -2) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r2 + r1 + (-1 * k)) ≤ -1)) ∧ (¬((r2 + r1) ≥ 0))) else ((((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ (¬(((2 * r2) + r1 + (-1 * k)) ≤ 2)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r2 + r1) ≥ -2) ∧ ((r2 + r1 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r1 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r0 + r2 + k + r3) % 2) = 0) then ((r2 ≤ 2) ∧ (¬(r2 ≤ 1))) else ((¬((r0 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((k + r2 + (-1 * r3)) ≤ 2) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))))))) ∨ ((r0 ≤ 0) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((1 + r1 + r2 + k + r3) % 2) = 0) then (if (((2 * k) + (-1 * r3)) ≤ -3) then (if ((k + (-1 * r1) + (-1 * r3)) ≤ -1) then (((k + (-1 * r3)) ≤ 1) ∧ (¬((r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬((r1 + r2) ≥ 0))) else ((((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * k)) ≤ 1)))) else ((((2 * k) + (-1 * r3)) ≤ -1) ∧ ((r1 + r2) ≥ -2) ∧ ((r1 + r2 + k + (-1 * r3)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + k + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬(r1 ≤ 0)))))) ∧ (((k + (2 * r2) + (-1 * r3)) ≤ 2) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r2 ≤ 1) ∨ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ (((k + (2 * r1) + (-1 * r2)) ≤ 0) ∨ ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) ∨ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 ≤ 0) ∨ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∨ (¬((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)) ∨ ((r1 + (-1 * r3)) ≥ -1)))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 5))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4))))) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 2)) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0)))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) then (((3 * r0) + r1 + (-1 * r2)) ≤ -2) else (((r0 + (-1 * r1) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + (-1 * r2)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0) ∨ ((((2 * r2) + (-1 * k)) ≤ 1) ∧ ((r0 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ (if ((k + (2 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r1) + r2) ≤ 1)) else (((k + r1 + (-1 * r2)) ≤ 1) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0) then (¬(((2 * r3) + r1 + (-3 * r2)) ≤ -1)) else (((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1))))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0))) ∨ (((k + (-1 * r2)) ≤ 0) ∧ ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2) ∧ (¬(((1 + r1 + r3 + k + r2) % 2) = 0)) ∧ (¬((r1 + (-1 * r3)) ≥ -2)) ∧ (¬(r1 ≤ 0))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * k)) ≤ -1) ∧ ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0)))))) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (r0 ≤ 0) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 4) then (((3 * r0) + r1 + (-1 * r2)) ≤ 0) else (((r0 + (-1 * r1) + r3) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9) then (((2 * r0) + r1 + (-1 * r2)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r2)) ≤ 0))) ∨ ((¬(r0 ≤ 1)) ∧ (¬((r0 + (-1 * r1)) ≤ 1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)))) ∨ ((r0 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2)))))) ∧ (if (r1 ≤ 0) then (¬(if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 0) then (((r0 + r2 + (-1 * r3)) ≤ -1) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) else ((if (r0 ≤ 0) then (((r3 + (-1 * k)) ≤ -1) ∨ ((k + (-1 * r2)) ≤ 0) ∨ (((r2 + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3)) ≤ 0))) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9) then (((2 * r0) + r1 + (-1 * r2)) ≤ 3) else (((k + (2 * r0) + (-1 * r3)) ≤ 4) ∧ (((2 * r0) + (-1 * r2)) ≤ 0))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1) then (((3 * r0) + r1 + (-1 * r2)) ≤ -2) else (((r0 + (-1 * r1) + r3) ≤ 1) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r1) + r2 + (-3 * r3)) ≤ -1)) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))))))) ∧ (((k + (2 * r2) + (-1 * r3)) ≤ 2) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ -2) then (if ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -2) then (¬((r0 + (-1 * r2) + (2 * r1) + (-2 * r3)) ≤ -4)) else ((¬((k + r0 + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r2)) ≤ -2)))) else (if ((k + (-1 * r0) + (-1 * r3)) ≤ -2) then (¬(((3 * r0) + (-2 * r1) + (-1 * r3)) ≤ -3)) else ((¬((k + r2 + (-1 * r1) + (-1 * r3)) ≤ -1)) ∨ (¬((k + (-1 * r0) + (-2 * r2) + (-1 * r1) + (-1 * r3)) ≤ -6)))))) ∨ (((r1 + (-1 * r2)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 1) then (((r0 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 3) then (¬((r0 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)))))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + (-1 * r1)) ≥ 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r2 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3) then (((3 * r0) + r1 + (-1 * r3)) ≤ -3) else (((r0 + (-1 * r1) + r2) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1) then (((3 * r0) + r2 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r2) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)))))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (if (((r0 + r1 + k + r3) % 2) = 0) then ((r1 ≤ 1) ∧ (¬(r1 ≤ 0))) else ((¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((r0 + r1 + r3 + k) % 2) = 0) then (((k + r1 + (-1 * r3)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) else ((¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))))))) ∨ (if (r0 ≤ 0) then ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((1 + r1 + r2 + k + r3) % 2) = 0)) ∧ (¬((r1 + r2 + k + (-1 * r3)) ≤ -1)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 0))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then ((r1 + r2 + r3 + (-1 * k)) ≤ -3) else (¬((k + (2 * r2) + (-1 * r3)) ≤ 3))))) else (if ((r0 + (-1 * r1)) ≤ 0) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * k)) ≤ -1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬(r2 ≤ 1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((k + (-1 * r3)) ≤ 0) ∧ ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0) ∧ (¬(((1 + r2 + r1 + k + r3) % 2) = 0)) ∧ (¬((r2 + (-1 * r1)) ≥ 0)) ∧ (¬(r2 ≤ 1))))))))) := by
  classical
  let p1 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 4)
  let p3 : Prop := (r0 ≤ 0)
  let p4 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p5 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -1)
  let p6 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p7 : Prop := ((r2 + (-1 * k)) ≤ -1)
  let p8 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p9 : Prop := (((r1 + r2 + k + r3) % 2) = 0)
  let p10 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -2)
  let p11 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 1)
  let p12 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ 0)
  let p13 : Prop := ((r1 + r2 + (-1 * k)) ≤ -2)
  let p14 : Prop := ((k + (-1 * r3)) ≤ 1)
  let p15 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p16 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ -1)
  let p18 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p19 : Prop := ((k + (-1 * r2)) ≤ 0)
  let p20 : Prop := (((r1 + k + r2 + r3) % 2) = 0)
  let p21 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -2)
  let p22 : Prop := (((2 * r1) + (-1 * k) + r2) ≤ 0)
  let p23 : Prop := ((r1 + k + (-1 * r2)) ≤ -2)
  let p24 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p25 : Prop := ((r1 + k + r2 + (-1 * r3)) ≤ -1)
  let p26 : Prop := ((k + (-1 * r1)) ≤ 2)
  let p27 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p28 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((r0 + (3 * r2)) ≤ 5)
  let p30 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p31 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p32 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p33 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 1)
  let p34 : Prop := (r0 ≤ 1)
  let p35 : Prop := ((k + r1 + (-1 * r3)) ≤ 0)
  let p36 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 0)
  let p37 : Prop := ((r1 + r2 + (-1 * k)) ≤ -1)
  let p38 : Prop := (r2 ≤ 2)
  let p39 : Prop := ((r1 + (-1 * k) + r3) ≤ 1)
  let p40 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p41 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p42 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p43 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 4)
  let p44 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ 1)
  let p45 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p46 : Prop := (r1 ≤ 0)
  let p47 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p48 : Prop := (r2 ≤ 1)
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
  let p60 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p61 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -4)
  let p62 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ 3)
  let p63 : Prop := ((k + r0 + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p64 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p65 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -1)
  let p66 : Prop := (((3 * r0) + (-2 * r2) + (-1 * r3)) ≤ -6)
  let p67 : Prop := ((k + r1 + (-1 * r2) + (-1 * r3)) ≤ -3)
  let p68 : Prop := ((k + (-1 * r0) + (-2 * r1) + (-1 * r2) + (-1 * r3)) ≤ -5)
  let p69 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p70 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p71 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p72 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p73 : Prop := (((1 + r0 + r2 + k + r3) % 2) = 0)
  let p74 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -1)
  let p75 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ 1)
  let p76 : Prop := ((r0 + r2 + (-1 * k)) ≤ 0)
  let p77 : Prop := (r2 ≤ 3)
  let p78 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p79 : Prop := ((r0 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p80 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p81 : Prop := ((k + r0 + r1 + (-1 * r2)) ≤ -1)
  let p82 : Prop := ((r1 + (-1 * r2) + (-1 * r3) + k) ≤ -2)
  let p83 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p84 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p85 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p86 : Prop := (((1 + r1 + r2 + k + r3) % 2) = 0)
  let p87 : Prop := (((2 * r1) + (-1 * r2) + k) ≤ -1)
  let p88 : Prop := (((1 + r2 + r1 + k + r3) % 2) = 0)
  let p89 : Prop := (((2 * k) + (-1 * r3)) ≤ -3)
  let p90 : Prop := ((k + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p91 : Prop := ((r2 + r1 + (-1 * k)) ≤ -1)
  let p92 : Prop := ((r2 + r1) ≥ 0)
  let p93 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p94 : Prop := (((2 * r2) + r1 + (-1 * k)) ≤ 2)
  let p95 : Prop := (((2 * k) + (-1 * r3)) ≤ -1)
  let p96 : Prop := ((r2 + r1) ≥ -2)
  let p97 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 0)
  let p98 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p99 : Prop := ((r2 + r1 + k + (-1 * r3)) ≤ 1)
  let p100 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p101 : Prop := (r1 ≤ 1)
  let p102 : Prop := ((k + r1 + (-1 * r3)) ≤ 1)
  let p103 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p104 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -3)
  let p105 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p106 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p107 : Prop := ((k + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p108 : Prop := ((r1 + r2) ≥ 0)
  let p109 : Prop := (((2 * k) + (-1 * r2) + (-1 * r3)) ≤ 1)
  let p110 : Prop := (((2 * r1) + r2 + (-1 * k)) ≤ 1)
  let p111 : Prop := ((r1 + r2) ≥ -2)
  let p112 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p113 : Prop := ((r1 + r2 + k + (-1 * r3)) ≤ 1)
  let p114 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p115 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p116 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p117 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -1)
  let p118 : Prop := (((1 + r1 + r3 + k + r2) % 2) = 0)
  let p119 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -1)
  let p120 : Prop := ((r1 + (-1 * r3)) ≥ -1)
  let p121 : Prop := ((r0 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p122 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p123 : Prop := ((k + (-1 * r0) + r3 + (-1 * r2)) ≤ 2)
  let p124 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p125 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p126 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ -2)
  let p127 : Prop := ((r0 + (-1 * r1) + r3) ≤ 1)
  let p128 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -2)
  let p129 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p130 : Prop := (r3 ≤ 1)
  let p131 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p132 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p133 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ -1)
  let p134 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p135 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p136 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 0)
  let p137 : Prop := (((2 * r2) + (-1 * k)) ≤ 1)
  let p138 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ 0)
  let p139 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p140 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ -2)
  let p141 : Prop := (((2 * r1) + r2) ≤ 1)
  let p142 : Prop := ((k + r1 + (-1 * r2)) ≤ 1)
  let p143 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 1)
  let p144 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p145 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p146 : Prop := (((2 * r3) + r1 + (-3 * r2)) ≤ -1)
  let p147 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p148 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let p149 : Prop := ((r1 + (-1 * r3) + (-1 * k) + r2) ≤ -2)
  let p150 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p151 : Prop := ((r1 + (-1 * r3) + (-1 * r2) + k) ≤ -2)
  let p152 : Prop := ((k + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let p153 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p154 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p155 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p156 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 4)
  let p157 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ 0)
  let p158 : Prop := ((r0 + (-1 * r1) + r3) ≤ 3)
  let p159 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -1)
  let p160 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 9)
  let p161 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 3)
  let p162 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 4)
  let p163 : Prop := (((2 * r0) + (-1 * r2)) ≤ 0)
  let p164 : Prop := ((r0 + (-1 * r1)) ≤ 1)
  let p165 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p166 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p167 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p168 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p169 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p170 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p171 : Prop := ((r0 + (-1 * r3) + k) ≤ 1)
  let p172 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p173 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p174 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p175 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p176 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p177 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p178 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p179 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p180 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -2)
  let p181 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p182 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p183 : Prop := (((2 * r1) + r2 + (-3 * r3)) ≤ -1)
  let p184 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p185 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p186 : Prop := ((r0 + (-1 * r2) + (2 * r1) + (-2 * r3)) ≤ -4)
  let p187 : Prop := ((k + r0 + r2 + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p188 : Prop := ((k + (-1 * r0) + (-1 * r3)) ≤ -2)
  let p189 : Prop := (((3 * r0) + (-2 * r1) + (-1 * r3)) ≤ -3)
  let p190 : Prop := ((k + r2 + (-1 * r1) + (-1 * r3)) ≤ -1)
  let p191 : Prop := ((k + (-1 * r0) + (-2 * r2) + (-1 * r1) + (-1 * r3)) ≤ -6)
  let p192 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 1)
  let p193 : Prop := ((r0 + r2 + (-1 * r3)) ≤ 0)
  let p194 : Prop := ((k + r2 + (-1 * r3)) ≤ 3)
  let p195 : Prop := ((r2 + (-1 * r1) + (-1 * k) + r3) ≤ 0)
  let p196 : Prop := ((r2 + (-1 * r1)) ≥ 0)
  let p197 : Prop := ((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p198 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p199 : Prop := (r0 ≥ 1)
  let p200 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p201 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p202 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p203 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p204 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)
  let p205 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p206 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -3)
  let p207 : Prop := ((r0 + (-1 * r1) + r2) ≤ 3)
  let p208 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p209 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p210 : Prop := ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p211 : Prop := (((3 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p212 : Prop := ((r0 + (-1 * r2) + r1) ≤ -1)
  let p213 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1)
  let p214 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)
  let b215 : Prop := ((¬p1) ∧ (¬p2))
  let b216 : Prop := ((p5) ∧ (¬p6))
  let b217 : Prop := ((p4) ∧ (b216))
  let b218 : Prop := ((¬p14) ∨ (¬p15))
  let b219 : Prop := ((¬p13) ∨ (b218))
  let b220 : Prop := ((p11) ∧ (p12) ∨ ¬(p11) ∧ (b219))
  let b221 : Prop := ((p10) ∧ (b220))
  let b222 : Prop := ((p17) ∧ (¬p14) ∨ ¬(p17) ∧ (¬p18))
  let b223 : Prop := ((¬p16) ∧ (b222))
  let b224 : Prop := ((p9) ∧ (b221) ∨ ¬(p9) ∧ (b223))
  let b225 : Prop := ((p8) ∧ (b224))
  let b226 : Prop := ((p7) ∧ (b225))
  let b227 : Prop := ((¬p14) ∨ (¬p24))
  let b228 : Prop := ((¬p23) ∨ (b227))
  let b229 : Prop := ((p11) ∧ (p22) ∨ ¬(p11) ∧ (b228))
  let b230 : Prop := ((p21) ∧ (b229))
  let b231 : Prop := ((p25) ∧ (¬p14) ∨ ¬(p25) ∧ (¬p26))
  let b232 : Prop := ((¬p16) ∧ (b231))
  let b233 : Prop := ((p20) ∧ (b230) ∨ ¬(p20) ∧ (b232))
  let b234 : Prop := ((p19) ∧ (b233))
  let b235 : Prop := ((b226) ∨ (b234))
  let b236 : Prop := ((b217) ∨ (b235))
  let b237 : Prop := ((¬p1) ∨ (p29))
  let b238 : Prop := ((p28) ∧ (b237))
  let b239 : Prop := ((¬p32) ∨ (¬p33))
  let b240 : Prop := ((p30) ∧ (¬p31) ∨ ¬(p30) ∧ (b239))
  let b241 : Prop := ((¬p1) ∧ (¬p32))
  let b242 : Prop := ((p14) ∧ (¬p35))
  let b243 : Prop := ((p10) ∧ (b242))
  let b244 : Prop := ((p37) ∧ (¬p16))
  let b245 : Prop := ((p14) ∧ (b244))
  let b246 : Prop := ((p38) ∧ (¬p39) ∨ ¬(p38) ∧ (¬p40))
  let b247 : Prop := ((¬p16) ∧ (b246))
  let b248 : Prop := ((p36) ∧ (b245) ∨ ¬(p36) ∧ (b247))
  let b249 : Prop := ((p9) ∧ (b243) ∨ ¬(p9) ∧ (b248))
  let b250 : Prop := ((p8) ∧ (b249))
  let b251 : Prop := ((b250) ∨ (b217))
  let b252 : Prop := ((p34) ∧ (b251))
  let b253 : Prop := ((¬p42) ∨ (p43))
  let b254 : Prop := ((p41) ∧ (b253))
  let b255 : Prop := ((p28) ∧ (p44))
  let b256 : Prop := ((¬p16) ∧ (¬p38))
  let b257 : Prop := ((¬p10) ∧ (b256))
  let b258 : Prop := ((¬p9) ∧ (b257))
  let b259 : Prop := ((p8) ∧ (b258))
  let b260 : Prop := ((¬p46) ∧ (¬p47))
  let b261 : Prop := ((¬p45) ∧ (b260))
  let b262 : Prop := ((¬p6) ∧ (b261))
  let b263 : Prop := ((p4) ∧ (b262))
  let b264 : Prop := ((b259) ∨ (b263))
  let b265 : Prop := ((p34) ∧ (b264))
  let b266 : Prop := ((b255) ∨ (b265))
  let b267 : Prop := ((b254) ∨ (b266))
  let b268 : Prop := ((b252) ∨ (b267))
  let b269 : Prop := ((b241) ∨ (b268))
  let b270 : Prop := ((b240) ∨ (b269))
  let b271 : Prop := ((b238) ∨ (b270))
  let b272 : Prop := ((p27) ∨ (b271))
  let b273 : Prop := ((p3) ∧ (¬b236) ∨ ¬(p3) ∧ (b272))
  let b274 : Prop := ((p14) ∧ (¬p51))
  let b275 : Prop := ((p50) ∧ (b274))
  let b276 : Prop := ((p53) ∧ (¬p54))
  let b277 : Prop := ((p14) ∧ (b276))
  let b278 : Prop := ((p55) ∧ (¬p56) ∨ ¬(p55) ∧ (¬p57))
  let b279 : Prop := ((¬p54) ∧ (b278))
  let b280 : Prop := ((p52) ∧ (b277) ∨ ¬(p52) ∧ (b279))
  let b281 : Prop := ((p49) ∧ (b275) ∨ ¬(p49) ∧ (b280))
  let b282 : Prop := ((p8) ∧ (b281))
  let b283 : Prop := ((p58) ∧ (¬p59))
  let b284 : Prop := ((p4) ∧ (b283))
  let b285 : Prop := ((b282) ∨ (b284))
  let b286 : Prop := ((¬p63) ∨ (¬p64))
  let b287 : Prop := ((p32) ∧ (¬p62) ∨ ¬(p32) ∧ (b286))
  let b288 : Prop := ((¬p67) ∨ (¬p68))
  let b289 : Prop := ((p65) ∧ (¬p66) ∨ ¬(p65) ∧ (b288))
  let b290 : Prop := ((p61) ∧ (b287) ∨ ¬(p61) ∧ (b289))
  let b291 : Prop := ((p60) ∧ (b290))
  let b292 : Prop := ((¬p71) ∧ (¬p72))
  let b293 : Prop := ((p70) ∧ (b292))
  let b294 : Prop := ((p69) ∧ (b293))
  let b295 : Prop := ((b291) ∨ (b294))
  let b296 : Prop := ((p48) ∧ (b285) ∨ ¬(p48) ∧ (b295))
  let b297 : Prop := ((p74) ∧ (b274))
  let b298 : Prop := ((p76) ∧ (¬p54))
  let b299 : Prop := ((p14) ∧ (b298))
  let b300 : Prop := ((p77) ∧ (¬p56) ∨ ¬(p77) ∧ (¬p78))
  let b301 : Prop := ((¬p54) ∧ (b300))
  let b302 : Prop := ((p75) ∧ (b299) ∨ ¬(p75) ∧ (b301))
  let b303 : Prop := ((p73) ∧ (b297) ∨ ¬(p73) ∧ (b302))
  let b304 : Prop := ((p8) ∧ (b303))
  let b305 : Prop := ((p79) ∧ (¬p80))
  let b306 : Prop := ((p4) ∧ (b305))
  let b307 : Prop := ((b304) ∨ (b306))
  let b308 : Prop := ((p64) ∧ (b215))
  let b309 : Prop := ((p46) ∧ (b307) ∨ ¬(p46) ∧ (b308))
  let b310 : Prop := ((p60) ∧ (p81))
  let b311 : Prop := ((p82) ∧ (¬p83))
  let b312 : Prop := ((p4) ∧ (b311))
  let b313 : Prop := ((p60) ∧ (b312))
  let b314 : Prop := ((¬p85) ∧ (¬p48))
  let b315 : Prop := ((p84) ∧ (b314))
  let b316 : Prop := ((p4) ∧ (b315))
  let b317 : Prop := ((p70) ∧ (b316))
  let b318 : Prop := ((¬p14) ∨ (¬p28))
  let b319 : Prop := ((¬p37) ∨ (b318))
  let b320 : Prop := ((p11) ∧ (p87) ∨ ¬(p11) ∧ (b319))
  let b321 : Prop := ((p17) ∧ (b320))
  let b322 : Prop := ((p36) ∧ (¬p14) ∨ ¬(p36) ∧ (¬p40))
  let b323 : Prop := ((¬p16) ∧ (b322))
  let b324 : Prop := ((p86) ∧ (b321) ∨ ¬(p86) ∧ (b323))
  let b325 : Prop := ((p8) ∧ (b324))
  let b326 : Prop := ((p60) ∧ (b325))
  let b327 : Prop := ((¬p91) ∧ (¬p92))
  let b328 : Prop := ((p14) ∧ (b327))
  let b329 : Prop := ((p93) ∧ (¬p94))
  let b330 : Prop := ((p90) ∧ (b328) ∨ ¬(p90) ∧ (b329))
  let b331 : Prop := ((p97) ∧ (¬p98))
  let b332 : Prop := ((p96) ∧ (b331))
  let b333 : Prop := ((p95) ∧ (b332))
  let b334 : Prop := ((p89) ∧ (b330) ∨ ¬(p89) ∧ (b333))
  let b335 : Prop := ((¬p99) ∧ (¬p100))
  let b336 : Prop := ((p88) ∧ (b334) ∨ ¬(p88) ∧ (b335))
  let b337 : Prop := ((p8) ∧ (b336))
  let b338 : Prop := ((p70) ∧ (b337))
  let b339 : Prop := ((b326) ∨ (b338))
  let b340 : Prop := ((b317) ∨ (b339))
  let b341 : Prop := ((b313) ∨ (b340))
  let b342 : Prop := ((p3) ∧ (b341))
  let b343 : Prop := ((p101) ∧ (¬p46))
  let b344 : Prop := ((¬p50) ∧ (¬p54))
  let b345 : Prop := ((p49) ∧ (b343) ∨ ¬(p49) ∧ (b344))
  let b346 : Prop := ((p8) ∧ (b345))
  let b347 : Prop := ((p102) ∧ (¬p35))
  let b348 : Prop := ((¬p103) ∧ (¬p3))
  let b349 : Prop := ((p59) ∧ (b347) ∨ ¬(p59) ∧ (b348))
  let b350 : Prop := ((p4) ∧ (b349))
  let b351 : Prop := ((b346) ∨ (b350))
  let b352 : Prop := ((p48) ∧ (b351))
  let b353 : Prop := ((¬p17) ∧ (¬p35))
  let b354 : Prop := ((¬p86) ∧ (b353))
  let b355 : Prop := ((p8) ∧ (b354))
  let b356 : Prop := ((p83) ∧ (p104) ∨ ¬(p83) ∧ (¬p27))
  let b357 : Prop := ((p4) ∧ (b356))
  let b358 : Prop := ((b355) ∨ (b357))
  let b359 : Prop := ((p3) ∧ (b358) ∨ ¬(p3) ∧ (b240))
  let b360 : Prop := ((p38) ∧ (¬p48))
  let b361 : Prop := ((¬p74) ∧ (¬p54))
  let b362 : Prop := ((p73) ∧ (b360) ∨ ¬(p73) ∧ (b361))
  let b363 : Prop := ((p8) ∧ (b362))
  let b364 : Prop := ((p47) ∧ (¬p105))
  let b365 : Prop := ((¬p106) ∧ (¬p3))
  let b366 : Prop := ((p80) ∧ (b364) ∨ ¬(p80) ∧ (b365))
  let b367 : Prop := ((p4) ∧ (b366))
  let b368 : Prop := ((b363) ∨ (b367))
  let b369 : Prop := ((p46) ∧ (b368))
  let b370 : Prop := ((¬p37) ∧ (¬p108))
  let b371 : Prop := ((p14) ∧ (b370))
  let b372 : Prop := ((p109) ∧ (¬p110))
  let b373 : Prop := ((p107) ∧ (b371) ∨ ¬(p107) ∧ (b372))
  let b374 : Prop := ((p36) ∧ (¬p112))
  let b375 : Prop := ((p111) ∧ (b374))
  let b376 : Prop := ((p95) ∧ (b375))
  let b377 : Prop := ((p89) ∧ (b373) ∨ ¬(p89) ∧ (b376))
  let b378 : Prop := ((¬p113) ∧ (¬p16))
  let b379 : Prop := ((p86) ∧ (b377) ∨ ¬(p86) ∧ (b378))
  let b380 : Prop := ((p8) ∧ (b379))
  let b381 : Prop := ((¬p83) ∧ (¬p46))
  let b382 : Prop := ((p82) ∧ (b381))
  let b383 : Prop := ((p4) ∧ (b382))
  let b384 : Prop := ((b380) ∨ (b383))
  let b385 : Prop := ((p3) ∧ (b384))
  let b386 : Prop := ((b369) ∨ (b385))
  let b387 : Prop := ((b359) ∨ (b386))
  let b388 : Prop := ((b352) ∨ (b387))
  let b389 : Prop := ((b342) ∨ (b388))
  let b390 : Prop := ((b310) ∨ (b389))
  let b391 : Prop := ((b309) ∨ (b390))
  let b392 : Prop := ((b296) ∨ (b391))
  let b393 : Prop := ((¬p83) ∨ (¬p5))
  let b394 : Prop := ((p48) ∨ (b393))
  let b395 : Prop := ((p28) ∧ (b394))
  let b396 : Prop := ((¬p116) ∨ (¬p117))
  let b397 : Prop := ((p115) ∨ (b396))
  let b398 : Prop := ((p114) ∨ (b397))
  let b399 : Prop := ((p7) ∧ (b398))
  let b400 : Prop := ((p41) ∧ (b399))
  let b401 : Prop := ((¬p119) ∨ (p120))
  let b402 : Prop := ((¬p118) ∨ (b401))
  let b403 : Prop := ((p46) ∨ (b402))
  let b404 : Prop := ((p19) ∧ (b403))
  let b405 : Prop := ((b400) ∨ (b404))
  let b406 : Prop := ((b395) ∨ (b405))
  let b407 : Prop := ((b238) ∨ (b254))
  let b408 : Prop := ((p3) ∧ (b406) ∨ ¬(p3) ∧ (b407))
  let b409 : Prop := ((p28) ∧ (b305))
  let b410 : Prop := ((¬p123) ∧ (¬p124))
  let b411 : Prop := ((¬p122) ∧ (b410))
  let b412 : Prop := ((p121) ∧ (b411))
  let b413 : Prop := ((p41) ∧ (b412))
  let b414 : Prop := ((b409) ∨ (b413))
  let b415 : Prop := ((p127) ∧ (p128))
  let b416 : Prop := ((p125) ∧ (p126) ∨ ¬(p125) ∧ (b415))
  let b417 : Prop := ((p42) ∧ (b416) ∨ ¬(p42) ∧ (¬p129))
  let b418 : Prop := ((p41) ∧ (b417))
  let b419 : Prop := ((p64) ∧ (b418))
  let b420 : Prop := ((p28) ∧ (b241))
  let b421 : Prop := ((p64) ∧ (b420))
  let b422 : Prop := ((b419) ∨ (b421))
  let b423 : Prop := ((p46) ∧ (b414) ∨ ¬(p46) ∧ (b422))
  let b424 : Prop := ((¬p134) ∧ (¬p135))
  let b425 : Prop := ((¬p133) ∧ (b424))
  let b426 : Prop := ((¬p133) ∧ (¬p139))
  let b427 : Prop := ((p138) ∧ (b426))
  let b428 : Prop := ((p137) ∧ (b427))
  let b429 : Prop := ((p136) ∨ (b428))
  let b430 : Prop := ((p132) ∧ (b425) ∨ ¬(p132) ∧ (b429))
  let b431 : Prop := ((¬p138) ∧ (¬p3))
  let b432 : Prop := ((p131) ∧ (b430) ∨ ¬(p131) ∧ (b431))
  let b433 : Prop := ((p142) ∧ (¬p143))
  let b434 : Prop := ((p140) ∧ (¬p141) ∨ ¬(p140) ∧ (b433))
  let b435 : Prop := ((p15) ∧ (b434))
  let b436 : Prop := ((p147) ∧ (¬p148))
  let b437 : Prop := ((p145) ∧ (¬p146) ∨ ¬(p145) ∧ (b436))
  let b438 : Prop := ((p144) ∧ (b437))
  let b439 : Prop := ((b435) ∨ (b438))
  let b440 : Prop := ((p130) ∧ (b432) ∨ ¬(p130) ∧ (b439))
  let b441 : Prop := ((p28) ∧ (b311))
  let b442 : Prop := ((¬p150) ∧ (¬p46))
  let b443 : Prop := ((¬p118) ∧ (b442))
  let b444 : Prop := ((p149) ∧ (b443))
  let b445 : Prop := ((p19) ∧ (b444))
  let b446 : Prop := ((¬p152) ∧ (¬p114))
  let b447 : Prop := ((¬p116) ∧ (b446))
  let b448 : Prop := ((p151) ∧ (b447))
  let b449 : Prop := ((p7) ∧ (b448))
  let b450 : Prop := ((p41) ∧ (b449))
  let b451 : Prop := ((b445) ∨ (b450))
  let b452 : Prop := ((b441) ∨ (b451))
  let b453 : Prop := ((p3) ∧ (b452))
  let b454 : Prop := ((b440) ∨ (b453))
  let b455 : Prop := ((b423) ∨ (b454))
  let b456 : Prop := ((b408) ∨ (b455))
  let b457 : Prop := ((p100) ∨ (b456))
  let b458 : Prop := ((¬p154) ∧ (¬p32))
  let b459 : Prop := ((p28) ∧ (b458))
  let b460 : Prop := ((p158) ∧ (p159))
  let b461 : Prop := ((p156) ∧ (p157) ∨ ¬(p156) ∧ (b460))
  let b462 : Prop := ((p155) ∧ (b461) ∨ ¬(p155) ∧ (¬p129))
  let b463 : Prop := ((p41) ∧ (b462))
  let b464 : Prop := ((p162) ∧ (p163))
  let b465 : Prop := ((p160) ∧ (p161) ∨ ¬(p160) ∧ (b464))
  let b466 : Prop := ((¬p165) ∨ (¬p166))
  let b467 : Prop := ((¬p164) ∧ (b466))
  let b468 : Prop := ((¬p34) ∧ (b467))
  let b469 : Prop := ((b468) ∨ (b265))
  let b470 : Prop := ((b465) ∨ (b469))
  let b471 : Prop := ((b463) ∨ (b470))
  let b472 : Prop := ((b240) ∨ (b471))
  let b473 : Prop := ((b459) ∨ (b472))
  let b474 : Prop := ((p3) ∨ (b473))
  let b475 : Prop := ((¬p153) ∨ (b474))
  let b476 : Prop := ((p168) ∧ (¬p3))
  let b477 : Prop := ((p170) ∧ (¬p3))
  let b478 : Prop := ((p47) ∧ (¬p171) ∨ ¬(p47) ∧ (¬p172))
  let b479 : Prop := ((¬p3) ∧ (b478))
  let b480 : Prop := ((p169) ∧ (b477) ∨ ¬(p169) ∧ (b479))
  let b481 : Prop := ((p167) ∧ (b476) ∨ ¬(p167) ∧ (b480))
  let b482 : Prop := ((p7) ∧ (p8))
  let b483 : Prop := ((p19) ∨ (b482))
  let b484 : Prop := ((p4) ∨ (b483))
  let b485 : Prop := ((¬p153) ∨ (b465))
  let b486 : Prop := ((p3) ∧ (b484) ∨ ¬(p3) ∧ (b485))
  let b487 : Prop := ((p175) ∧ (¬p176))
  let b488 : Prop := ((¬p174) ∧ (b487))
  let b489 : Prop := ((p173) ∧ (b488))
  let b490 : Prop := ((¬p179) ∧ (¬p180))
  let b491 : Prop := ((¬p178) ∧ (b490))
  let b492 : Prop := ((¬p178) ∧ (¬p168))
  let b493 : Prop := ((p169) ∧ (b492))
  let b494 : Prop := ((p181) ∧ (b493))
  let b495 : Prop := ((p78) ∨ (b494))
  let b496 : Prop := ((p177) ∧ (b491) ∨ ¬(p177) ∧ (b495))
  let b497 : Prop := ((¬p169) ∧ (¬p3))
  let b498 : Prop := ((p167) ∧ (b496) ∨ ¬(p167) ∧ (b497))
  let b499 : Prop := ((p173) ∧ (¬p176))
  let b500 : Prop := ((p174) ∧ (¬p183) ∨ ¬(p174) ∧ (b499))
  let b501 : Prop := ((p182) ∧ (b500))
  let b502 : Prop := ((p101) ∧ (b498) ∨ ¬(p101) ∧ (b501))
  let b503 : Prop := ((b421) ∨ (b502))
  let b504 : Prop := ((b419) ∨ (b503))
  let b505 : Prop := ((b489) ∨ (b504))
  let b506 : Prop := ((b486) ∨ (b505))
  let b507 : Prop := ((p46) ∧ (¬b481) ∨ ¬(p46) ∧ (b506))
  let b508 : Prop := ((¬p187) ∨ (¬p69))
  let b509 : Prop := ((p185) ∧ (¬p186) ∨ ¬(p185) ∧ (b508))
  let b510 : Prop := ((¬p190) ∨ (¬p191))
  let b511 : Prop := ((p188) ∧ (¬p189) ∨ ¬(p188) ∧ (b510))
  let b512 : Prop := ((p184) ∧ (b509) ∨ ¬(p184) ∧ (b511))
  let b513 : Prop := ((p70) ∧ (b512))
  let b514 : Prop := ((¬p154) ∧ (¬p2))
  let b515 : Prop := ((p60) ∧ (b514))
  let b516 : Prop := ((p106) ∧ (¬p3))
  let b517 : Prop := ((p193) ∧ (¬p3))
  let b518 : Prop := ((p194) ∧ (¬p171) ∨ ¬(p194) ∧ (¬p78))
  let b519 : Prop := ((¬p3) ∧ (b518))
  let b520 : Prop := ((p192) ∧ (b517) ∨ ¬(p192) ∧ (b519))
  let b521 : Prop := ((p80) ∧ (b516) ∨ ¬(p80) ∧ (b520))
  let b522 : Prop := ((¬p174) ∧ (p175))
  let b523 : Prop := ((p173) ∧ (b522))
  let b524 : Prop := ((p46) ∧ (b521) ∨ ¬(p46) ∧ (b523))
  let b525 : Prop := ((¬p196) ∧ (¬p48))
  let b526 : Prop := ((¬p88) ∧ (b525))
  let b527 : Prop := ((p195) ∧ (b526))
  let b528 : Prop := ((p8) ∧ (b527))
  let b529 : Prop := ((p70) ∧ (b528))
  let b530 : Prop := ((¬p197) ∧ (¬p100))
  let b531 : Prop := ((¬p85) ∧ (b530))
  let b532 : Prop := ((p84) ∧ (b531))
  let b533 : Prop := ((p4) ∧ (b532))
  let b534 : Prop := ((p70) ∧ (b533))
  let b535 : Prop := ((b529) ∨ (b534))
  let b536 : Prop := ((p3) ∧ (b535))
  let b537 : Prop := ((¬p170) ∧ (¬p200))
  let b538 : Prop := ((p201) ∧ (¬p202))
  let b539 : Prop := ((p199) ∧ (b537) ∨ ¬(p199) ∧ (b538))
  let b540 : Prop := ((p169) ∧ (¬p112))
  let b541 : Prop := ((p203) ∧ (b540))
  let b542 : Prop := ((p177) ∧ (b541))
  let b543 : Prop := ((p198) ∧ (b539) ∨ ¬(p198) ∧ (b542))
  let b544 : Prop := ((¬p192) ∧ (¬p3))
  let b545 : Prop := ((p80) ∧ (b543) ∨ ¬(p80) ∧ (b544))
  let b546 : Prop := ((p46) ∧ (b545) ∨ ¬(p46) ∧ (b489))
  let b547 : Prop := ((¬p204) ∧ (¬p54))
  let b548 : Prop := ((¬p59) ∧ (b547))
  let b549 : Prop := ((p58) ∧ (b548))
  let b550 : Prop := ((p207) ∧ (p208))
  let b551 : Prop := ((p205) ∧ (p206) ∨ ¬(p205) ∧ (b550))
  let b552 : Prop := ((p154) ∧ (b551) ∨ ¬(p154) ∧ (¬p209))
  let b553 : Prop := ((p60) ∧ (b552))
  let b554 : Prop := ((p212) ∧ (p213))
  let b555 : Prop := ((p210) ∧ (p211) ∨ ¬(p210) ∧ (b554))
  let b556 : Prop := ((p71) ∧ (b555) ∨ ¬(p71) ∧ (¬p214))
  let b557 : Prop := ((p70) ∧ (b556))
  let b558 : Prop := ((p69) ∧ (b557))
  let b559 : Prop := ((b553) ∨ (b558))
  let b560 : Prop := ((p48) ∧ (b549) ∨ ¬(p48) ∧ (b559))
  let b561 : Prop := ((b317) ∨ (b529))
  let b562 : Prop := ((p3) ∧ (b561))
  let b563 : Prop := ((b359) ∨ (b562))
  let b564 : Prop := ((b352) ∨ (b563))
  let b565 : Prop := ((b560) ∨ (b564))
  let b566 : Prop := ((b546) ∨ (b565))
  let b567 : Prop := ((b536) ∨ (b566))
  let b568 : Prop := ((b524) ∨ (b567))
  let b569 : Prop := ((b515) ∨ (b568))
  let b570 : Prop := ((b513) ∨ (b569))
  let b571 : Prop := ((p100) ∨ (b570))
  let b572 : Prop := ((b507) ∧ (b571))
  let b573 : Prop := ((b475) ∧ (b572))
  let b574 : Prop := ((b457) ∧ (b573))
  let b575 : Prop := ((b392) ∧ (b574))
  let b576 : Prop := ((b273) ∧ (b575))
  let b577 : Prop := ((b215) ∨ (¬b576))
  simp only [ite_prop_iff_or]
  change b577
  apply Classical.byContradiction
  intro bad
  have c3 : ¬b215 → ¬p1 → ¬p2 → False := gateRule6 p1 p2
  have c6 : ¬b216 → p5 → ¬p6 → False := gateRule24 p5 p6
  have c9 : ¬b217 → p4 → b216 → False := gateRule15 p4 b216
  have c70 : ¬b236 → b217 → False := gateRule7 b217 b235
  have c75 : b237 → p1 → ¬p29 → False := gateRule25 p1 p29
  have c77 : b238 → ¬b237 → False := gateRule3 p28 b237
  have c83 : p30 → p31 → b240 → False := gateRule26 p30 p31 b239
  have c86 : b241 → p1 → False := gateRule0 p1 p32
  have c127 : b253 → p42 → ¬p43 → False := gateRule25 p42 p43
  have c129 : b254 → ¬b253 → False := gateRule3 p41 b253
  have c186 : p3 → b236 → b273 → False := gateRule26 p3 b236 b272
  have c192 : b275 → ¬p50 → False := gateRule4 p50 b274
  have c196 : b276 → p54 → False := gateRule20 p53 p54
  have c199 : b277 → ¬b276 → False := gateRule3 p14 b276
  have c205 : b279 → p54 → False := gateRule21 p54 b278
  have c209 : p52 → ¬b277 → b280 → False := gateRule22 p52 b277 b279
  have c211 : ¬p52 → ¬b279 → b280 → False := gateRule23 p52 b277 b279
  have c213 : p49 → ¬b275 → b281 → False := gateRule22 p49 b275 b280
  have c215 : ¬p49 → ¬b280 → b281 → False := gateRule23 p49 b275 b280
  have c216 : b282 → ¬p8 → False := gateRule4 p8 b281
  have c217 : b282 → ¬b281 → False := gateRule3 p8 b281
  have c219 : b283 → ¬p58 → False := gateRule2 p58 p59
  have c222 : b284 → ¬p4 → False := gateRule4 p4 b283
  have c223 : b284 → ¬b283 → False := gateRule3 p4 b283
  have c227 : b285 → ¬b282 → ¬b284 → False := gateRule5 b282 b284
  have c230 : b286 → p63 → p64 → False := gateRule27 p63 p64
  have c232 : p32 → p62 → b287 → False := gateRule26 p32 p62 b286
  have c234 : ¬p32 → ¬b286 → b287 → False := gateRule28 p32 p62 b286
  have c237 : b288 → p67 → p68 → False := gateRule27 p67 p68
  have c239 : p65 → p66 → b289 → False := gateRule26 p65 p66 b288
  have c241 : ¬p65 → ¬b288 → b289 → False := gateRule28 p65 p66 b288
  have c243 : p61 → ¬b287 → b290 → False := gateRule22 p61 b287 b289
  have c245 : ¬p61 → ¬b289 → b290 → False := gateRule23 p61 b287 b289
  have c246 : b291 → ¬p60 → False := gateRule4 p60 b290
  have c247 : b291 → ¬b290 → False := gateRule3 p60 b290
  have c250 : b292 → p72 → False := gateRule1 p71 p72
  have c253 : b293 → ¬b292 → False := gateRule3 p70 b292
  have c256 : b294 → ¬b293 → False := gateRule3 p69 b293
  have c260 : b295 → ¬b291 → ¬b294 → False := gateRule5 b291 b294
  have c262 : p48 → ¬b285 → b296 → False := gateRule22 p48 b285 b295
  have c264 : ¬p48 → ¬b295 → b296 → False := gateRule23 p48 b285 b295
  have c265 : b297 → ¬p74 → False := gateRule4 p74 b274
  have c286 : p73 → ¬b297 → b303 → False := gateRule22 p73 b297 b302
  have c290 : b304 → ¬b303 → False := gateRule3 p8 b303
  have c293 : b305 → p80 → False := gateRule20 p79 p80
  have c295 : b306 → ¬p4 → False := gateRule4 p4 b305
  have c296 : b306 → ¬b305 → False := gateRule3 p4 b305
  have c300 : b307 → ¬b304 → ¬b306 → False := gateRule5 b304 b306
  have c302 : b308 → ¬b215 → False := gateRule3 p64 b215
  have c305 : p46 → ¬b307 → b309 → False := gateRule22 p46 b307 b308
  have c307 : ¬p46 → ¬b308 → b309 → False := gateRule23 p46 b307 b308
  have c309 : b310 → ¬p81 → False := gateRule3 p60 p81
  have c312 : b311 → p83 → False := gateRule20 p82 p83
  have c315 : b312 → ¬b311 → False := gateRule3 p4 b311
  have c318 : b313 → ¬b312 → False := gateRule3 p60 b312
  have c323 : b315 → ¬p84 → False := gateRule4 p84 b314
  have c327 : b316 → ¬b315 → False := gateRule3 p4 b315
  have c330 : b317 → ¬b316 → False := gateRule3 p70 b316
  have c342 : b321 → ¬p17 → False := gateRule4 p17 b320
  have c353 : p86 → ¬b321 → b324 → False := gateRule22 p86 b321 b323
  have c357 : b325 → ¬b324 → False := gateRule3 p8 b324
  have c360 : b326 → ¬b325 → False := gateRule3 p60 b325
  have c381 : b333 → ¬p95 → False := gateRule4 p95 b332
  have c387 : ¬p89 → ¬b333 → b334 → False := gateRule23 p89 b330 b333
  have c392 : p88 → ¬b334 → b336 → False := gateRule22 p88 b334 b335
  have c396 : b337 → ¬b336 → False := gateRule3 p8 b336
  have c398 : b338 → ¬p70 → False := gateRule4 p70 b337
  have c399 : b338 → ¬b337 → False := gateRule3 p70 b337
  have c403 : b339 → ¬b326 → ¬b338 → False := gateRule5 b326 b338
  have c406 : b340 → ¬b317 → ¬b339 → False := gateRule5 b317 b339
  have c409 : b341 → ¬b313 → ¬b340 → False := gateRule5 b313 b340
  have c410 : b342 → ¬p3 → False := gateRule4 p3 b341
  have c411 : b342 → ¬b341 → False := gateRule3 p3 b341
  have c414 : b343 → p46 → False := gateRule20 p101 p46
  have c417 : b344 → p54 → False := gateRule1 p50 p54
  have c418 : ¬b344 → ¬p50 → ¬p54 → False := gateRule6 p50 p54
  have c420 : p49 → ¬b343 → b345 → False := gateRule22 p49 b343 b344
  have c421 : ¬p49 → b344 → ¬b345 → False := gateRule14 p49 b343 b344
  have c422 : ¬p49 → ¬b344 → b345 → False := gateRule23 p49 b343 b344
  have c423 : b346 → ¬p8 → False := gateRule4 p8 b345
  have c424 : b346 → ¬b345 → False := gateRule3 p8 b345
  have c425 : ¬b346 → p8 → b345 → False := gateRule15 p8 b345
  have c426 : b347 → ¬p102 → False := gateRule2 p102 p35
  have c430 : b348 → p3 → False := gateRule1 p103 p3
  have c433 : p59 → ¬b347 → b349 → False := gateRule22 p59 b347 b348
  have c435 : ¬p59 → ¬b348 → b349 → False := gateRule23 p59 b347 b348
  have c436 : b350 → ¬p4 → False := gateRule4 p4 b349
  have c437 : b350 → ¬b349 → False := gateRule3 p4 b349
  have c439 : ¬b351 → b346 → False := gateRule7 b346 b350
  have c441 : b351 → ¬b346 → ¬b350 → False := gateRule5 b346 b350
  have c442 : b352 → ¬p48 → False := gateRule4 p48 b351
  have c443 : b352 → ¬b351 → False := gateRule3 p48 b351
  have c444 : ¬b352 → p48 → b351 → False := gateRule15 p48 b351
  have c448 : b354 → p86 → False := gateRule21 p86 b353
  have c452 : b355 → ¬b354 → False := gateRule3 p8 b354
  have c455 : p83 → ¬p104 → b356 → False := gateRule29 p83 p104 p27
  have c458 : b357 → ¬p4 → False := gateRule4 p4 b356
  have c459 : b357 → ¬b356 → False := gateRule3 p4 b356
  have c463 : b358 → ¬b355 → ¬b357 → False := gateRule5 b355 b357
  have c465 : p3 → ¬b358 → b359 → False := gateRule22 p3 b358 b240
  have c467 : ¬p3 → ¬b240 → b359 → False := gateRule23 p3 b358 b240
  have c468 : b360 → ¬p38 → False := gateRule2 p38 p48
  have c469 : b360 → p48 → False := gateRule20 p38 p48
  have c475 : p73 → ¬b360 → b362 → False := gateRule22 p73 b360 b361
  have c478 : b363 → ¬p8 → False := gateRule4 p8 b362
  have c479 : b363 → ¬b362 → False := gateRule3 p8 b362
  have c481 : b364 → ¬p47 → False := gateRule2 p47 p105
  have c488 : p80 → ¬b364 → b366 → False := gateRule22 p80 b364 b365
  have c491 : b367 → ¬p4 → False := gateRule4 p4 b366
  have c492 : b367 → ¬b366 → False := gateRule3 p4 b366
  have c496 : b368 → ¬b363 → ¬b367 → False := gateRule5 b363 b367
  have c497 : b369 → ¬p46 → False := gateRule4 p46 b368
  have c498 : b369 → ¬b368 → False := gateRule3 p46 b368
  have c513 : b374 → ¬p36 → False := gateRule2 p36 p112
  have c517 : b375 → ¬b374 → False := gateRule3 p111 b374
  have c520 : b376 → ¬b375 → False := gateRule3 p95 b375
  have c525 : ¬p89 → ¬b376 → b377 → False := gateRule23 p89 b373 b376
  have c530 : p86 → ¬b377 → b379 → False := gateRule22 p86 b377 b378
  have c534 : b380 → ¬b379 → False := gateRule3 p8 b379
  have c536 : b381 → p83 → False := gateRule0 p83 p46
  have c540 : b382 → ¬b381 → False := gateRule3 p82 b381
  have c543 : b383 → ¬b382 → False := gateRule3 p4 b382
  have c547 : b384 → ¬b380 → ¬b383 → False := gateRule5 b380 b383
  have c548 : b385 → ¬p3 → False := gateRule4 p3 b384
  have c549 : b385 → ¬b384 → False := gateRule3 p3 b384
  have c553 : b386 → ¬b369 → ¬b385 → False := gateRule5 b369 b385
  have c556 : b387 → ¬b359 → ¬b386 → False := gateRule5 b359 b386
  have c559 : b388 → ¬b352 → ¬b387 → False := gateRule5 b352 b387
  have c562 : b389 → ¬b342 → ¬b388 → False := gateRule5 b342 b388
  have c565 : b390 → ¬b310 → ¬b389 → False := gateRule5 b310 b389
  have c568 : b391 → ¬b309 → ¬b390 → False := gateRule5 b309 b390
  have c571 : b392 → ¬b296 → ¬b391 → False := gateRule5 b296 b391
  have c574 : b393 → p83 → p5 → False := gateRule27 p83 p5
  have c577 : b394 → ¬p48 → ¬b393 → False := gateRule5 p48 b393
  have c579 : b395 → ¬b394 → False := gateRule3 p28 b394
  have c593 : b400 → ¬p41 → False := gateRule4 p41 b399
  have c605 : b404 → ¬p19 → False := gateRule4 p19 b403
  have c610 : b405 → ¬b400 → ¬b404 → False := gateRule5 b400 b404
  have c613 : b406 → ¬b395 → ¬b405 → False := gateRule5 b395 b405
  have c616 : b407 → ¬b238 → ¬b254 → False := gateRule5 b238 b254
  have c618 : p3 → ¬b406 → b408 → False := gateRule22 p3 b406 b407
  have c620 : ¬p3 → ¬b407 → b408 → False := gateRule23 p3 b406 b407
  have c622 : b409 → ¬b305 → False := gateRule3 p28 b305
  have c627 : b411 → p122 → False := gateRule21 p122 b410
  have c631 : b412 → ¬b411 → False := gateRule3 p121 b411
  have c634 : b413 → ¬b412 → False := gateRule3 p41 b412
  have c638 : b414 → ¬b409 → ¬b413 → False := gateRule5 b409 b413
  have c639 : b415 → ¬p127 → False := gateRule4 p127 p128
  have c645 : ¬p125 → ¬b415 → b416 → False := gateRule23 p125 p126 b415
  have c647 : p42 → ¬b416 → b417 → False := gateRule29 p42 b416 p129
  have c651 : b418 → ¬b417 → False := gateRule3 p41 b417
  have c654 : b419 → ¬b418 → False := gateRule3 p64 b418
  have c657 : b420 → ¬b241 → False := gateRule3 p28 b241
  have c660 : b421 → ¬b420 → False := gateRule3 p64 b420
  have c664 : b422 → ¬b419 → ¬b421 → False := gateRule5 b419 b421
  have c666 : p46 → ¬b414 → b423 → False := gateRule22 p46 b414 b422
  have c668 : ¬p46 → ¬b422 → b423 → False := gateRule23 p46 b414 b422
  have c698 : b433 → ¬p142 → False := gateRule2 p142 p143
  have c704 : ¬p140 → ¬b433 → b434 → False := gateRule28 p140 p141 b433
  have c705 : b435 → ¬p15 → False := gateRule4 p15 b434
  have c706 : b435 → ¬b434 → False := gateRule3 p15 b434
  have c708 : b436 → ¬p147 → False := gateRule2 p147 p148
  have c712 : p145 → p146 → b437 → False := gateRule26 p145 p146 b436
  have c714 : ¬p145 → ¬b436 → b437 → False := gateRule28 p145 p146 b436
  have c715 : b438 → ¬p144 → False := gateRule4 p144 b437
  have c716 : b438 → ¬b437 → False := gateRule3 p144 b437
  have c720 : b439 → ¬b435 → ¬b438 → False := gateRule5 b435 b438
  have c724 : ¬p130 → ¬b439 → b440 → False := gateRule23 p130 b432 b439
  have c726 : b441 → ¬b311 → False := gateRule3 p28 b311
  have c731 : b443 → p118 → False := gateRule21 p118 b442
  have c735 : b444 → ¬b443 → False := gateRule3 p149 b443
  have c738 : b445 → ¬b444 → False := gateRule3 p19 b444
  have c743 : b447 → p116 → False := gateRule21 p116 b446
  have c747 : b448 → ¬b447 → False := gateRule3 p151 b447
  have c750 : b449 → ¬b448 → False := gateRule3 p7 b448
  have c753 : b450 → ¬b449 → False := gateRule3 p41 b449
  have c757 : b451 → ¬b445 → ¬b450 → False := gateRule5 b445 b450
  have c760 : b452 → ¬b441 → ¬b451 → False := gateRule5 b441 b451
  have c761 : b453 → ¬p3 → False := gateRule4 p3 b452
  have c762 : b453 → ¬b452 → False := gateRule3 p3 b452
  have c766 : b454 → ¬b440 → ¬b453 → False := gateRule5 b440 b453
  have c769 : b455 → ¬b423 → ¬b454 → False := gateRule5 b423 b454
  have c772 : b456 → ¬b408 → ¬b455 → False := gateRule5 b408 b455
  have c775 : b457 → ¬p100 → ¬b456 → False := gateRule5 p100 b456
  have c870 : b487 → ¬p175 → False := gateRule2 p175 p176
  have c874 : b488 → ¬b487 → False := gateRule30 p174 b487
  have c877 : b489 → ¬b488 → False := gateRule3 p173 b488
  have c956 : b513 → ¬p70 → False := gateRule4 p70 b512
  have c959 : b514 → p154 → False := gateRule0 p154 p2
  have c962 : b515 → ¬p60 → False := gateRule4 p60 b514
  have c963 : b515 → ¬b514 → False := gateRule3 p60 b514
  have c966 : b516 → p3 → False := gateRule20 p106 p3
  have c983 : p80 → ¬b516 → b521 → False := gateRule22 p80 b516 b520
  have c987 : b522 → ¬p175 → False := gateRule30 p174 p175
  have c990 : b523 → ¬b522 → False := gateRule3 p173 b522
  have c993 : p46 → ¬b521 → b524 → False := gateRule22 p46 b521 b523
  have c995 : ¬p46 → ¬b523 → b524 → False := gateRule23 p46 b521 b523
  have c996 : b525 → p196 → False := gateRule0 p196 p48
  have c1000 : b526 → ¬b525 → False := gateRule30 p88 b525
  have c1003 : b527 → ¬b526 → False := gateRule3 p195 b526
  have c1006 : b528 → ¬b527 → False := gateRule3 p8 b527
  have c1009 : b529 → ¬b528 → False := gateRule3 p70 b528
  have c1017 : b532 → ¬p84 → False := gateRule4 p84 b531
  have c1021 : b533 → ¬b532 → False := gateRule3 p4 b532
  have c1024 : b534 → ¬b533 → False := gateRule3 p70 b533
  have c1028 : b535 → ¬b529 → ¬b534 → False := gateRule5 b529 b534
  have c1030 : b536 → ¬b535 → False := gateRule3 p3 b535
  have c1036 : b538 → p202 → False := gateRule20 p201 p202
  have c1041 : ¬p199 → ¬b538 → b539 → False := gateRule23 p199 b537 b538
  have c1043 : b540 → p112 → False := gateRule20 p169 p112
  have c1046 : b541 → ¬b540 → False := gateRule3 p203 b540
  have c1048 : b542 → ¬p177 → False := gateRule4 p177 b541
  have c1049 : b542 → ¬b541 → False := gateRule3 p177 b541
  have c1052 : p198 → ¬b539 → b543 → False := gateRule22 p198 b539 b542
  have c1054 : ¬p198 → ¬b542 → b543 → False := gateRule23 p198 b539 b542
  have c1059 : p80 → ¬b543 → b545 → False := gateRule22 p80 b543 b544
  have c1063 : p46 → ¬b545 → b546 → False := gateRule22 p46 b545 b489
  have c1065 : ¬p46 → ¬b489 → b546 → False := gateRule23 p46 b545 b489
  have c1067 : b547 → p54 → False := gateRule1 p204 p54
  have c1070 : b548 → ¬b547 → False := gateRule30 p59 b547
  have c1072 : b549 → ¬p58 → False := gateRule4 p58 b548
  have c1073 : b549 → ¬b548 → False := gateRule3 p58 b548
  have c1075 : b550 → ¬p207 → False := gateRule4 p207 p208
  have c1081 : ¬p205 → ¬b550 → b551 → False := gateRule23 p205 p206 b550
  have c1083 : p154 → ¬b551 → b552 → False := gateRule29 p154 b551 p209
  have c1086 : b553 → ¬p60 → False := gateRule4 p60 b552
  have c1087 : b553 → ¬b552 → False := gateRule3 p60 b552
  have c1100 : b557 → ¬p70 → False := gateRule4 p70 b556
  have c1104 : b558 → ¬b557 → False := gateRule3 p69 b557
  have c1108 : b559 → ¬b553 → ¬b558 → False := gateRule5 b553 b558
  have c1110 : p48 → ¬b549 → b560 → False := gateRule22 p48 b549 b559
  have c1112 : ¬p48 → ¬b559 → b560 → False := gateRule23 p48 b549 b559
  have c1115 : b561 → ¬b317 → ¬b529 → False := gateRule5 b317 b529
  have c1117 : b562 → ¬b561 → False := gateRule3 p3 b561
  have c1121 : b563 → ¬b359 → ¬b562 → False := gateRule5 b359 b562
  have c1124 : b564 → ¬b352 → ¬b563 → False := gateRule5 b352 b563
  have c1127 : b565 → ¬b560 → ¬b564 → False := gateRule5 b560 b564
  have c1130 : b566 → ¬b546 → ¬b565 → False := gateRule5 b546 b565
  have c1133 : b567 → ¬b536 → ¬b566 → False := gateRule5 b536 b566
  have c1136 : b568 → ¬b524 → ¬b567 → False := gateRule5 b524 b567
  have c1139 : b569 → ¬b515 → ¬b568 → False := gateRule5 b515 b568
  have c1142 : b570 → ¬b513 → ¬b569 → False := gateRule5 b513 b569
  have c1145 : b571 → ¬p100 → ¬b570 → False := gateRule5 p100 b570
  have c1147 : b572 → ¬b571 → False := gateRule3 b507 b571
  have c1150 : b573 → ¬b572 → False := gateRule3 b475 b572
  have c1152 : b574 → ¬b457 → False := gateRule4 b457 b573
  have c1153 : b574 → ¬b573 → False := gateRule3 b457 b573
  have c1155 : b575 → ¬b392 → False := gateRule4 b392 b574
  have c1156 : b575 → ¬b574 → False := gateRule3 b392 b574
  have c1158 : b576 → ¬b273 → False := gateRule4 b273 b575
  have c1159 : b576 → ¬b575 → False := gateRule3 b273 b575
  have c1161 : ¬b577 → b215 → False := gateRule31 b215 b576
  have c1162 : ¬b577 → ¬b576 → False := gateRule32 b215 b576
  have c1164 : b577 → False := bad
  have c1165 : p81 → False := ar9_6_1165 k r0 r1 r2 r3 dom
  have c1168 : ¬p154 → p60 → p8 → False := ar9_6_1168 k r0 r1 r2 r3 dom
  have c1172 : p84 → False := ar9_6_1172 k r0 r1 r2 r3 dom
  have c1173 : ¬p196 → False := ar9_6_1173 k r0 r1 r2 r3 dom
  have c1174 : p46 → p70 → ¬p48 → False := ar9_6_1174 k r0 r1 r2 r3 dom
  have c1175 : ¬p73 → p80 → False := ar9_6_1175 k r0 r1 r2 r3 dom
  have c1176 : ¬p5 → p8 → False := ar9_6_1176 k r0 r1 r2 r3 dom
  have c1177 : p177 → p47 → False := ar9_6_1177 k r0 r1 r2 r3 dom
  have c1178 : p3 → p199 → False := ar9_6_1178 k r0 r1 r2 r3 dom
  have c1179 : p3 → ¬p202 → False := ar9_6_1179 k r0 r1 r2 r3 dom
  have c1181 : p4 → p100 → False := ar9_6_1181 k r0 r1 r2 r3 dom
  have c1182 : ¬p8 → ¬p4 → False := ar9_6_1182 k r0 r1 r2 r3 dom
  have c1184 : ¬p66 → p60 → False := ar9_6_1184 k r0 r1 r2 r3 dom
  have c1191 : p147 → False := ar9_6_1191 k r0 r1 r2 r3 dom
  have c1192 : ¬p7 → ¬p19 → False := ar9_6_1192 k r0 r1 r2 r3 dom
  have c1194 : p140 → False := ar9_6_1194 k r0 r1 r2 r3 dom
  have c1195 : p142 → p15 → False := ar9_6_1195 k r0 r1 r2 r3 dom
  have c1197 : p130 → ¬p48 → False := ar9_6_1197 k r0 r1 r2 r3 dom
  have c1202 : ¬p3 → p46 → False := ar9_6_1202 k r0 r1 r2 r3 dom
  have c1203 : p46 → p6 → False := ar9_6_1203 k r0 r1 r2 r3 dom
  have c1205 : p104 → p2 → False := ar9_6_1205 k r0 r1 r2 r3 dom
  have c1206 : p74 → False := ar9_6_1206 k r0 r1 r2 r3 dom
  have c1208 : p17 → False := ar9_6_1208 k r0 r1 r2 r3 dom
  have c1212 : p3 → p20 → False := ar9_6_1212 k r0 r1 r2 r3 dom
  have c1213 : p100 → ¬p48 → False := ar9_6_1213 k r0 r1 r2 r3 dom
  have c1214 : p38 → p19 → False := ar9_6_1214 k r0 r1 r2 r3 dom
  have c1215 : p73 → ¬p122 → False := ar9_6_1215 k r0 r1 r2 r3 dom
  have c1217 : p38 → p41 → p1 → False := ar9_6_1217 k r0 r1 r2 r3 dom
  have c1220 : ¬p61 → p46 → p19 → False := ar9_6_1220 k r0 r1 r2 r3 dom
  have c1221 : p19 → ¬p112 → False := ar9_6_1221 k r0 r1 r2 r3 dom
  have c1223 : ¬p62 → False := ar9_6_1223 k r0 r1 r2 r3 dom
  have c1226 : ¬p64 → p205 → p19 → False := ar9_6_1226 k r0 r1 r2 r3 dom
  have c1227 : p61 → p207 → False := ar9_6_1227 k r0 r1 r2 r3 dom
  have c1228 : p36 → False := ar9_6_1228 k r0 r1 r2 r3 dom
  have c1229 : ¬p86 → p3 → False := ar9_6_1229 k r0 r1 r2 r3 dom
  have c1231 : p3 → ¬p4 → ¬p54 → False := ar9_6_1231 k r0 r1 r2 r3 dom
  have c1232 : p89 → False := ar9_6_1232 k r0 r1 r2 r3 dom
  have c1234 : ¬p80 → p46 → False := ar9_6_1234 k r0 r1 r2 r3 dom
  have c1236 : p58 → p46 → False := ar9_6_1236 k r0 r1 r2 r3 dom
  have c1237 : ¬p8 → p47 → False := ar9_6_1237 k r0 r1 r2 r3 dom
  have c1239 : p4 → p59 → p102 → False := ar9_6_1239 k r0 r1 r2 r3 dom
  have c1241 : p50 → False := ar9_6_1241 k r0 r1 r2 r3 dom
  have c1243 : ¬p88 → p3 → False := ar9_6_1243 k r0 r1 r2 r3 dom
  have c1244 : p95 → False := ar9_6_1244 k r0 r1 r2 r3 dom
  have c1245 : ¬p20 → p6 → False := ar9_6_1245 k r0 r1 r2 r3 dom
  have c1246 : p48 → ¬p46 → False := ar9_6_1246 k r0 r1 r2 r3 dom
  have c1247 : ¬p72 → p1 → False := ar9_6_1247 k r0 r1 r2 r3 dom
  have c1248 : p70 → p60 → False := ar9_6_1248 k r0 r1 r2 r3 dom
  have c1253 : p175 → False := ar9_6_1253 k r0 r1 r2 r3 dom
  have c1255 : ¬p72 → p2 → False := ar9_6_1255 k r0 r1 r2 r3 dom
  have c1256 : p43 → False := ar9_6_1256 k r0 r1 r2 r3 dom
  have c1257 : ¬p42 → p1 → False := ar9_6_1257 k r0 r1 r2 r3 dom
  have c1259 : p125 → False := ar9_6_1259 k r0 r1 r2 r3 dom
  have c1262 : ¬p1 → p60 → p2 → False := ar9_6_1262 k r0 r1 r2 r3 dom
  have c1263 : p144 → ¬p146 → False := ar9_6_1263 k r0 r1 r2 r3 dom
  have c1264 : p127 → p60 → False := ar9_6_1264 k r0 r1 r2 r3 dom
  have c1265 : p3 → ¬p5 → p1 → False := ar9_6_1265 k r0 r1 r2 r3 dom
  have c1266 : p3 → ¬p67 → p60 → ¬p4 → False := ar9_6_1266 k r0 r1 r2 r3 dom
  have c1267 : p3 → ¬p118 → False := ar9_6_1267 k r0 r1 r2 r3 dom
  have c1269 : p19 → ¬p68 → False := ar9_6_1269 k r0 r1 r2 r3 dom
  have c1270 : p41 → ¬p68 → ¬p4 → False := ar9_6_1270 k r0 r1 r2 r3 dom
  have c1271 : p3 → p60 → ¬p4 → ¬p63 → False := ar9_6_1271 k r0 r1 r2 r3 dom
  have c1272 : p3 → ¬p116 → False := ar9_6_1272 k r0 r1 r2 r3 dom
  have c1273 : p3 → ¬p83 → False := ar9_6_1273 k r0 r1 r2 r3 dom
  have c1275 : p7 → p41 → ¬p4 → False := ar9_6_1275 k r0 r1 r2 r3 dom
  have c1276 : p2 → ¬p31 → False := ar9_6_1276 k r0 r1 r2 r3 dom
  have c1277 : ¬p30 → False := ar9_6_1277 k r0 r1 r2 r3 dom
  have c1278 : p29 → ¬p46 → False := ar9_6_1278 k r0 r1 r2 r3 dom
  have c1279 : p1 → ¬p31 → False := ar9_6_1279 k r0 r1 r2 r3 dom
  have c1280 : b215 → False := by
    intro h0
    have w0 : ¬b577 := fun hh => c1164 hh
    exact c1161 w0 h0
  have c1281 : ¬b576 → False := by
    intro h0
    have w0 : ¬b577 := fun hh => c1164 hh
    exact c1162 w0 h0
  have c1282 : b308 → False := by
    intro h0
    have w0 : ¬b215 := fun hh => c1280 hh
    exact c302 h0 w0
  have c1283 : ¬b273 → False := by
    intro h0
    have w0 : b576 := Classical.byContradiction (fun hh => c1281 hh)
    exact c1158 w0 h0
  have c1284 : ¬b575 → False := by
    intro h0
    have w0 : b576 := Classical.byContradiction (fun hh => c1281 hh)
    exact c1159 w0 h0
  have c1285 : ¬b392 → False := by
    intro h0
    have w0 : b575 := Classical.byContradiction (fun hh => c1284 hh)
    exact c1155 w0 h0
  have c1286 : ¬b574 → False := by
    intro h0
    have w0 : b575 := Classical.byContradiction (fun hh => c1284 hh)
    exact c1156 w0 h0
  have c1287 : ¬b457 → False := by
    intro h0
    have w0 : b574 := Classical.byContradiction (fun hh => c1286 hh)
    exact c1152 w0 h0
  have c1288 : ¬b573 → False := by
    intro h0
    have w0 : b574 := Classical.byContradiction (fun hh => c1286 hh)
    exact c1153 w0 h0
  have c1290 : ¬b572 → False := by
    intro h0
    have w0 : b573 := Classical.byContradiction (fun hh => c1288 hh)
    exact c1150 w0 h0
  have c1292 : ¬b571 → False := by
    intro h0
    have w0 : b572 := Classical.byContradiction (fun hh => c1290 hh)
    exact c1147 w0 h0
  have c1293 : b310 → False := by
    intro h0
    have w0 : ¬p81 := fun hh => c1165 hh
    exact c309 h0 w0
  have c1294 : b315 → False := by
    intro h0
    have w0 : ¬p84 := fun hh => c1172 hh
    exact c323 h0 w0
  have c1295 : b532 → False := by
    intro h0
    have w0 : ¬p84 := fun hh => c1172 hh
    exact c1017 h0 w0
  have c1296 : b316 → False := by
    intro h0
    have w0 : ¬b315 := fun hh => c1294 hh
    exact c327 h0 w0
  have c1297 : b533 → False := by
    intro h0
    have w0 : ¬b532 := fun hh => c1295 hh
    exact c1021 h0 w0
  have c1298 : b317 → False := by
    intro h0
    have w0 : ¬b316 := fun hh => c1296 hh
    exact c330 h0 w0
  have c1299 : b534 → False := by
    intro h0
    have w0 : ¬b533 := fun hh => c1297 hh
    exact c1024 h0 w0
  have c1300 : b525 → False := by
    intro h0
    have w0 : p196 := Classical.byContradiction (fun hh => c1173 hh)
    exact c996 h0 w0
  have c1301 : b526 → False := by
    intro h0
    have w0 : ¬b525 := fun hh => c1300 hh
    exact c1000 h0 w0
  have c1302 : b527 → False := by
    intro h0
    have w0 : ¬b526 := fun hh => c1301 hh
    exact c1003 h0 w0
  have c1303 : b528 → False := by
    intro h0
    have w0 : ¬b527 := fun hh => c1302 hh
    exact c1006 h0 w0
  have c1304 : b529 → False := by
    intro h0
    have w0 : ¬b528 := fun hh => c1303 hh
    exact c1009 h0 w0
  have c1305 : b535 → False := by
    intro h0
    have w0 : ¬b529 := fun hh => c1304 hh
    have w1 : ¬b534 := fun hh => c1299 hh
    exact c1028 h0 w0 w1
  have c1306 : b561 → False := by
    intro h0
    have w0 : ¬b529 := fun hh => c1304 hh
    have w1 : ¬b317 := fun hh => c1298 hh
    exact c1115 h0 w1 w0
  have c1307 : b536 → False := by
    intro h0
    have w0 : ¬b535 := fun hh => c1305 hh
    exact c1030 h0 w0
  have c1308 : b562 → False := by
    intro h0
    have w0 : ¬b561 := fun hh => c1306 hh
    exact c1117 h0 w0
  have c1309 : b436 → False := by
    intro h0
    have w0 : ¬p147 := fun hh => c1191 hh
    exact c708 h0 w0
  have c1312 : b297 → False := by
    intro h0
    have w0 : ¬p74 := fun hh => c1206 hh
    exact c265 h0 w0
  have c1313 : b321 → False := by
    intro h0
    have w0 : ¬p17 := fun hh => c1208 hh
    exact c342 h0 w0
  have c1315 : b374 → False := by
    intro h0
    have w0 : ¬p36 := fun hh => c1228 hh
    exact c513 h0 w0
  have c1316 : b375 → False := by
    intro h0
    have w0 : ¬b374 := fun hh => c1315 hh
    exact c517 h0 w0
  have c1317 : b376 → False := by
    intro h0
    have w0 : ¬b375 := fun hh => c1316 hh
    exact c520 h0 w0
  have c1318 : b377 → False := by
    intro h0
    have w0 : ¬p89 := fun hh => c1232 hh
    have w1 : ¬b376 := fun hh => c1317 hh
    exact c525 w0 w1 h0
  have c1319 : b275 → False := by
    intro h0
    have w0 : ¬p50 := fun hh => c1241 hh
    exact c192 h0 w0
  have c1320 : b333 → False := by
    intro h0
    have w0 : ¬p95 := fun hh => c1244 hh
    exact c381 h0 w0
  have c1321 : b334 → False := by
    intro h0
    have w0 : ¬b333 := fun hh => c1320 hh
    have w1 : ¬p89 := fun hh => c1232 hh
    exact c387 w1 w0 h0
  have c1322 : b487 → False := by
    intro h0
    have w0 : ¬p175 := fun hh => c1253 hh
    exact c870 h0 w0
  have c1323 : b522 → False := by
    intro h0
    have w0 : ¬p175 := fun hh => c1253 hh
    exact c987 h0 w0
  have c1324 : b488 → False := by
    intro h0
    have w0 : ¬b487 := fun hh => c1322 hh
    exact c874 h0 w0
  have c1325 : b523 → False := by
    intro h0
    have w0 : ¬b522 := fun hh => c1323 hh
    exact c990 h0 w0
  have c1326 : b489 → False := by
    intro h0
    have w0 : ¬b488 := fun hh => c1324 hh
    exact c877 h0 w0
  have c1327 : ¬p31 → False := by
    intro h0
    have w0 : ¬b215 := fun hh => c1280 hh
    have w1 : ¬p2 := fun hh => c1276 hh h0
    have w2 : ¬p1 := fun hh => c1279 hh h0
    exact c3 w0 w2 w1
  have c1328 : b240 → False := by
    intro h0
    have w0 : p31 := Classical.byContradiction (fun hh => c1327 hh)
    have w1 : p30 := Classical.byContradiction (fun hh => c1277 hh)
    exact c83 w1 w0 h0
  have c1329 : b359 → False := by
    intro h0
    have w0 : ¬b240 := fun hh => c1328 hh
    have w1 : b273 := Classical.byContradiction (fun hh => c1283 hh)
    have w2 : ¬b215 := fun hh => c1280 hh
    have w3 : p3 := Classical.byContradiction (fun hh => c467 hh w0 h0)
    have w4 : ¬b236 := fun hh => c186 w3 hh w1
    have w5 : ¬p20 := fun hh => c1212 w3 hh
    have w6 : p86 := Classical.byContradiction (fun hh => c1229 hh w3)
    have w7 : p83 := Classical.byContradiction (fun hh => c1273 w3 hh)
    have w8 : b358 := Classical.byContradiction (fun hh => c465 w3 hh h0)
    have w9 : ¬b217 := fun hh => c70 w4 hh
    have w10 : ¬p6 := fun hh => c1245 w5 hh
    have w11 : ¬b354 := fun hh => c448 hh w6
    have w12 : ¬b355 := fun hh => c452 hh w11
    have w13 : b357 := Classical.byContradiction (fun hh => c463 w8 w12 hh)
    have w14 : p4 := Classical.byContradiction (fun hh => c458 w13 hh)
    have w15 : b356 := Classical.byContradiction (fun hh => c459 w13 hh)
    have w16 : ¬b216 := fun hh => c9 w9 w14 hh
    have w17 : p104 := Classical.byContradiction (fun hh => c455 w7 hh w15)
    have w18 : ¬p5 := fun hh => c6 w16 hh w10
    have w19 : ¬p2 := fun hh => c1205 w17 hh
    have w20 : ¬p1 := fun hh => c1265 w3 w18 hh
    exact c3 w2 w20 w19
  have c1330 : b563 → False := by
    intro h0
    have w0 : ¬b359 := fun hh => c1329 hh
    have w1 : ¬b562 := fun hh => c1308 hh
    exact c1121 h0 w0 w1
  have c1331 : ¬p4 → b352 → False := by
    intro h0 h1
    have w0 : p48 := Classical.byContradiction (fun hh => c442 h1 hh)
    have w1 : p46 := Classical.byContradiction (fun hh => c1246 w0 hh)
    have w2 : p3 := Classical.byContradiction (fun hh => c1202 hh w1)
    have w3 : ¬b343 := fun hh => c414 hh w1
    have w4 : b351 := Classical.byContradiction (fun hh => c443 h1 hh)
    have w5 : ¬b350 := fun hh => c436 hh h0
    have w6 : p54 := Classical.byContradiction (fun hh => c1231 w2 h0 hh)
    have w7 : b346 := Classical.byContradiction (fun hh => c441 w4 hh w5)
    have w8 : ¬b344 := fun hh => c417 hh w6
    have w9 : b345 := Classical.byContradiction (fun hh => c424 w7 hh)
    have w10 : p49 := Classical.byContradiction (fun hh => c422 hh w8 w9)
    exact c420 w10 w3 w9
  have c1332 : b352 → False := by
    intro h0
    have w0 : b273 := Classical.byContradiction (fun hh => c1283 hh)
    have w1 : p48 := Classical.byContradiction (fun hh => c442 h0 hh)
    have w2 : b351 := Classical.byContradiction (fun hh => c443 h0 hh)
    have w3 : p46 := Classical.byContradiction (fun hh => c1246 w1 hh)
    have w4 : p3 := Classical.byContradiction (fun hh => c1202 hh w3)
    have w5 : ¬p6 := fun hh => c1203 w3 hh
    have w6 : ¬b236 := fun hh => c186 w4 hh w0
    have w7 : ¬b348 := fun hh => c430 hh w4
    have w8 : ¬b217 := fun hh => c70 w6 hh
    have w9 : p4 := Classical.byContradiction (fun hh => c1331 hh h0)
    have w10 : ¬b216 := fun hh => c9 w8 w9 hh
    have w11 : ¬p5 := fun hh => c6 w10 hh w5
    have w12 : ¬p8 := fun hh => c1176 w11 hh
    have w13 : ¬b346 := fun hh => c423 hh w12
    have w14 : b350 := Classical.byContradiction (fun hh => c441 w2 w13 hh)
    have w15 : b349 := Classical.byContradiction (fun hh => c437 w14 hh)
    have w16 : p59 := Classical.byContradiction (fun hh => c435 hh w7 w15)
    have w17 : b347 := Classical.byContradiction (fun hh => c433 w16 hh w15)
    have w18 : ¬p102 := fun hh => c1239 w9 w16 hh
    exact c426 w17 w18
  have c1333 : b564 → False := by
    intro h0
    have w0 : ¬b352 := fun hh => c1332 hh
    have w1 : ¬b563 := fun hh => c1330 hh
    exact c1124 h0 w0 w1
  have c1336 : ¬p1 → p60 → False := by
    intro h0 h1
    have w0 : ¬b215 := fun hh => c1280 hh
    have w1 : p2 := Classical.byContradiction (fun hh => c3 w0 h0 hh)
    exact c1262 h0 h1 w1
  have c1337 : p60 → ¬b454 → ¬p46 → ¬p3 → b456 → False := by
    intro h0 h1 h2 h3 h4
    have w0 : ¬p125 := fun hh => c1259 hh
    have w1 : ¬p43 := fun hh => c1256 hh
    have w2 : ¬p29 := fun hh => c1278 hh h2
    have w3 : ¬p127 := fun hh => c1264 hh h0
    have w4 : ¬b415 := fun hh => c639 hh w3
    have w5 : ¬b416 := fun hh => c645 w0 w4 hh
    have w6 : p1 := Classical.byContradiction (fun hh => c1336 hh h0)
    have w7 : ¬b241 := fun hh => c86 hh w6
    have w8 : p42 := Classical.byContradiction (fun hh => c1257 hh w6)
    have w9 : ¬b237 := fun hh => c75 hh w6 w2
    have w10 : ¬b420 := fun hh => c657 hh w7
    have w11 : ¬b253 := fun hh => c127 hh w8 w1
    have w12 : ¬b417 := fun hh => c647 w8 w5 hh
    have w13 : ¬b238 := fun hh => c77 hh w9
    have w14 : ¬b421 := fun hh => c660 hh w10
    have w15 : ¬b254 := fun hh => c129 hh w11
    have w16 : ¬b418 := fun hh => c651 hh w12
    have w17 : ¬b407 := fun hh => c616 hh w13 w15
    have w18 : ¬b419 := fun hh => c654 hh w16
    have w19 : ¬b408 := fun hh => c620 h3 w17 hh
    have w20 : ¬b422 := fun hh => c664 hh w18 w14
    have w21 : b455 := Classical.byContradiction (fun hh => c772 h4 w19 hh)
    have w22 : ¬b423 := fun hh => c668 h2 w20 hh
    exact c769 w21 w22 h1
  have c1338 : ¬p72 → False := by
    intro h0
    have w0 : ¬b215 := fun hh => c1280 hh
    have w1 : ¬p1 := fun hh => c1247 h0 hh
    have w2 : ¬p2 := fun hh => c1255 h0 hh
    exact c3 w0 w1 w2
  have c1339 : b292 → False := by
    intro h0
    have w0 : p72 := Classical.byContradiction (fun hh => c1338 hh)
    exact c250 h0 w0
  have c1340 : b293 → False := by
    intro h0
    have w0 : ¬b292 := fun hh => c1339 hh
    exact c253 h0 w0
  have c1341 : b294 → False := by
    intro h0
    have w0 : ¬b293 := fun hh => c1340 hh
    exact c256 h0 w0
  have c1342 : b435 → False := by
    intro h0
    have w0 : ¬p140 := fun hh => c1194 hh
    have w1 : p15 := Classical.byContradiction (fun hh => c705 h0 hh)
    have w2 : b434 := Classical.byContradiction (fun hh => c706 h0 hh)
    have w3 : ¬p142 := fun hh => c1195 hh w1
    have w4 : b433 := Classical.byContradiction (fun hh => c704 w0 hh w2)
    exact c698 w4 w3
  have c1343 : b438 → False := by
    intro h0
    have w0 : ¬b436 := fun hh => c1309 hh
    have w1 : p144 := Classical.byContradiction (fun hh => c715 h0 hh)
    have w2 : b437 := Classical.byContradiction (fun hh => c716 h0 hh)
    have w3 : p146 := Classical.byContradiction (fun hh => c1263 w1 hh)
    have w4 : p145 := Classical.byContradiction (fun hh => c714 hh w0 w2)
    exact c712 w4 w3 w2
  have c1344 : b439 → False := by
    intro h0
    have w0 : ¬b438 := fun hh => c1343 hh
    have w1 : ¬b435 := fun hh => c1342 hh
    exact c720 h0 w1 w0
  have c1345 : ¬p3 → ¬p48 → False := by
    intro h0 h1
    have w0 : b457 := Classical.byContradiction (fun hh => c1287 hh)
    have w1 : ¬b439 := fun hh => c1344 hh
    have w2 : ¬b308 := fun hh => c1282 hh
    have w3 : ¬b359 := fun hh => c1329 hh
    have w4 : ¬b352 := fun hh => c1332 hh
    have w5 : ¬b294 := fun hh => c1341 hh
    have w6 : ¬b310 := fun hh => c1293 hh
    have w7 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w8 : ¬p130 := fun hh => c1197 hh h1
    have w9 : ¬b440 := fun hh => c724 w8 w1 hh
    have w10 : ¬p100 := fun hh => c1213 hh h1
    have w11 : b456 := Classical.byContradiction (fun hh => c775 w0 w10 hh)
    have w12 : ¬b342 := fun hh => c410 hh h0
    have w13 : ¬b385 := fun hh => c548 hh h0
    have w14 : ¬b453 := fun hh => c761 hh h0
    have w15 : ¬p46 := fun hh => c1202 h0 hh
    have w16 : ¬b309 := fun hh => c307 w15 w2 hh
    have w17 : ¬b369 := fun hh => c497 hh w15
    have w18 : ¬b386 := fun hh => c553 hh w17 w13
    have w19 : ¬b454 := fun hh => c766 hh w9 w14
    have w20 : ¬b387 := fun hh => c556 hh w3 w18
    have w21 : ¬p60 := fun hh => c1337 hh w19 w15 h0 w11
    have w22 : ¬b388 := fun hh => c559 hh w4 w20
    have w23 : ¬b291 := fun hh => c246 hh w21
    have w24 : ¬b389 := fun hh => c562 hh w12 w22
    have w25 : ¬b295 := fun hh => c260 hh w23 w5
    have w26 : ¬b390 := fun hh => c565 hh w6 w24
    have w27 : ¬b296 := fun hh => c264 h1 w25 hh
    have w28 : ¬b391 := fun hh => c568 hh w16 w26
    exact c571 w7 w27 w28
  have c1346 : b289 → ¬b288 → p66 → False := by
    intro h0 h1 h2
    have w0 : ¬p65 := fun hh => c239 hh h2 h0
    exact c241 w0 h1 h0
  have c1347 : p41 → b551 → p67 → p63 → ¬p4 → p66 → b290 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have w0 : p62 := Classical.byContradiction (fun hh => c1223 hh)
    have w1 : p68 := Classical.byContradiction (fun hh => c1270 h0 hh h4)
    have w2 : ¬p7 := fun hh => c1275 hh h0 h4
    have w3 : ¬b288 := fun hh => c237 hh h2 w1
    have w4 : p19 := Classical.byContradiction (fun hh => c1192 w2 hh)
    have w5 : ¬b289 := fun hh => c1346 hh w3 h5
    have w6 : p61 := Classical.byContradiction (fun hh => c245 hh w5 h6)
    have w7 : b287 := Classical.byContradiction (fun hh => c243 w6 hh h6)
    have w8 : ¬p207 := fun hh => c1227 w6 hh
    have w9 : ¬p32 := fun hh => c232 hh w0 w7
    have w10 : b286 := Classical.byContradiction (fun hh => c234 w9 hh w7)
    have w11 : ¬b550 := fun hh => c1075 hh w8
    have w12 : ¬p64 := fun hh => c230 w10 h3 hh
    have w13 : p205 := Classical.byContradiction (fun hh => c1081 hh w11 h1)
    exact c1226 w12 w13 w4
  have c1348 : ¬p46 → b559 → ¬p48 → False := by
    intro h0 h1 h2
    have w0 : b457 := Classical.byContradiction (fun hh => c1287 hh)
    have w1 : b273 := Classical.byContradiction (fun hh => c1283 hh)
    have w2 : ¬b377 := fun hh => c1318 hh
    have w3 : ¬b334 := fun hh => c1321 hh
    have w4 : ¬b321 := fun hh => c1313 hh
    have w5 : ¬b317 := fun hh => c1298 hh
    have w6 : ¬b439 := fun hh => c1344 hh
    have w7 : ¬b308 := fun hh => c1282 hh
    have w8 : ¬b359 := fun hh => c1329 hh
    have w9 : ¬b352 := fun hh => c1332 hh
    have w10 : ¬b310 := fun hh => c1293 hh
    have w11 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w12 : ¬b294 := fun hh => c1341 hh
    have w13 : ¬p125 := fun hh => c1259 hh
    have w14 : p62 := Classical.byContradiction (fun hh => c1223 hh)
    have w15 : ¬p130 := fun hh => c1197 hh h2
    have w16 : ¬b440 := fun hh => c724 w15 w6 hh
    have w17 : p3 := Classical.byContradiction (fun hh => c1345 hh h2)
    have w18 : p83 := Classical.byContradiction (fun hh => c1273 w17 hh)
    have w19 : ¬b311 := fun hh => c312 hh w18
    have w20 : ¬b441 := fun hh => c726 hh w19
    have w21 : p118 := Classical.byContradiction (fun hh => c1267 w17 hh)
    have w22 : ¬b443 := fun hh => c731 hh w21
    have w23 : ¬b444 := fun hh => c735 hh w22
    have w24 : ¬b445 := fun hh => c738 hh w23
    have w25 : p116 := Classical.byContradiction (fun hh => c1272 w17 hh)
    have w26 : ¬b447 := fun hh => c743 hh w25
    have w27 : ¬b448 := fun hh => c747 hh w26
    have w28 : ¬b449 := fun hh => c750 hh w27
    have w29 : ¬b450 := fun hh => c753 hh w28
    have w30 : ¬b451 := fun hh => c757 hh w24 w29
    have w31 : ¬b452 := fun hh => c760 hh w20 w30
    have w32 : ¬b453 := fun hh => c762 hh w31
    have w33 : ¬b454 := fun hh => c766 hh w16 w32
    have w34 : ¬b312 := fun hh => c315 hh w19
    have w35 : ¬b313 := fun hh => c318 hh w34
    have w36 : p86 := Classical.byContradiction (fun hh => c1229 hh w17)
    have w37 : ¬b324 := fun hh => c353 w36 w4 hh
    have w38 : ¬b325 := fun hh => c357 hh w37
    have w39 : ¬b326 := fun hh => c360 hh w38
    have w40 : p88 := Classical.byContradiction (fun hh => c1243 hh w17)
    have w41 : ¬b336 := fun hh => c392 w40 w3 hh
    have w42 : ¬b337 := fun hh => c396 hh w41
    have w43 : ¬b338 := fun hh => c399 hh w42
    have w44 : ¬b339 := fun hh => c403 hh w39 w43
    have w45 : ¬b340 := fun hh => c406 hh w5 w44
    have w46 : ¬b341 := fun hh => c409 hh w35 w45
    have w47 : ¬b342 := fun hh => c411 hh w46
    have w48 : ¬b379 := fun hh => c530 w36 w2 hh
    have w49 : ¬b380 := fun hh => c534 hh w48
    have w50 : ¬b381 := fun hh => c536 hh w18
    have w51 : ¬b382 := fun hh => c540 hh w50
    have w52 : ¬b383 := fun hh => c543 hh w51
    have w53 : ¬b384 := fun hh => c547 hh w49 w52
    have w54 : ¬b385 := fun hh => c549 hh w53
    have w55 : ¬p20 := fun hh => c1212 w17 hh
    have w56 : ¬p6 := fun hh => c1245 w55 hh
    have w57 : ¬b236 := fun hh => c186 w17 hh w1
    have w58 : ¬b217 := fun hh => c70 w57 hh
    have w59 : ¬p100 := fun hh => c1213 hh h2
    have w60 : b456 := Classical.byContradiction (fun hh => c775 w0 w59 hh)
    have w61 : ¬b309 := fun hh => c307 h0 w7 hh
    have w62 : ¬b369 := fun hh => c497 hh h0
    have w63 : ¬b386 := fun hh => c553 hh w62 w54
    have w64 : ¬b387 := fun hh => c556 hh w8 w63
    have w65 : ¬b388 := fun hh => c559 hh w9 w64
    have w66 : ¬b389 := fun hh => c562 hh w47 w65
    have w67 : ¬b390 := fun hh => c565 hh w10 w66
    have w68 : ¬b391 := fun hh => c568 hh w61 w67
    have w69 : b296 := Classical.byContradiction (fun hh => c571 w11 hh w68)
    have w70 : b295 := Classical.byContradiction (fun hh => c264 h2 hh w69)
    have w71 : b291 := Classical.byContradiction (fun hh => c260 w70 hh w12)
    have w72 : p60 := Classical.byContradiction (fun hh => c246 w71 hh)
    have w73 : b290 := Classical.byContradiction (fun hh => c247 w71 hh)
    have w74 : p66 := Classical.byContradiction (fun hh => c1184 hh w72)
    have w75 : ¬p70 := fun hh => c1248 hh w72
    have w76 : ¬p127 := fun hh => c1264 hh w72
    have w77 : p1 := Classical.byContradiction (fun hh => c1336 hh w72)
    have w78 : ¬b557 := fun hh => c1100 hh w75
    have w79 : ¬b415 := fun hh => c639 hh w76
    have w80 : ¬b241 := fun hh => c86 hh w77
    have w81 : p42 := Classical.byContradiction (fun hh => c1257 hh w77)
    have w82 : p5 := Classical.byContradiction (fun hh => c1265 w17 hh w77)
    have w83 : ¬b558 := fun hh => c1104 hh w78
    have w84 : ¬b416 := fun hh => c645 w13 w79 hh
    have w85 : ¬b420 := fun hh => c657 hh w80
    have w86 : ¬b417 := fun hh => c647 w81 w84 hh
    have w87 : ¬b393 := fun hh => c574 hh w18 w82
    have w88 : b216 := Classical.byContradiction (fun hh => c6 hh w82 w56)
    have w89 : b553 := Classical.byContradiction (fun hh => c1108 h1 hh w83)
    have w90 : ¬b421 := fun hh => c660 hh w85
    have w91 : ¬b418 := fun hh => c651 hh w86
    have w92 : ¬b394 := fun hh => c577 hh h2 w87
    have w93 : ¬p4 := fun hh => c9 w58 hh w88
    have w94 : b552 := Classical.byContradiction (fun hh => c1087 w89 hh)
    have w95 : ¬b419 := fun hh => c654 hh w91
    have w96 : ¬b395 := fun hh => c579 hh w92
    have w97 : p8 := Classical.byContradiction (fun hh => c1182 hh w93)
    have w98 : p63 := Classical.byContradiction (fun hh => c1271 w17 w72 w93 hh)
    have w99 : p67 := Classical.byContradiction (fun hh => c1266 w17 hh w72 w93)
    have w100 : ¬b422 := fun hh => c664 hh w95 w90
    have w101 : p154 := Classical.byContradiction (fun hh => c1168 hh w72 w97)
    have w102 : ¬b423 := fun hh => c668 h0 w100 hh
    have w103 : b551 := Classical.byContradiction (fun hh => c1083 w101 hh w94)
    have w104 : ¬b455 := fun hh => c769 hh w102 w33
    have w105 : b408 := Classical.byContradiction (fun hh => c772 w60 hh w104)
    have w106 : b406 := Classical.byContradiction (fun hh => c618 w17 hh w105)
    have w107 : b405 := Classical.byContradiction (fun hh => c613 w106 w96 hh)
    have w108 : ¬p41 := fun hh => c1347 hh w103 w99 w98 w93 w74 w73
    have w109 : ¬b400 := fun hh => c593 hh w108
    have w110 : b404 := Classical.byContradiction (fun hh => c610 w107 w109 hh)
    have w111 : p19 := Classical.byContradiction (fun hh => c605 w110 hh)
    have w112 : p68 := Classical.byContradiction (fun hh => c1269 w111 hh)
    have w113 : ¬b288 := fun hh => c237 hh w99 w112
    have w114 : ¬b289 := fun hh => c1346 hh w113 w74
    have w115 : p61 := Classical.byContradiction (fun hh => c245 hh w114 w73)
    have w116 : b287 := Classical.byContradiction (fun hh => c243 w115 hh w73)
    have w117 : ¬p207 := fun hh => c1227 w115 hh
    have w118 : ¬p32 := fun hh => c232 hh w14 w116
    have w119 : ¬b550 := fun hh => c1075 hh w117
    have w120 : b286 := Classical.byContradiction (fun hh => c234 w118 hh w116)
    have w121 : p205 := Classical.byContradiction (fun hh => c1081 hh w119 w103)
    have w122 : ¬p64 := fun hh => c230 w120 w98 hh
    exact c1226 w122 w121 w111
  have c1350 : b290 → b405 → b551 → p46 → p67 → p63 → ¬p4 → p66 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have w0 : p62 := Classical.byContradiction (fun hh => c1223 hh)
    have w1 : ¬p41 := fun hh => c1347 hh h2 h4 h5 h6 h7 h0
    have w2 : ¬b400 := fun hh => c593 hh w1
    have w3 : b404 := Classical.byContradiction (fun hh => c610 h1 w2 hh)
    have w4 : p19 := Classical.byContradiction (fun hh => c605 w3 hh)
    have w5 : p61 := Classical.byContradiction (fun hh => c1220 hh h3 w4)
    have w6 : b287 := Classical.byContradiction (fun hh => c243 w5 hh h0)
    have w7 : ¬p207 := fun hh => c1227 w5 hh
    have w8 : ¬p32 := fun hh => c232 hh w0 w6
    have w9 : ¬b550 := fun hh => c1075 hh w7
    have w10 : b286 := Classical.byContradiction (fun hh => c234 w8 hh w6)
    have w11 : p205 := Classical.byContradiction (fun hh => c1081 hh w9 h2)
    have w12 : ¬p64 := fun hh => c230 w10 h5 hh
    exact c1226 w12 w11 w4
  have c1351 : p3 → p60 → b560 → False := by
    intro h0 h1 h2
    have w0 : b273 := Classical.byContradiction (fun hh => c1283 hh)
    have w1 : ¬b321 := fun hh => c1313 hh
    have w2 : ¬b377 := fun hh => c1318 hh
    have w3 : ¬b317 := fun hh => c1298 hh
    have w4 : ¬b439 := fun hh => c1344 hh
    have w5 : b457 := Classical.byContradiction (fun hh => c1287 hh)
    have w6 : ¬b297 := fun hh => c1312 hh
    have w7 : ¬b294 := fun hh => c1341 hh
    have w8 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w9 : ¬b310 := fun hh => c1293 hh
    have w10 : ¬b352 := fun hh => c1332 hh
    have w11 : ¬b359 := fun hh => c1329 hh
    have w12 : ¬p70 := fun hh => c1248 hh h1
    have w13 : ¬b557 := fun hh => c1100 hh w12
    have w14 : ¬b558 := fun hh => c1104 hh w13
    have w15 : ¬b338 := fun hh => c398 hh w12
    have w16 : p1 := Classical.byContradiction (fun hh => c1336 hh h1)
    have w17 : p66 := Classical.byContradiction (fun hh => c1184 hh h1)
    have w18 : ¬b236 := fun hh => c186 h0 hh w0
    have w19 : ¬p20 := fun hh => c1212 h0 hh
    have w20 : p86 := Classical.byContradiction (fun hh => c1229 hh h0)
    have w21 : p118 := Classical.byContradiction (fun hh => c1267 h0 hh)
    have w22 : p116 := Classical.byContradiction (fun hh => c1272 h0 hh)
    have w23 : p83 := Classical.byContradiction (fun hh => c1273 h0 hh)
    have w24 : p5 := Classical.byContradiction (fun hh => c1265 h0 hh w16)
    have w25 : ¬b217 := fun hh => c70 w18 hh
    have w26 : ¬p6 := fun hh => c1245 w19 hh
    have w27 : ¬b324 := fun hh => c353 w20 w1 hh
    have w28 : ¬b379 := fun hh => c530 w20 w2 hh
    have w29 : ¬b443 := fun hh => c731 hh w21
    have w30 : ¬b447 := fun hh => c743 hh w22
    have w31 : ¬b311 := fun hh => c312 hh w23
    have w32 : ¬b381 := fun hh => c536 hh w23
    have w33 : ¬b393 := fun hh => c574 hh w23 w24
    have w34 : b216 := Classical.byContradiction (fun hh => c6 hh w24 w26)
    have w35 : ¬b325 := fun hh => c357 hh w27
    have w36 : ¬b380 := fun hh => c534 hh w28
    have w37 : ¬b444 := fun hh => c735 hh w29
    have w38 : ¬b448 := fun hh => c747 hh w30
    have w39 : ¬b312 := fun hh => c315 hh w31
    have w40 : ¬b441 := fun hh => c726 hh w31
    have w41 : ¬b382 := fun hh => c540 hh w32
    have w42 : ¬p4 := fun hh => c9 w25 hh w34
    have w43 : ¬b326 := fun hh => c360 hh w35
    have w44 : ¬b445 := fun hh => c738 hh w37
    have w45 : ¬b449 := fun hh => c750 hh w38
    have w46 : ¬b313 := fun hh => c318 hh w39
    have w47 : ¬b383 := fun hh => c543 hh w41
    have w48 : ¬b306 := fun hh => c295 hh w42
    have w49 : ¬b367 := fun hh => c491 hh w42
    have w50 : p8 := Classical.byContradiction (fun hh => c1182 hh w42)
    have w51 : p54 := Classical.byContradiction (fun hh => c1231 h0 w42 hh)
    have w52 : p63 := Classical.byContradiction (fun hh => c1271 h0 h1 w42 hh)
    have w53 : p67 := Classical.byContradiction (fun hh => c1266 h0 hh h1 w42)
    have w54 : ¬b339 := fun hh => c403 hh w43 w15
    have w55 : ¬b450 := fun hh => c753 hh w45
    have w56 : ¬b384 := fun hh => c547 hh w36 w47
    have w57 : p154 := Classical.byContradiction (fun hh => c1168 hh h1 w50)
    have w58 : ¬b547 := fun hh => c1067 hh w51
    have w59 : ¬b340 := fun hh => c406 hh w3 w54
    have w60 : ¬b451 := fun hh => c757 hh w44 w55
    have w61 : ¬b385 := fun hh => c549 hh w56
    have w62 : ¬b548 := fun hh => c1070 hh w58
    have w63 : ¬b341 := fun hh => c409 hh w46 w59
    have w64 : ¬b452 := fun hh => c760 hh w40 w60
    have w65 : ¬b549 := fun hh => c1073 hh w62
    have w66 : ¬b342 := fun hh => c411 hh w63
    have w67 : ¬b453 := fun hh => c762 hh w64
    have w68 : ¬p48 := fun hh => c1110 hh w65 h2
    have w69 : ¬p130 := fun hh => c1197 hh w68
    have w70 : ¬p100 := fun hh => c1213 hh w68
    have w71 : b559 := Classical.byContradiction (fun hh => c1112 w68 hh h2)
    have w72 : ¬b394 := fun hh => c577 hh w68 w33
    have w73 : ¬b440 := fun hh => c724 w69 w4 hh
    have w74 : b456 := Classical.byContradiction (fun hh => c775 w5 w70 hh)
    have w75 : p46 := Classical.byContradiction (fun hh => c1348 hh w71 w68)
    have w76 : b553 := Classical.byContradiction (fun hh => c1108 w71 hh w14)
    have w77 : ¬b395 := fun hh => c579 hh w72
    have w78 : ¬b454 := fun hh => c766 hh w73 w67
    have w79 : p80 := Classical.byContradiction (fun hh => c1234 hh w75)
    have w80 : b552 := Classical.byContradiction (fun hh => c1087 w76 hh)
    have w81 : ¬b305 := fun hh => c293 hh w79
    have w82 : p73 := Classical.byContradiction (fun hh => c1175 hh w79)
    have w83 : b551 := Classical.byContradiction (fun hh => c1083 w57 hh w80)
    have w84 : ¬b409 := fun hh => c622 hh w81
    have w85 : ¬b303 := fun hh => c286 w82 w6 hh
    have w86 : p122 := Classical.byContradiction (fun hh => c1215 w82 hh)
    have w87 : ¬b304 := fun hh => c290 hh w85
    have w88 : ¬b411 := fun hh => c627 hh w86
    have w89 : ¬b307 := fun hh => c300 hh w87 w48
    have w90 : ¬b412 := fun hh => c631 hh w88
    have w91 : ¬b309 := fun hh => c305 w75 w89 hh
    have w92 : ¬b413 := fun hh => c634 hh w90
    have w93 : ¬b414 := fun hh => c638 hh w84 w92
    have w94 : ¬b423 := fun hh => c666 w75 w93 hh
    have w95 : ¬b455 := fun hh => c769 hh w94 w78
    have w96 : b408 := Classical.byContradiction (fun hh => c772 w74 hh w95)
    have w97 : b406 := Classical.byContradiction (fun hh => c618 h0 hh w96)
    have w98 : b405 := Classical.byContradiction (fun hh => c613 w97 w77 hh)
    have w99 : ¬b290 := fun hh => c1350 hh w98 w83 w75 w53 w52 w42 w17
    have w100 : ¬b291 := fun hh => c247 hh w99
    have w101 : ¬b295 := fun hh => c260 hh w100 w7
    have w102 : ¬b296 := fun hh => c264 w68 w101 hh
    have w103 : b391 := Classical.byContradiction (fun hh => c571 w8 w102 hh)
    have w104 : b390 := Classical.byContradiction (fun hh => c568 w103 w91 hh)
    have w105 : b389 := Classical.byContradiction (fun hh => c565 w104 w9 hh)
    have w106 : b388 := Classical.byContradiction (fun hh => c562 w105 w66 hh)
    have w107 : b387 := Classical.byContradiction (fun hh => c559 w106 w10 hh)
    have w108 : b386 := Classical.byContradiction (fun hh => c556 w107 w11 hh)
    have w109 : b369 := Classical.byContradiction (fun hh => c553 w108 hh w61)
    have w110 : b368 := Classical.byContradiction (fun hh => c498 w109 hh)
    have w111 : b363 := Classical.byContradiction (fun hh => c496 w110 hh w49)
    have w112 : b362 := Classical.byContradiction (fun hh => c479 w111 hh)
    have w113 : b360 := Classical.byContradiction (fun hh => c475 w82 hh w112)
    have w114 : p38 := Classical.byContradiction (fun hh => c468 w113 hh)
    have w115 : ¬p19 := fun hh => c1214 w114 hh
    have w116 : ¬p41 := fun hh => c1217 w114 hh w16
    have w117 : ¬b404 := fun hh => c605 hh w115
    have w118 : ¬b400 := fun hh => c593 hh w116
    exact c610 w98 w118 w117
  have c1352 : ¬p3 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c1202 h0 hh
    have w1 : p48 := Classical.byContradiction (fun hh => c1345 h0 hh)
    exact c1246 w1 w0
  have c1353 : b236 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w1 : b273 := Classical.byContradiction (fun hh => c1283 hh)
    exact c186 w0 h0 w1
  have c1362 : b516 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c966 h0 w0
  have c1367 : p199 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1178 w0 h0
  have c1368 : ¬p202 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1179 w0 h0
  have c1369 : p20 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1212 w0 h0
  have c1370 : ¬p86 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1229 h0 w0
  have c1371 : ¬p88 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1243 h0 w0
  have c1372 : ¬p118 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1267 w0 h0
  have c1373 : ¬p116 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1272 w0 h0
  have c1374 : ¬p83 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    exact c1273 w0 h0
  have c1376 : b217 → False := by
    intro h0
    have w0 : ¬b236 := fun hh => c1353 hh
    exact c70 w0 h0
  have c1378 : b538 → False := by
    intro h0
    have w0 : p202 := Classical.byContradiction (fun hh => c1368 hh)
    exact c1036 h0 w0
  have c1380 : p6 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c1369 hh
    exact c1245 w0 h0
  have c1381 : b324 → False := by
    intro h0
    have w0 : p86 := Classical.byContradiction (fun hh => c1370 hh)
    have w1 : ¬b321 := fun hh => c1313 hh
    exact c353 w0 w1 h0
  have c1383 : b379 → False := by
    intro h0
    have w0 : p86 := Classical.byContradiction (fun hh => c1370 hh)
    have w1 : ¬b377 := fun hh => c1318 hh
    exact c530 w0 w1 h0
  have c1384 : b336 → False := by
    intro h0
    have w0 : p88 := Classical.byContradiction (fun hh => c1371 hh)
    have w1 : ¬b334 := fun hh => c1321 hh
    exact c392 w0 w1 h0
  have c1385 : b443 → False := by
    intro h0
    have w0 : p118 := Classical.byContradiction (fun hh => c1372 hh)
    exact c731 h0 w0
  have c1386 : b447 → False := by
    intro h0
    have w0 : p116 := Classical.byContradiction (fun hh => c1373 hh)
    exact c743 h0 w0
  have c1387 : b311 → False := by
    intro h0
    have w0 : p83 := Classical.byContradiction (fun hh => c1374 hh)
    exact c312 h0 w0
  have c1388 : b381 → False := by
    intro h0
    have w0 : p83 := Classical.byContradiction (fun hh => c1374 hh)
    exact c536 h0 w0
  have c1393 : b539 → False := by
    intro h0
    have w0 : ¬b538 := fun hh => c1378 hh
    have w1 : ¬p199 := fun hh => c1367 hh
    exact c1041 w1 w0 h0
  have c1394 : b325 → False := by
    intro h0
    have w0 : ¬b324 := fun hh => c1381 hh
    exact c357 h0 w0
  have c1395 : b380 → False := by
    intro h0
    have w0 : ¬b379 := fun hh => c1383 hh
    exact c534 h0 w0
  have c1396 : b337 → False := by
    intro h0
    have w0 : ¬b336 := fun hh => c1384 hh
    exact c396 h0 w0
  have c1397 : b444 → False := by
    intro h0
    have w0 : ¬b443 := fun hh => c1385 hh
    exact c735 h0 w0
  have c1398 : b448 → False := by
    intro h0
    have w0 : ¬b447 := fun hh => c1386 hh
    exact c747 h0 w0
  have c1399 : b312 → False := by
    intro h0
    have w0 : ¬b311 := fun hh => c1387 hh
    exact c315 h0 w0
  have c1400 : b441 → False := by
    intro h0
    have w0 : ¬b311 := fun hh => c1387 hh
    exact c726 h0 w0
  have c1401 : b382 → False := by
    intro h0
    have w0 : ¬b381 := fun hh => c1388 hh
    exact c540 h0 w0
  have c1402 : b338 → False := by
    intro h0
    have w0 : ¬b337 := fun hh => c1396 hh
    exact c399 h0 w0
  have c1403 : b445 → False := by
    intro h0
    have w0 : ¬b444 := fun hh => c1397 hh
    exact c738 h0 w0
  have c1404 : b449 → False := by
    intro h0
    have w0 : ¬b448 := fun hh => c1398 hh
    exact c750 h0 w0
  have c1405 : b383 → False := by
    intro h0
    have w0 : ¬b382 := fun hh => c1401 hh
    exact c543 h0 w0
  have c1406 : b450 → False := by
    intro h0
    have w0 : ¬b449 := fun hh => c1404 hh
    exact c753 h0 w0
  have c1407 : b384 → False := by
    intro h0
    have w0 : ¬b383 := fun hh => c1405 hh
    have w1 : ¬b380 := fun hh => c1395 hh
    exact c547 h0 w1 w0
  have c1408 : b451 → False := by
    intro h0
    have w0 : ¬b450 := fun hh => c1406 hh
    have w1 : ¬b445 := fun hh => c1403 hh
    exact c757 h0 w1 w0
  have c1409 : b385 → False := by
    intro h0
    have w0 : ¬b384 := fun hh => c1407 hh
    exact c549 h0 w0
  have c1410 : b452 → False := by
    intro h0
    have w0 : ¬b451 := fun hh => c1408 hh
    have w1 : ¬b441 := fun hh => c1400 hh
    exact c760 h0 w1 w0
  have c1411 : b453 → False := by
    intro h0
    have w0 : ¬b452 := fun hh => c1410 hh
    exact c762 h0 w0
  have c1412 : ¬p48 → b560 → False := by
    intro h0 h1
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w1 : ¬p60 := fun hh => c1351 w0 hh h1
    have w2 : ¬b553 := fun hh => c1086 hh w1
    have w3 : b559 := Classical.byContradiction (fun hh => c1112 h0 hh h1)
    have w4 : p46 := Classical.byContradiction (fun hh => c1348 hh w3 h0)
    have w5 : b558 := Classical.byContradiction (fun hh => c1108 w3 w2 hh)
    have w6 : ¬p70 := fun hh => c1174 w4 hh h0
    have w7 : b557 := Classical.byContradiction (fun hh => c1104 w5 hh)
    exact c1100 w7 w6
  have c1413 : b560 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c1412 hh h0)
    have w1 : p46 := Classical.byContradiction (fun hh => c1246 w0 hh)
    have w2 : b549 := Classical.byContradiction (fun hh => c1110 w0 hh h0)
    have w3 : ¬p58 := fun hh => c1236 hh w1
    exact c1072 w2 w3
  have c1414 : b326 → False := by
    intro h0
    have w0 : ¬b325 := fun hh => c1394 hh
    exact c360 h0 w0
  have c1415 : b313 → False := by
    intro h0
    have w0 : ¬b312 := fun hh => c1399 hh
    exact c318 h0 w0
  have c1416 : b339 → False := by
    intro h0
    have w0 : ¬b338 := fun hh => c1402 hh
    have w1 : ¬b326 := fun hh => c1414 hh
    exact c403 h0 w1 w0
  have c1417 : b565 → False := by
    intro h0
    have w0 : ¬b560 := fun hh => c1413 hh
    have w1 : ¬b564 := fun hh => c1333 hh
    exact c1127 h0 w0 w1
  have c1418 : b340 → False := by
    intro h0
    have w0 : ¬b339 := fun hh => c1416 hh
    have w1 : ¬b317 := fun hh => c1298 hh
    exact c406 h0 w1 w0
  have c1419 : b341 → False := by
    intro h0
    have w0 : ¬b340 := fun hh => c1418 hh
    have w1 : ¬b313 := fun hh => c1415 hh
    exact c409 h0 w1 w0
  have c1420 : b342 → False := by
    intro h0
    have w0 : ¬b341 := fun hh => c1419 hh
    exact c411 h0 w0
  have c1421 : p48 → b546 → False := by
    intro h0 h1
    have w0 : ¬b297 := fun hh => c1312 hh
    have w1 : ¬b539 := fun hh => c1393 hh
    have w2 : ¬b489 := fun hh => c1326 hh
    have w3 : ¬b385 := fun hh => c1409 hh
    have w4 : ¬b359 := fun hh => c1329 hh
    have w5 : ¬b352 := fun hh => c1332 hh
    have w6 : ¬b342 := fun hh => c1420 hh
    have w7 : ¬b310 := fun hh => c1293 hh
    have w8 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w9 : ¬b275 := fun hh => c1319 hh
    have w10 : ¬p50 := fun hh => c1241 hh
    have w11 : p46 := Classical.byContradiction (fun hh => c1065 hh w2 h1)
    have w12 : p80 := Classical.byContradiction (fun hh => c1234 hh w11)
    have w13 : b545 := Classical.byContradiction (fun hh => c1063 w11 hh h1)
    have w14 : b543 := Classical.byContradiction (fun hh => c1059 w12 hh w13)
    have w15 : ¬p198 := fun hh => c1052 hh w1 w14
    have w16 : b542 := Classical.byContradiction (fun hh => c1054 w15 hh w14)
    have w17 : p177 := Classical.byContradiction (fun hh => c1048 w16 hh)
    have w18 : ¬p47 := fun hh => c1177 w17 hh
    have w19 : ¬b364 := fun hh => c481 hh w18
    have w20 : ¬b366 := fun hh => c488 w12 w19 hh
    have w21 : ¬b367 := fun hh => c492 hh w20
    have w22 : ¬b305 := fun hh => c293 hh w12
    have w23 : ¬b306 := fun hh => c296 hh w22
    have w24 : p73 := Classical.byContradiction (fun hh => c1175 hh w12)
    have w25 : ¬b303 := fun hh => c286 w24 w0 hh
    have w26 : ¬b304 := fun hh => c290 hh w25
    have w27 : ¬b307 := fun hh => c300 hh w26 w23
    have w28 : ¬b309 := fun hh => c305 w11 w27 hh
    have w29 : ¬p58 := fun hh => c1236 hh w11
    have w30 : ¬b283 := fun hh => c219 hh w29
    have w31 : ¬b284 := fun hh => c223 hh w30
    have w32 : ¬b360 := fun hh => c469 hh h0
    have w33 : ¬b351 := fun hh => c444 w5 h0 hh
    have w34 : ¬b362 := fun hh => c475 w24 w32 hh
    have w35 : ¬b346 := fun hh => c439 w33 hh
    have w36 : ¬b363 := fun hh => c479 hh w34
    have w37 : ¬b368 := fun hh => c496 hh w36 w21
    have w38 : ¬b369 := fun hh => c498 hh w37
    have w39 : ¬b386 := fun hh => c553 hh w38 w3
    have w40 : ¬b387 := fun hh => c556 hh w4 w39
    have w41 : ¬b388 := fun hh => c559 hh w5 w40
    have w42 : ¬b389 := fun hh => c562 hh w6 w41
    have w43 : ¬b390 := fun hh => c565 hh w7 w42
    have w44 : ¬b391 := fun hh => c568 hh w28 w43
    have w45 : b296 := Classical.byContradiction (fun hh => c571 w8 hh w44)
    have w46 : b285 := Classical.byContradiction (fun hh => c262 h0 hh w45)
    have w47 : b282 := Classical.byContradiction (fun hh => c227 w46 hh w31)
    have w48 : p8 := Classical.byContradiction (fun hh => c216 w47 hh)
    have w49 : b281 := Classical.byContradiction (fun hh => c217 w47 hh)
    have w50 : ¬b345 := fun hh => c425 w35 w48 hh
    have w51 : ¬p49 := fun hh => c213 hh w9 w49
    have w52 : b280 := Classical.byContradiction (fun hh => c215 w51 hh w49)
    have w53 : ¬b344 := fun hh => c421 w51 hh w50
    have w54 : p54 := Classical.byContradiction (fun hh => c418 w53 w10 hh)
    have w55 : ¬b276 := fun hh => c196 hh w54
    have w56 : ¬b279 := fun hh => c205 hh w54
    have w57 : ¬b277 := fun hh => c199 hh w55
    have w58 : p52 := Classical.byContradiction (fun hh => c211 hh w56 w52)
    exact c209 w58 w57 w52
  have c1422 : p5 → b546 → False := by
    intro h0 h1
    have w0 : ¬b539 := fun hh => c1393 hh
    have w1 : ¬b439 := fun hh => c1344 hh
    have w2 : ¬b453 := fun hh => c1411 hh
    have w3 : ¬b489 := fun hh => c1326 hh
    have w4 : b457 := Classical.byContradiction (fun hh => c1287 hh)
    have w5 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w6 : p83 := Classical.byContradiction (fun hh => c1374 hh)
    have w7 : ¬p6 := fun hh => c1380 hh
    have w8 : ¬b217 := fun hh => c1376 hh
    have w9 : ¬p48 := fun hh => c1421 hh h1
    have w10 : ¬p100 := fun hh => c1213 hh w9
    have w11 : b456 := Classical.byContradiction (fun hh => c775 w4 w10 hh)
    have w12 : p46 := Classical.byContradiction (fun hh => c1065 hh w3 h1)
    have w13 : p80 := Classical.byContradiction (fun hh => c1234 hh w12)
    have w14 : ¬b305 := fun hh => c293 hh w13
    have w15 : ¬b409 := fun hh => c622 hh w14
    have w16 : p73 := Classical.byContradiction (fun hh => c1175 hh w13)
    have w17 : p122 := Classical.byContradiction (fun hh => c1215 w16 hh)
    have w18 : ¬b411 := fun hh => c627 hh w17
    have w19 : ¬b412 := fun hh => c631 hh w18
    have w20 : ¬b413 := fun hh => c634 hh w19
    have w21 : ¬b414 := fun hh => c638 hh w15 w20
    have w22 : ¬b423 := fun hh => c666 w12 w21 hh
    have w23 : ¬p130 := fun hh => c1197 hh w9
    have w24 : ¬b440 := fun hh => c724 w23 w1 hh
    have w25 : ¬b454 := fun hh => c766 hh w24 w2
    have w26 : ¬b455 := fun hh => c769 hh w22 w25
    have w27 : b408 := Classical.byContradiction (fun hh => c772 w11 hh w26)
    have w28 : b406 := Classical.byContradiction (fun hh => c618 w5 hh w27)
    have w29 : b545 := Classical.byContradiction (fun hh => c1063 w12 hh h1)
    have w30 : b543 := Classical.byContradiction (fun hh => c1059 w13 hh w29)
    have w31 : ¬p198 := fun hh => c1052 hh w0 w30
    have w32 : b542 := Classical.byContradiction (fun hh => c1054 w31 hh w30)
    have w33 : b541 := Classical.byContradiction (fun hh => c1049 w32 hh)
    have w34 : b540 := Classical.byContradiction (fun hh => c1046 w33 hh)
    have w35 : ¬p112 := fun hh => c1043 w34 hh
    have w36 : ¬p19 := fun hh => c1221 hh w35
    have w37 : p7 := Classical.byContradiction (fun hh => c1192 hh w36)
    have w38 : ¬b404 := fun hh => c605 hh w36
    have w39 : ¬b393 := fun hh => c574 hh w6 h0
    have w40 : b216 := Classical.byContradiction (fun hh => c6 hh h0 w7)
    have w41 : ¬b394 := fun hh => c577 hh w9 w39
    have w42 : ¬p4 := fun hh => c9 w8 hh w40
    have w43 : ¬b395 := fun hh => c579 hh w41
    have w44 : ¬p41 := fun hh => c1275 w37 hh w42
    have w45 : b405 := Classical.byContradiction (fun hh => c613 w28 w43 hh)
    have w46 : ¬b400 := fun hh => c593 hh w44
    exact c610 w45 w46 w38
  have c1423 : b546 → p46 → False := by
    intro h0 h1
    have w0 : ¬b310 := fun hh => c1293 hh
    have w1 : ¬b342 := fun hh => c1420 hh
    have w2 : ¬b352 := fun hh => c1332 hh
    have w3 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w4 : ¬b359 := fun hh => c1329 hh
    have w5 : ¬b385 := fun hh => c1409 hh
    have w6 : ¬b294 := fun hh => c1341 hh
    have w7 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w8 : ¬b297 := fun hh => c1312 hh
    have w9 : ¬b539 := fun hh => c1393 hh
    have w10 : b545 := Classical.byContradiction (fun hh => c1063 h1 hh h0)
    have w11 : p80 := Classical.byContradiction (fun hh => c1234 hh h1)
    have w12 : b543 := Classical.byContradiction (fun hh => c1059 w11 hh w10)
    have w13 : ¬b305 := fun hh => c293 hh w11
    have w14 : p73 := Classical.byContradiction (fun hh => c1175 hh w11)
    have w15 : ¬p198 := fun hh => c1052 hh w9 w12
    have w16 : ¬b306 := fun hh => c296 hh w13
    have w17 : ¬b303 := fun hh => c286 w14 w8 hh
    have w18 : b542 := Classical.byContradiction (fun hh => c1054 w15 hh w12)
    have w19 : ¬b304 := fun hh => c290 hh w17
    have w20 : p177 := Classical.byContradiction (fun hh => c1048 w18 hh)
    have w21 : ¬b307 := fun hh => c300 hh w19 w16
    have w22 : ¬p47 := fun hh => c1177 w20 hh
    have w23 : ¬b309 := fun hh => c305 h1 w21 hh
    have w24 : ¬b364 := fun hh => c481 hh w22
    have w25 : ¬b366 := fun hh => c488 w11 w24 hh
    have w26 : ¬b367 := fun hh => c492 hh w25
    have w27 : ¬p48 := fun hh => c1421 hh h0
    have w28 : ¬p5 := fun hh => c1422 hh h0
    have w29 : ¬p8 := fun hh => c1176 w28 hh
    have w30 : ¬p1 := fun hh => c1265 w7 w28 hh
    have w31 : ¬b363 := fun hh => c478 hh w29
    have w32 : ¬p60 := fun hh => c1336 w30 hh
    have w33 : ¬b368 := fun hh => c496 hh w31 w26
    have w34 : ¬b291 := fun hh => c246 hh w32
    have w35 : ¬b369 := fun hh => c498 hh w33
    have w36 : ¬b295 := fun hh => c260 hh w34 w6
    have w37 : ¬b386 := fun hh => c553 hh w35 w5
    have w38 : ¬b296 := fun hh => c264 w27 w36 hh
    have w39 : ¬b387 := fun hh => c556 hh w4 w37
    have w40 : b391 := Classical.byContradiction (fun hh => c571 w3 w38 hh)
    have w41 : ¬b388 := fun hh => c559 hh w2 w39
    have w42 : b390 := Classical.byContradiction (fun hh => c568 w40 w23 hh)
    have w43 : ¬b389 := fun hh => c562 hh w1 w41
    exact c565 w42 w0 w43
  have c1424 : b546 → False := by
    intro h0
    have w0 : ¬b489 := fun hh => c1326 hh
    have w1 : p46 := Classical.byContradiction (fun hh => c1065 hh w0 h0)
    exact c1423 h0 w1
  have c1425 : b566 → False := by
    intro h0
    have w0 : ¬b546 := fun hh => c1424 hh
    have w1 : ¬b565 := fun hh => c1417 hh
    exact c1130 h0 w0 w1
  have c1426 : b567 → False := by
    intro h0
    have w0 : ¬b566 := fun hh => c1425 hh
    have w1 : ¬b536 := fun hh => c1307 hh
    exact c1133 h0 w1 w0
  have c1427 : b524 → p46 → False := by
    intro h0 h1
    have w0 : ¬b516 := fun hh => c1362 hh
    have w1 : b521 := Classical.byContradiction (fun hh => c993 h1 hh h0)
    have w2 : p80 := Classical.byContradiction (fun hh => c1234 hh h1)
    exact c983 w2 w0 w1
  have c1428 : b524 → False := by
    intro h0
    have w0 : ¬b523 := fun hh => c1325 hh
    have w1 : p46 := Classical.byContradiction (fun hh => c995 hh w0 h0)
    exact c1427 h0 w1
  have c1429 : b568 → False := by
    intro h0
    have w0 : ¬b524 := fun hh => c1428 hh
    have w1 : ¬b567 := fun hh => c1426 hh
    exact c1136 h0 w0 w1
  have c1430 : b515 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w1 : ¬p6 := fun hh => c1380 hh
    have w2 : ¬b217 := fun hh => c1376 hh
    have w3 : p60 := Classical.byContradiction (fun hh => c962 h0 hh)
    have w4 : b514 := Classical.byContradiction (fun hh => c963 h0 hh)
    have w5 : p1 := Classical.byContradiction (fun hh => c1336 hh w3)
    have w6 : ¬p154 := fun hh => c959 w4 hh
    have w7 : p5 := Classical.byContradiction (fun hh => c1265 w0 hh w5)
    have w8 : ¬p8 := fun hh => c1168 w6 w3 hh
    have w9 : b216 := Classical.byContradiction (fun hh => c6 hh w7 w1)
    have w10 : p4 := Classical.byContradiction (fun hh => c1182 w8 hh)
    exact c9 w2 w10 w9
  have c1431 : b569 → False := by
    intro h0
    have w0 : ¬b515 := fun hh => c1430 hh
    have w1 : ¬b568 := fun hh => c1429 hh
    exact c1139 h0 w0 w1
  have c1432 : ¬p4 → ¬b309 → ¬b363 → ¬b284 → p48 → False := by
    intro h0 h1 h2 h3 h4
    have w0 : p3 := Classical.byContradiction (fun hh => c1352 hh)
    have w1 : ¬b385 := fun hh => c1409 hh
    have w2 : ¬b359 := fun hh => c1329 hh
    have w3 : ¬b352 := fun hh => c1332 hh
    have w4 : ¬b342 := fun hh => c1420 hh
    have w5 : ¬b310 := fun hh => c1293 hh
    have w6 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w7 : ¬b275 := fun hh => c1319 hh
    have w8 : ¬b367 := fun hh => c491 hh h0
    have w9 : p54 := Classical.byContradiction (fun hh => c1231 w0 h0 hh)
    have w10 : ¬b368 := fun hh => c496 hh h2 w8
    have w11 : ¬b276 := fun hh => c196 hh w9
    have w12 : ¬b279 := fun hh => c205 hh w9
    have w13 : ¬b369 := fun hh => c498 hh w10
    have w14 : ¬b277 := fun hh => c199 hh w11
    have w15 : ¬b386 := fun hh => c553 hh w13 w1
    have w16 : ¬b387 := fun hh => c556 hh w2 w15
    have w17 : ¬b388 := fun hh => c559 hh w3 w16
    have w18 : ¬b389 := fun hh => c562 hh w4 w17
    have w19 : ¬b390 := fun hh => c565 hh w5 w18
    have w20 : ¬b391 := fun hh => c568 hh h1 w19
    have w21 : b296 := Classical.byContradiction (fun hh => c571 w6 hh w20)
    have w22 : b285 := Classical.byContradiction (fun hh => c262 h4 hh w21)
    have w23 : b282 := Classical.byContradiction (fun hh => c227 w22 hh h3)
    have w24 : b281 := Classical.byContradiction (fun hh => c217 w23 hh)
    have w25 : ¬p49 := fun hh => c213 hh w7 w24
    have w26 : b280 := Classical.byContradiction (fun hh => c215 w25 hh w24)
    have w27 : p52 := Classical.byContradiction (fun hh => c211 hh w12 w26)
    exact c209 w27 w14 w26
  have c1433 : p46 → p70 → False := by
    intro h0 h1
    have w0 : ¬b297 := fun hh => c1312 hh
    have w1 : ¬b217 := fun hh => c1376 hh
    have w2 : ¬p6 := fun hh => c1380 hh
    have w3 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w4 : ¬b310 := fun hh => c1293 hh
    have w5 : ¬b342 := fun hh => c1420 hh
    have w6 : ¬b385 := fun hh => c1409 hh
    have w7 : ¬b352 := fun hh => c1332 hh
    have w8 : ¬b359 := fun hh => c1329 hh
    have w9 : p80 := Classical.byContradiction (fun hh => c1234 hh h0)
    have w10 : ¬p58 := fun hh => c1236 hh h0
    have w11 : p48 := Classical.byContradiction (fun hh => c1174 h0 h1 hh)
    have w12 : ¬b305 := fun hh => c293 hh w9
    have w13 : p73 := Classical.byContradiction (fun hh => c1175 hh w9)
    have w14 : ¬b283 := fun hh => c219 hh w10
    have w15 : ¬b360 := fun hh => c469 hh w11
    have w16 : ¬b306 := fun hh => c296 hh w12
    have w17 : ¬b303 := fun hh => c286 w13 w0 hh
    have w18 : ¬b284 := fun hh => c223 hh w14
    have w19 : ¬b362 := fun hh => c475 w13 w15 hh
    have w20 : ¬b304 := fun hh => c290 hh w17
    have w21 : ¬b363 := fun hh => c479 hh w19
    have w22 : ¬b307 := fun hh => c300 hh w20 w16
    have w23 : ¬b309 := fun hh => c305 h0 w22 hh
    have w24 : p4 := Classical.byContradiction (fun hh => c1432 hh w23 w21 w18 w11)
    have w25 : ¬b216 := fun hh => c9 w1 w24 hh
    have w26 : ¬p5 := fun hh => c6 w25 hh w2
    have w27 : ¬p8 := fun hh => c1176 w26 hh
    have w28 : ¬b282 := fun hh => c216 hh w27
    have w29 : ¬p47 := fun hh => c1237 w27 hh
    have w30 : ¬b285 := fun hh => c227 hh w28 w18
    have w31 : ¬b364 := fun hh => c481 hh w29
    have w32 : ¬b296 := fun hh => c262 w11 w30 hh
    have w33 : ¬b366 := fun hh => c488 w9 w31 hh
    have w34 : b391 := Classical.byContradiction (fun hh => c571 w3 w32 hh)
    have w35 : ¬b367 := fun hh => c492 hh w33
    have w36 : b390 := Classical.byContradiction (fun hh => c568 w34 w23 hh)
    have w37 : ¬b368 := fun hh => c496 hh w21 w35
    have w38 : b389 := Classical.byContradiction (fun hh => c565 w36 w4 hh)
    have w39 : ¬b369 := fun hh => c498 hh w37
    have w40 : b388 := Classical.byContradiction (fun hh => c562 w38 w5 hh)
    have w41 : ¬b386 := fun hh => c553 hh w39 w6
    have w42 : b387 := Classical.byContradiction (fun hh => c559 w40 w7 hh)
    exact c556 w42 w8 w41
  have c1434 : p70 → False := by
    intro h0
    have w0 : ¬b294 := fun hh => c1341 hh
    have w1 : ¬b308 := fun hh => c1282 hh
    have w2 : ¬b385 := fun hh => c1409 hh
    have w3 : ¬b359 := fun hh => c1329 hh
    have w4 : b392 := Classical.byContradiction (fun hh => c1285 hh)
    have w5 : ¬b352 := fun hh => c1332 hh
    have w6 : ¬b342 := fun hh => c1420 hh
    have w7 : ¬b310 := fun hh => c1293 hh
    have w8 : ¬p60 := fun hh => c1248 h0 hh
    have w9 : ¬b291 := fun hh => c246 hh w8
    have w10 : ¬b295 := fun hh => c260 hh w9 w0
    have w11 : ¬p46 := fun hh => c1433 hh h0
    have w12 : ¬b309 := fun hh => c307 w11 w1 hh
    have w13 : ¬b369 := fun hh => c497 hh w11
    have w14 : ¬p48 := fun hh => c1246 hh w11
    have w15 : ¬b386 := fun hh => c553 hh w13 w2
    have w16 : ¬b296 := fun hh => c264 w14 w10 hh
    have w17 : ¬b387 := fun hh => c556 hh w3 w15
    have w18 : b391 := Classical.byContradiction (fun hh => c571 w4 w16 hh)
    have w19 : ¬b388 := fun hh => c559 hh w5 w17
    have w20 : b390 := Classical.byContradiction (fun hh => c568 w18 w12 hh)
    have w21 : ¬b389 := fun hh => c562 hh w6 w19
    exact c565 w20 w7 w21
  have c1435 : b513 → False := by
    intro h0
    have w0 : ¬p70 := fun hh => c1434 hh
    exact c956 h0 w0
  have c1437 : b570 → False := by
    intro h0
    have w0 : ¬b513 := fun hh => c1435 hh
    have w1 : ¬b569 := fun hh => c1431 hh
    exact c1142 h0 w0 w1
  have c1439 : ¬p100 → False := by
    intro h0
    have w0 : ¬b570 := fun hh => c1437 hh
    have w1 : b571 := Classical.byContradiction (fun hh => c1292 hh)
    exact c1145 w1 h0 w0
  have c1442 : p4 → False := by
    intro h0
    have w0 : p100 := Classical.byContradiction (fun hh => c1439 hh)
    exact c1181 h0 w0
  have c1443 : ¬p48 → False := by
    intro h0
    have w0 : p100 := Classical.byContradiction (fun hh => c1439 hh)
    exact c1213 w0 h0
  have c1446 : b284 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c1442 hh
    exact c222 h0 w0
  have c1447 : b306 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c1442 hh
    exact c295 h0 w0
  have c1454 : b360 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c1443 hh)
    exact c469 h0 w0
  have c1457 : ¬p46 → False := by
    intro h0
    have w0 : p48 := Classical.byContradiction (fun hh => c1443 hh)
    exact c1246 w0 h0
  have c1478 : ¬p80 → False := by
    intro h0
    have w0 : p46 := Classical.byContradiction (fun hh => c1457 hh)
    exact c1234 h0 w0
  have c1499 : ¬p73 → False := by
    intro h0
    have w0 : p80 := Classical.byContradiction (fun hh => c1478 hh)
    exact c1175 h0 w0
  have c1508 : b303 → False := by
    intro h0
    have w0 : p73 := Classical.byContradiction (fun hh => c1499 hh)
    have w1 : ¬b297 := fun hh => c1312 hh
    exact c286 w0 w1 h0
  have c1510 : b362 → False := by
    intro h0
    have w0 : p73 := Classical.byContradiction (fun hh => c1499 hh)
    have w1 : ¬b360 := fun hh => c1454 hh
    exact c475 w0 w1 h0
  have c1514 : b304 → False := by
    intro h0
    have w0 : ¬b303 := fun hh => c1508 hh
    exact c290 h0 w0
  have c1516 : b363 → False := by
    intro h0
    have w0 : ¬b362 := fun hh => c1510 hh
    exact c479 h0 w0
  have c1525 : b307 → False := by
    intro h0
    have w0 : ¬b304 := fun hh => c1514 hh
    have w1 : ¬b306 := fun hh => c1447 hh
    exact c300 h0 w0 w1
  have c1527 : ¬b309 → False := by
    intro h0
    have w0 : ¬b363 := fun hh => c1516 hh
    have w1 : ¬p4 := fun hh => c1442 hh
    have w2 : ¬b284 := fun hh => c1446 hh
    have w3 : p48 := Classical.byContradiction (fun hh => c1443 hh)
    exact c1432 w1 h0 w0 w2 w3
  have c1533 : False := by
    have w0 : ¬b307 := fun hh => c1525 hh
    have w1 : b309 := Classical.byContradiction (fun hh => c1527 hh)
    have w2 : p46 := Classical.byContradiction (fun hh => c1457 hh)
    exact c305 w2 w0 w1
  exact c1533

end DirectQ4_9
#print axioms DirectQ4_9.u9_6
