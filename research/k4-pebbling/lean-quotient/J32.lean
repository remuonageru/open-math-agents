import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_32
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule1 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule2 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule3 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule4 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule5 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule6 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule7 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule8 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule9 (x y : Prop) : ¬((x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule10 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule11 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((¬x) ∧ (y)) → ¬x → y → False := by tauto

private theorem gateRule13 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule14 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule15 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule16 (x y : Prop) : ¬((x) ∧ (¬y)) → x → ¬y → False := by tauto

private theorem gateRule17 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule18 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule19 (x y z : Prop) : x → y → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule20 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule21 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule22 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule23 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule24 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule25 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule26 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule27 (x y : Prop) : ¬((x) ∨ (¬y)) → x → False := by tauto

theorem u32_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 2) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 4) then (((3 * r1) + r0 + (-1 * r3)) ≤ 0) else (((r1 + (-1 * r0) + r2) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 1) then (((2 * r1) + (-1 * r2) + r3) ≤ 2) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ ((r1 ≤ 1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)))) := by
  classical
  let p1 : Prop := (r1 ≤ 1)
  let p2 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p3 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p4 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p5 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p6 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p7 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p8 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)
  let p9 : Prop := (r0 ≤ 0)
  let p10 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p11 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p12 : Prop := (r1 ≥ 2)
  let p13 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p14 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p15 : Prop := ((r2 + (-1 * r3)) ≥ -2)
  let p16 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p17 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p18 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p19 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p20 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p21 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p22 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p23 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p24 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p25 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p26 : Prop := ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 4)
  let p27 : Prop := (((3 * r1) + r0 + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((r1 + (-1 * r0) + r2) ≤ 3)
  let p29 : Prop := (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -1)
  let p30 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)
  let p31 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p32 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 2)
  let p33 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p34 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p35 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p36 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let b37 : Prop := ((¬p4) ∨ (¬p5))
  let b38 : Prop := ((¬p3) ∧ (b37))
  let b39 : Prop := ((p2) ∧ (b38))
  let b40 : Prop := ((¬p1) ∧ (b39))
  let b41 : Prop := ((¬p7) ∨ (¬p8))
  let b42 : Prop := ((p2) ∧ (¬p6) ∨ ¬(p2) ∧ (b41))
  let b43 : Prop := ((¬p13) ∧ (¬p14))
  let b44 : Prop := ((p15) ∧ (¬p16))
  let b45 : Prop := ((p12) ∧ (b43) ∨ ¬(p12) ∧ (b44))
  let b46 : Prop := ((p19) ∧ (¬p20))
  let b47 : Prop := ((p18) ∧ (b46))
  let b48 : Prop := ((p17) ∧ (b47))
  let b49 : Prop := ((p11) ∧ (b45) ∨ ¬(p11) ∧ (b48))
  let b50 : Prop := ((¬p21) ∧ (¬p1))
  let b51 : Prop := ((p10) ∧ (b49) ∨ ¬(p10) ∧ (b50))
  let b52 : Prop := ((p2) ∧ (¬p22))
  let b53 : Prop := ((¬p6) ∧ (b52))
  let b54 : Prop := ((p9) ∧ (b51) ∨ ¬(p9) ∧ (b53))
  let b55 : Prop := ((p2) ∧ (¬p23))
  let b56 : Prop := ((¬p6) ∧ (b55))
  let b57 : Prop := ((p28) ∧ (p29))
  let b58 : Prop := ((p26) ∧ (p27) ∨ ¬(p26) ∧ (b57))
  let b59 : Prop := ((p25) ∧ (b58) ∨ ¬(p25) ∧ (¬p30))
  let b60 : Prop := ((p24) ∧ (b59))
  let b61 : Prop := ((¬p33) ∨ (¬p13))
  let b62 : Prop := ((p1) ∧ (p32) ∨ ¬(p1) ∧ (b61))
  let b63 : Prop := ((p31) ∧ (b62))
  let b64 : Prop := ((¬p19) ∧ (¬p34))
  let b65 : Prop := ((¬p1) ∧ (b64))
  let b66 : Prop := ((p10) ∧ (b63) ∨ ¬(p10) ∧ (b65))
  let b67 : Prop := ((p9) ∧ (b66) ∨ ¬(p9) ∧ (b53))
  let b68 : Prop := ((¬p36) ∧ (¬p9))
  let b69 : Prop := ((¬p35) ∧ (b68))
  let b70 : Prop := ((p1) ∧ (b69))
  let b71 : Prop := ((b67) ∨ (b70))
  let b72 : Prop := ((b60) ∨ (b71))
  let b73 : Prop := ((¬b56) ∨ (b72))
  let b74 : Prop := ((b54) ∨ (b73))
  let b75 : Prop := ((b42) ∨ (b74))
  let b76 : Prop := ((b40) ∨ (b75))
  simp only [ite_prop_iff_or]
  change b76
  apply Classical.byContradiction
  intro bad
  have c16 : p2 → ¬p6 → ¬b42 → False := gateRule0 p2 p6 b41
  have c60 : b55 → ¬p2 → False := gateRule1 p2 p23
  have c63 : b56 → p6 → False := gateRule2 p6 b55
  have c64 : b56 → ¬b55 → False := gateRule3 p6 b55
  have c119 : ¬b73 → ¬b56 → False := gateRule4 b56 b72
  have c123 : ¬b74 → b73 → False := gateRule5 b54 b73
  have c125 : ¬b75 → b42 → False := gateRule6 b42 b74
  have c126 : ¬b75 → b74 → False := gateRule5 b42 b74
  have c129 : ¬b76 → b75 → False := gateRule5 b40 b75
  have c131 : b76 → False := bad
  have c133 : b75 → False := by
    intro h0
    have w0 : ¬b76 := fun hh => c131 hh
    exact c129 w0 h0
  have c134 : b42 → False := by
    intro h0
    have w0 : ¬b75 := fun hh => c133 hh
    exact c125 w0 h0
  have c135 : b74 → False := by
    intro h0
    have w0 : ¬b75 := fun hh => c133 hh
    exact c126 w0 h0
  have c137 : b73 → False := by
    intro h0
    have w0 : ¬b74 := fun hh => c135 hh
    exact c123 w0 h0
  have c138 : ¬b56 → False := by
    intro h0
    have w0 : ¬b73 := fun hh => c137 hh
    exact c119 w0 h0
  have c140 : p6 → False := by
    intro h0
    have w0 : b56 := Classical.byContradiction (fun hh => c138 hh)
    exact c63 w0 h0
  have c141 : ¬b55 → False := by
    intro h0
    have w0 : b56 := Classical.byContradiction (fun hh => c138 hh)
    exact c64 w0 h0
  have c144 : p2 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c140 hh
    have w1 : ¬b42 := fun hh => c134 hh
    exact c16 h0 w0 w1
  have c146 : False := by
    have w0 : b55 := Classical.byContradiction (fun hh => c141 hh)
    have w1 : ¬p2 := fun hh => c144 hh
    exact c60 w0 w1
  exact c146

private theorem ar32_1_162 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → ¬((r0 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar32_1_163 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r2)) ≤ -2) → ¬((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar32_1_164 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar32_1_166 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar32_1_168 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → (r2 ≤ 1) → False := by omega
theorem u32_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if (r2 ≤ 1) then (if (((r0 + r1 + r3 + k) % 2) = 0) then (((r0 + r1 + r3 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r1) + r3) ≤ 0) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + r1 + (-1 * r3)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 5))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 7) then (((2 * r0) + r2 + (-1 * r1)) ≤ 2) else (((k + (2 * r0) + (-1 * r3)) ≤ 2) ∧ (((2 * r0) + (-1 * r1)) ≤ -2))))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (¬((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ ((r2 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + r0 + r1 + (-1 * r3)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (if (r2 ≤ 1) then (((2 * r2) + (-1 * r1) + r3) ≤ 2) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r2 + r1 + (-1 * r3)) ≤ -1))))) else ((¬(r2 ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))))) := by
  classical
  let p1 : Prop := (r2 ≤ 1)
  let p2 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p3 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p4 : Prop := (r0 ≤ 0)
  let p5 : Prop := (((2 * r0) + (-1 * r1) + r3) ≤ 0)
  let p6 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p7 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -1)
  let p9 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)
  let p10 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p11 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p12 : Prop := (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 5)
  let p13 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p14 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p15 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p16 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 7)
  let p17 : Prop := (((2 * r0) + r2 + (-1 * r1)) ≤ 2)
  let p18 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 2)
  let p19 : Prop := (((2 * r0) + (-1 * r1)) ≤ -2)
  let p20 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p21 : Prop := ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p22 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p23 : Prop := ((r2 + r0 + r1 + (-1 * r3)) ≤ -1)
  let p24 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p25 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p26 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p27 : Prop := (r1 ≥ 1)
  let p28 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p30 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p31 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p32 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p33 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p34 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p35 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p36 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p37 : Prop := (r1 ≤ 0)
  let p38 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p39 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p40 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p41 : Prop := (((2 * r2) + (-1 * r1) + r3) ≤ 2)
  let p42 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p43 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p44 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p45 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p46 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p47 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p48 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p49 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p50 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p51 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let b52 : Prop := ((¬p6) ∨ (¬p7))
  let b53 : Prop := ((p4) ∧ (p5) ∨ ¬(p4) ∧ (b52))
  let b54 : Prop := ((p3) ∧ (b53))
  let b55 : Prop := ((¬p8) ∧ (¬p9))
  let b56 : Prop := ((¬p4) ∧ (b55))
  let b57 : Prop := ((p2) ∧ (b54) ∨ ¬(p2) ∧ (b56))
  let b58 : Prop := ((¬p11) ∨ (p12))
  let b59 : Prop := ((p10) ∧ (b58))
  let b60 : Prop := ((p18) ∧ (p19))
  let b61 : Prop := ((p16) ∧ (p17) ∨ ¬(p16) ∧ (b60))
  let b62 : Prop := ((¬p15) ∨ (b61))
  let b63 : Prop := ((p14) ∧ (b62))
  let b64 : Prop := ((p13) ∧ (b63))
  let b65 : Prop := ((p22) ∧ (¬p23))
  let b66 : Prop := ((¬p21) ∧ (b65))
  let b67 : Prop := ((p20) ∧ (b66))
  let b68 : Prop := ((b64) ∨ (b67))
  let b69 : Prop := ((b59) ∨ (b68))
  let b70 : Prop := ((p1) ∧ (b57) ∨ ¬(p1) ∧ (b69))
  let b71 : Prop := ((¬p28) ∧ (¬p29))
  let b72 : Prop := ((p30) ∧ (¬p31))
  let b73 : Prop := ((p27) ∧ (b71) ∨ ¬(p27) ∧ (b72))
  let b74 : Prop := ((p34) ∧ (¬p35))
  let b75 : Prop := ((p33) ∧ (b74))
  let b76 : Prop := ((p32) ∧ (b75))
  let b77 : Prop := ((p26) ∧ (b73) ∨ ¬(p26) ∧ (b76))
  let b78 : Prop := ((¬p36) ∧ (¬p37))
  let b79 : Prop := ((p25) ∧ (b77) ∨ ¬(p25) ∧ (b78))
  let b80 : Prop := ((p24) ∧ (b79))
  let b81 : Prop := ((¬p6) ∨ (¬p42))
  let b82 : Prop := ((p1) ∧ (p41) ∨ ¬(p1) ∧ (b81))
  let b83 : Prop := ((p40) ∧ (b82))
  let b84 : Prop := ((¬p43) ∧ (¬p44))
  let b85 : Prop := ((¬p1) ∧ (b84))
  let b86 : Prop := ((p39) ∧ (b83) ∨ ¬(p39) ∧ (b85))
  let b87 : Prop := ((p38) ∧ (b86))
  let b88 : Prop := ((b80) ∨ (b87))
  let b89 : Prop := ((p46) ∧ (¬p47))
  let b90 : Prop := ((¬p45) ∧ (b89))
  let b91 : Prop := ((p24) ∧ (b90))
  let b92 : Prop := ((p13) ∧ (¬p49))
  let b93 : Prop := ((¬p48) ∧ (b92))
  let b94 : Prop := ((p38) ∧ (b93))
  let b95 : Prop := ((b91) ∨ (b94))
  let b96 : Prop := ((p4) ∧ (b88) ∨ ¬(p4) ∧ (b95))
  let b97 : Prop := ((p50) ∧ (¬p51))
  let b98 : Prop := ((¬p45) ∧ (b97))
  let b99 : Prop := ((b96) ∨ (¬b98))
  let b100 : Prop := ((b70) ∨ (b99))
  simp only [ite_prop_iff_or]
  change b100
  apply Classical.byContradiction
  intro bad
  have c21 : ¬b58 → ¬p11 → False := gateRule4 p11 p12
  have c26 : ¬b59 → p10 → b58 → False := gateRule7 p10 b58
  have c34 : ¬b62 → ¬p15 → False := gateRule4 p15 b61
  have c39 : ¬b63 → p14 → b62 → False := gateRule7 p14 b62
  have c42 : ¬b64 → p13 → b63 → False := gateRule7 p13 b63
  have c52 : ¬b68 → b64 → False := gateRule6 b64 b67
  have c55 : ¬b69 → b59 → False := gateRule6 b59 b68
  have c56 : ¬b69 → b68 → False := gateRule5 b59 b68
  have c60 : ¬p1 → b69 → ¬b70 → False := gateRule8 p1 b57 b69
  have c146 : b97 → ¬p50 → False := gateRule1 p50 p51
  have c149 : b98 → p45 → False := gateRule2 p45 b97
  have c150 : b98 → ¬b97 → False := gateRule3 p45 b97
  have c153 : ¬b99 → ¬b98 → False := gateRule9 b96 b98
  have c155 : ¬b100 → b70 → False := gateRule6 b70 b99
  have c156 : ¬b100 → b99 → False := gateRule5 b70 b99
  have c158 : b100 → False := bad
  have c162 : p50 → ¬p13 → False := ar32_1_162 k r0 r1 r2 r3 dom
  have c163 : ¬p10 → ¬p14 → False := ar32_1_163 k r0 r1 r2 r3 dom
  have c164 : p11 → ¬p45 → False := ar32_1_164 k r0 r1 r2 r3 dom
  have c166 : p15 → ¬p45 → False := ar32_1_166 k r0 r1 r2 r3 dom
  have c168 : p50 → p1 → False := ar32_1_168 k r0 r1 r2 r3 dom
  have c169 : b70 → False := by
    intro h0
    have w0 : ¬b100 := fun hh => c158 hh
    exact c155 w0 h0
  have c170 : b99 → False := by
    intro h0
    have w0 : ¬b100 := fun hh => c158 hh
    exact c156 w0 h0
  have c172 : ¬b98 → False := by
    intro h0
    have w0 : ¬b99 := fun hh => c170 hh
    exact c153 w0 h0
  have c173 : p45 → False := by
    intro h0
    have w0 : b98 := Classical.byContradiction (fun hh => c172 hh)
    exact c149 w0 h0
  have c174 : ¬b97 → False := by
    intro h0
    have w0 : b98 := Classical.byContradiction (fun hh => c172 hh)
    exact c150 w0 h0
  have c175 : ¬p50 → False := by
    intro h0
    have w0 : b97 := Classical.byContradiction (fun hh => c174 hh)
    exact c146 w0 h0
  have c177 : ¬p13 → False := by
    intro h0
    have w0 : p50 := Classical.byContradiction (fun hh => c175 hh)
    exact c162 w0 h0
  have c178 : p11 → False := by
    intro h0
    have w0 : ¬p45 := fun hh => c173 hh
    exact c164 h0 w0
  have c179 : ¬b58 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c178 hh
    exact c21 h0 w0
  have c180 : p15 → False := by
    intro h0
    have w0 : ¬p45 := fun hh => c173 hh
    exact c166 h0 w0
  have c181 : ¬b62 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c180 hh
    exact c34 h0 w0
  have c182 : p1 → False := by
    intro h0
    have w0 : p50 := Classical.byContradiction (fun hh => c175 hh)
    exact c168 w0 h0
  have c183 : b69 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c182 hh
    have w1 : ¬b70 := fun hh => c169 hh
    exact c60 w0 h0 w1
  have c184 : b59 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c183 hh
    exact c55 w0 h0
  have c185 : b68 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c183 hh
    exact c56 w0 h0
  have c186 : p10 → False := by
    intro h0
    have w0 : ¬b59 := fun hh => c184 hh
    have w1 : b58 := Classical.byContradiction (fun hh => c179 hh)
    exact c26 w0 h0 w1
  have c187 : b64 → False := by
    intro h0
    have w0 : ¬b68 := fun hh => c185 hh
    exact c52 w0 h0
  have c189 : ¬p14 → False := by
    intro h0
    have w0 : ¬p10 := fun hh => c186 hh
    exact c163 w0 h0
  have c190 : b63 → False := by
    intro h0
    have w0 : ¬b64 := fun hh => c187 hh
    have w1 : p13 := Classical.byContradiction (fun hh => c177 hh)
    exact c42 w0 w1 h0
  have c191 : False := by
    have w0 : ¬b63 := fun hh => c190 hh
    have w1 : p14 := Classical.byContradiction (fun hh => c189 hh)
    have w2 : b62 := Classical.byContradiction (fun hh => c181 hh)
    exact c39 w0 w1 w2
  exact c191


theorem u32_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -2) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -3)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -3) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)))) else ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r3 + (-1 * r2)) ≤ 1) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (((r1 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r3 + r2 + (-1 * k)) ≤ 1) then (((r1 + r3 + (-1 * r2)) ≤ 0) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r3 + (-1 * r2)) ≤ 3) then (¬((r1 + (-1 * r2) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 0)))))))) else ((((r3 + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((r0 + (-1 * r2)) ≤ -2)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)))) := by
  classical
  let p1 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p2 : Prop := ((r0 + (-1 * r3)) ≤ -3)
  let p3 : Prop := ((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)
  let p4 : Prop := ((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)
  let p5 : Prop := (r0 ≤ 0)
  let p6 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p7 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p8 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p9 : Prop := (r1 ≥ 1)
  let p10 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -3)
  let p11 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p12 : Prop := ((r2 + (-1 * r3)) ≥ -3)
  let p13 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p14 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p15 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p16 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p17 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p18 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p19 : Prop := (r1 ≤ 0)
  let p20 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p21 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p22 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ -1)
  let p23 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let p24 : Prop := ((r1 + r3 + (-1 * r2)) ≤ 0)
  let p25 : Prop := ((k + r3 + (-1 * r2)) ≤ 3)
  let p26 : Prop := ((r1 + (-1 * r2) + k) ≤ 1)
  let p27 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p29 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p30 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p31 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p32 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p33 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p34 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)
  let p35 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p36 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p37 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p38 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let p39 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p40 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p41 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p42 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p43 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let b44 : Prop := ((¬p3) ∨ (¬p4))
  let b45 : Prop := ((¬p2) ∧ (b44))
  let b46 : Prop := ((p1) ∧ (b45))
  let b47 : Prop := ((¬p10) ∧ (¬p11))
  let b48 : Prop := ((p12) ∧ (¬p13))
  let b49 : Prop := ((p9) ∧ (b47) ∨ ¬(p9) ∧ (b48))
  let b50 : Prop := ((p16) ∧ (¬p17))
  let b51 : Prop := ((p15) ∧ (b50))
  let b52 : Prop := ((p14) ∧ (b51))
  let b53 : Prop := ((p8) ∧ (b49) ∨ ¬(p8) ∧ (b52))
  let b54 : Prop := ((¬p18) ∧ (¬p19))
  let b55 : Prop := ((p7) ∧ (b53) ∨ ¬(p7) ∧ (b54))
  let b56 : Prop := ((p6) ∧ (b55))
  let b57 : Prop := ((p22) ∧ (¬p19))
  let b58 : Prop := ((p24) ∧ (¬p19))
  let b59 : Prop := ((p25) ∧ (¬p26) ∨ ¬(p25) ∧ (¬p27))
  let b60 : Prop := ((¬p19) ∧ (b59))
  let b61 : Prop := ((p23) ∧ (b58) ∨ ¬(p23) ∧ (b60))
  let b62 : Prop := ((p21) ∧ (b57) ∨ ¬(p21) ∧ (b61))
  let b63 : Prop := ((p20) ∧ (b62))
  let b64 : Prop := ((b56) ∨ (b63))
  let b65 : Prop := ((¬p28) ∧ (p29))
  let b66 : Prop := ((p20) ∧ (b65))
  let b67 : Prop := ((p29) ∧ (¬p31))
  let b68 : Prop := ((¬p30) ∧ (b67))
  let b69 : Prop := ((p6) ∧ (b68))
  let b70 : Prop := ((b66) ∨ (b69))
  let b71 : Prop := ((p5) ∧ (b64) ∨ ¬(p5) ∧ (b70))
  let b72 : Prop := ((¬p33) ∨ (¬p34))
  let b73 : Prop := ((p32) ∧ (¬p30) ∨ ¬(p32) ∧ (b72))
  let b74 : Prop := ((¬p37) ∨ (¬p38))
  let b75 : Prop := ((¬p36) ∧ (b74))
  let b76 : Prop := ((p35) ∧ (b75))
  let b77 : Prop := ((p32) ∧ (¬p31))
  let b78 : Prop := ((¬p30) ∧ (b77))
  let b79 : Prop := ((p39) ∧ (¬p19))
  let b80 : Prop := ((p40) ∧ (¬p19))
  let b81 : Prop := ((p41) ∧ (¬p42) ∨ ¬(p41) ∧ (¬p43))
  let b82 : Prop := ((¬p19) ∧ (b81))
  let b83 : Prop := ((p18) ∧ (b80) ∨ ¬(p18) ∧ (b82))
  let b84 : Prop := ((p7) ∧ (b79) ∨ ¬(p7) ∧ (b83))
  let b85 : Prop := ((¬p30) ∧ (p29))
  let b86 : Prop := ((p5) ∧ (b84) ∨ ¬(p5) ∧ (b85))
  let b87 : Prop := ((¬b78) ∨ (b86))
  let b88 : Prop := ((b76) ∨ (b87))
  let b89 : Prop := ((b73) ∨ (b88))
  let b90 : Prop := ((b71) ∨ (b89))
  let b91 : Prop := ((b46) ∨ (b90))
  simp only [ite_prop_iff_or]
  change b91
  apply Classical.byContradiction
  intro bad
  have c95 : p32 → ¬p30 → ¬b73 → False := gateRule0 p32 p30 b72
  have c108 : b77 → ¬p32 → False := gateRule1 p32 p31
  have c111 : b78 → p30 → False := gateRule2 p30 b77
  have c112 : b78 → ¬b77 → False := gateRule3 p30 b77
  have c142 : ¬b87 → ¬b78 → False := gateRule4 b78 b86
  have c146 : ¬b88 → b87 → False := gateRule5 b76 b87
  have c148 : ¬b89 → b73 → False := gateRule6 b73 b88
  have c149 : ¬b89 → b88 → False := gateRule5 b73 b88
  have c152 : ¬b90 → b89 → False := gateRule5 b71 b89
  have c155 : ¬b91 → b90 → False := gateRule5 b46 b90
  have c157 : b91 → False := bad
  have c159 : b90 → False := by
    intro h0
    have w0 : ¬b91 := fun hh => c157 hh
    exact c155 w0 h0
  have c161 : b89 → False := by
    intro h0
    have w0 : ¬b90 := fun hh => c159 hh
    exact c152 w0 h0
  have c162 : b73 → False := by
    intro h0
    have w0 : ¬b89 := fun hh => c161 hh
    exact c148 w0 h0
  have c163 : b88 → False := by
    intro h0
    have w0 : ¬b89 := fun hh => c161 hh
    exact c149 w0 h0
  have c165 : b87 → False := by
    intro h0
    have w0 : ¬b88 := fun hh => c163 hh
    exact c146 w0 h0
  have c166 : ¬b78 → False := by
    intro h0
    have w0 : ¬b87 := fun hh => c165 hh
    exact c142 w0 h0
  have c168 : p30 → False := by
    intro h0
    have w0 : b78 := Classical.byContradiction (fun hh => c166 hh)
    exact c111 w0 h0
  have c169 : ¬b77 → False := by
    intro h0
    have w0 : b78 := Classical.byContradiction (fun hh => c166 hh)
    exact c112 w0 h0
  have c170 : p32 → False := by
    intro h0
    have w0 : ¬p30 := fun hh => c168 hh
    have w1 : ¬b73 := fun hh => c162 hh
    exact c95 h0 w0 w1
  have c172 : False := by
    have w0 : b77 := Classical.byContradiction (fun hh => c169 hh)
    have w1 : ¬p32 := fun hh => c170 hh
    exact c108 w0 w1
  exact c172

private theorem ar32_3_80 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar32_3_82 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ 0) → (r0 ≤ 0) → False := by omega
private theorem ar32_3_83 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → (((r1 + r2 + r3 + k) % 2) = 0) → False := by omega
theorem u32_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1))))) := by
  classical
  let p1 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p3 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p4 : Prop := (r0 ≤ 0)
  let p5 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p7 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p8 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p9 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p10 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p11 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p12 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p13 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p14 : Prop := (r1 ≤ 0)
  let p15 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p16 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p17 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p19 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p20 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p21 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let b22 : Prop := ((p2) ∧ (¬p3))
  let b23 : Prop := ((¬p1) ∧ (b22))
  let b24 : Prop := ((¬p8) ∧ (¬p9))
  let b25 : Prop := ((¬p7) ∧ (b24))
  let b26 : Prop := ((¬p7) ∧ (¬p13))
  let b27 : Prop := ((p12) ∧ (b26))
  let b28 : Prop := ((p11) ∧ (b27))
  let b29 : Prop := ((p10) ∨ (b28))
  let b30 : Prop := ((p6) ∧ (b25) ∨ ¬(p6) ∧ (b29))
  let b31 : Prop := ((¬p12) ∧ (¬p14))
  let b32 : Prop := ((p5) ∧ (b30) ∨ ¬(p5) ∧ (b31))
  let b33 : Prop := ((p16) ∧ (¬p17))
  let b34 : Prop := ((¬p1) ∧ (b33))
  let b35 : Prop := ((p15) ∧ (b34))
  let b36 : Prop := ((p20) ∧ (¬p21))
  let b37 : Prop := ((¬p19) ∧ (b36))
  let b38 : Prop := ((p18) ∧ (b37))
  let b39 : Prop := ((p2) ∧ (¬p17))
  let b40 : Prop := ((¬p1) ∧ (b39))
  let b41 : Prop := ((¬p1) ∧ (p16))
  let b42 : Prop := ((b40) ∨ (b41))
  let b43 : Prop := ((b38) ∨ (b42))
  let b44 : Prop := ((b35) ∨ (b43))
  let b45 : Prop := ((p4) ∧ (¬b32) ∨ ¬(p4) ∧ (b44))
  let b46 : Prop := ((¬b23) ∨ (b45))
  simp only [ite_prop_iff_or]
  change b46
  apply Classical.byContradiction
  intro bad
  have c4 : b23 → p1 → False := gateRule2 p1 b22
  have c29 : b31 → p12 → False := gateRule10 p12 p14
  have c35 : ¬p5 → ¬b31 → b32 → False := gateRule11 p5 b30 b31
  have c62 : ¬b41 → ¬p1 → p16 → False := gateRule12 p1 p16
  have c64 : ¬b42 → b41 → False := gateRule5 b40 b41
  have c67 : ¬b43 → b42 → False := gateRule5 b38 b42
  have c70 : ¬b44 → b43 → False := gateRule5 b35 b43
  have c72 : p4 → ¬b32 → ¬b45 → False := gateRule0 p4 b32 b44
  have c74 : ¬p4 → b44 → ¬b45 → False := gateRule13 p4 b32 b44
  have c76 : ¬b46 → ¬b23 → False := gateRule4 b23 b45
  have c77 : ¬b46 → b45 → False := gateRule14 b23 b45
  have c79 : b46 → False := bad
  have c80 : ¬p16 → False := ar32_3_80 k r0 r1 r2 r3 dom
  have c82 : ¬p1 → ¬p12 → p4 → False := ar32_3_82 k r0 r1 r2 r3 dom
  have c83 : p4 → p5 → False := ar32_3_83 k r0 r1 r2 r3 dom
  have c84 : ¬b23 → False := by
    intro h0
    have w0 : ¬b46 := fun hh => c79 hh
    exact c76 w0 h0
  have c85 : b45 → False := by
    intro h0
    have w0 : ¬b46 := fun hh => c79 hh
    exact c77 w0 h0
  have c86 : p1 → False := by
    intro h0
    have w0 : b23 := Classical.byContradiction (fun hh => c84 hh)
    exact c4 w0 h0
  have c90 : ¬b41 → False := by
    intro h0
    have w0 : p16 := Classical.byContradiction (fun hh => c80 hh)
    have w1 : ¬p1 := fun hh => c86 hh
    exact c62 h0 w1 w0
  have c91 : ¬b42 → False := by
    intro h0
    have w0 : b41 := Classical.byContradiction (fun hh => c90 hh)
    exact c64 h0 w0
  have c92 : ¬b43 → False := by
    intro h0
    have w0 : b42 := Classical.byContradiction (fun hh => c91 hh)
    exact c67 h0 w0
  have c93 : ¬b44 → False := by
    intro h0
    have w0 : b43 := Classical.byContradiction (fun hh => c92 hh)
    exact c70 h0 w0
  have c94 : ¬p4 → False := by
    intro h0
    have w0 : b44 := Classical.byContradiction (fun hh => c93 hh)
    have w1 : ¬b45 := fun hh => c85 hh
    exact c74 h0 w0 w1
  have c95 : ¬b32 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c94 hh)
    have w1 : ¬b45 := fun hh => c85 hh
    exact c72 w0 h0 w1
  have c96 : ¬p12 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c86 hh
    have w1 : p4 := Classical.byContradiction (fun hh => c94 hh)
    exact c82 w0 h0 w1
  have c97 : b31 → False := by
    intro h0
    have w0 : p12 := Classical.byContradiction (fun hh => c96 hh)
    exact c29 h0 w0
  have c98 : ¬p5 → False := by
    intro h0
    have w0 : ¬b31 := fun hh => c97 hh
    have w1 : b32 := Classical.byContradiction (fun hh => c95 hh)
    exact c35 h0 w0 w1
  have c100 : False := by
    have w0 : p4 := Classical.byContradiction (fun hh => c94 hh)
    have w1 : p5 := Classical.byContradiction (fun hh => c98 hh)
    exact c83 w0 w1
  exact c100

private theorem ar32_4_87 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar32_4_88 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar32_4_89 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
theorem u32_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p3 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p4 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p5 : Prop := (r1 ≤ 1)
  let p6 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p7 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p8 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p9 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p10 : Prop := (r0 ≤ 0)
  let p11 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p12 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p13 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p14 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p15 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p16 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p17 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p18 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p19 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p20 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -3)
  let b21 : Prop := ((p3) ∧ (¬p4))
  let b22 : Prop := ((¬p2) ∧ (b21))
  let b23 : Prop := ((p1) ∧ (b22))
  let b24 : Prop := ((¬p6) ∨ (¬p7))
  let b25 : Prop := ((¬p3) ∧ (b24))
  let b26 : Prop := ((p1) ∧ (b25))
  let b27 : Prop := ((¬p5) ∧ (b26))
  let b28 : Prop := ((p1) ∧ (¬p9))
  let b29 : Prop := ((¬p8) ∧ (b28))
  let b30 : Prop := ((¬p14) ∧ (¬p15))
  let b31 : Prop := ((¬p13) ∧ (b30))
  let b32 : Prop := ((¬p13) ∧ (¬p19))
  let b33 : Prop := ((p18) ∧ (b32))
  let b34 : Prop := ((p17) ∧ (b33))
  let b35 : Prop := ((p16) ∨ (b34))
  let b36 : Prop := ((p12) ∧ (b31) ∨ ¬(p12) ∧ (b35))
  let b37 : Prop := ((¬p18) ∧ (¬p5))
  let b38 : Prop := ((p11) ∧ (b36) ∨ ¬(p11) ∧ (b37))
  let b39 : Prop := ((p1) ∧ (¬p4))
  let b40 : Prop := ((p2) ∧ (¬p20) ∨ ¬(p2) ∧ (b39))
  let b41 : Prop := ((p10) ∧ (b38) ∨ ¬(p10) ∧ (b40))
  let b42 : Prop := ((¬p2) ∧ (p3))
  let b43 : Prop := ((p1) ∧ (b42))
  let b44 : Prop := ((b41) ∨ (b43))
  let b45 : Prop := ((¬b29) ∨ (b44))
  let b46 : Prop := ((b27) ∨ (b45))
  let b47 : Prop := ((b23) ∨ (b46))
  simp only [ite_prop_iff_or]
  change b47
  apply Classical.byContradiction
  intro bad
  have c10 : ¬b24 → ¬p6 → False := gateRule15 p6 p7
  have c15 : ¬b25 → ¬p3 → b24 → False := gateRule12 p3 b24
  have c18 : ¬b26 → p1 → b25 → False := gateRule7 p1 b25
  have c21 : ¬b27 → ¬p5 → b26 → False := gateRule12 p5 b26
  have c22 : b28 → ¬p1 → False := gateRule1 p1 p9
  have c25 : b29 → p8 → False := gateRule2 p8 b28
  have c26 : b29 → ¬b28 → False := gateRule3 p8 b28
  have c70 : ¬b42 → ¬p2 → p3 → False := gateRule12 p2 p3
  have c73 : ¬b43 → p1 → b42 → False := gateRule7 p1 b42
  have c75 : ¬b44 → b43 → False := gateRule5 b41 b43
  have c77 : ¬b45 → ¬b29 → False := gateRule4 b29 b44
  have c78 : ¬b45 → b44 → False := gateRule14 b29 b44
  have c80 : ¬b46 → b27 → False := gateRule6 b27 b45
  have c81 : ¬b46 → b45 → False := gateRule5 b27 b45
  have c84 : ¬b47 → b46 → False := gateRule5 b23 b46
  have c86 : b47 → False := bad
  have c87 : p5 → p1 → False := ar32_4_87 k r0 r1 r2 r3 dom
  have c88 : ¬p8 → p2 → False := ar32_4_88 k r0 r1 r2 r3 dom
  have c89 : p6 → ¬p8 → False := ar32_4_89 k r0 r1 r2 r3 dom
  have c91 : b46 → False := by
    intro h0
    have w0 : ¬b47 := fun hh => c86 hh
    exact c84 w0 h0
  have c92 : b27 → False := by
    intro h0
    have w0 : ¬b46 := fun hh => c91 hh
    exact c80 w0 h0
  have c93 : b45 → False := by
    intro h0
    have w0 : ¬b46 := fun hh => c91 hh
    exact c81 w0 h0
  have c94 : ¬b29 → False := by
    intro h0
    have w0 : ¬b45 := fun hh => c93 hh
    exact c77 w0 h0
  have c95 : b44 → False := by
    intro h0
    have w0 : ¬b45 := fun hh => c93 hh
    exact c78 w0 h0
  have c96 : p8 → False := by
    intro h0
    have w0 : b29 := Classical.byContradiction (fun hh => c94 hh)
    exact c25 w0 h0
  have c97 : ¬b28 → False := by
    intro h0
    have w0 : b29 := Classical.byContradiction (fun hh => c94 hh)
    exact c26 w0 h0
  have c99 : b43 → False := by
    intro h0
    have w0 : ¬b44 := fun hh => c95 hh
    exact c75 w0 h0
  have c100 : ¬p1 → False := by
    intro h0
    have w0 : b28 := Classical.byContradiction (fun hh => c97 hh)
    exact c22 w0 h0
  have c103 : b42 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c100 hh)
    have w1 : ¬b43 := fun hh => c99 hh
    exact c73 w1 w0 h0
  have c104 : p5 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c100 hh)
    exact c87 h0 w0
  have c105 : b26 → False := by
    intro h0
    have w0 : ¬p5 := fun hh => c104 hh
    have w1 : ¬b27 := fun hh => c92 hh
    exact c21 w1 w0 h0
  have c106 : b25 → False := by
    intro h0
    have w0 : ¬b26 := fun hh => c105 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c100 hh)
    exact c18 w0 w1 h0
  have c107 : p2 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c96 hh
    exact c88 w0 h0
  have c109 : p3 → False := by
    intro h0
    have w0 : ¬p2 := fun hh => c107 hh
    have w1 : ¬b42 := fun hh => c103 hh
    exact c70 w1 w0 h0
  have c110 : b24 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c109 hh
    have w1 : ¬b25 := fun hh => c106 hh
    exact c15 w1 w0 h0
  have c111 : ¬p6 → False := by
    intro h0
    have w0 : ¬b24 := fun hh => c110 hh
    exact c10 w0 h0
  have c113 : False := by
    have w0 : p6 := Classical.byContradiction (fun hh => c111 hh)
    have w1 : ¬p8 := fun hh => c96 hh
    exact c89 w0 w1
  exact c113

private theorem ar32_5_131 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar32_5_133 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar32_5_137 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((2 * r3) + (-1 * k)) ≤ 3) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → (r0 ≤ 0) → False := by omega
private theorem ar32_5_138 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -3) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ 1) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → (r0 ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar32_5_139 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r1) + r2 + (-1 * r3)) ≤ -2) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar32_5_140 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((2 * r3) + (-1 * k)) ≤ 1) → ((r1 + r2 + r3 + (-1 * k)) ≤ -1) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → (r0 ≤ 0) → False := by omega
private theorem ar32_5_141 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r2 + (-1 * r3)) ≤ -3) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → (r0 ≤ 0) → False := by omega
private theorem ar32_5_142 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -3) → ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → (r0 ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar32_5_143 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
theorem u32_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -3))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((¬((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r2) + (-1 * r1) + (-1 * r3)) ≤ 8) then (((2 * r2) + r0 + (-1 * r1)) ≤ 2) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∧ (((2 * r2) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8) then (((2 * r1) + r0 + (-1 * r2)) ≤ 2) else (((k + (2 * r1) + (-1 * r3)) ≤ 3) ∧ (((2 * r1) + (-1 * r2)) ≤ 0))))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ 1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -3))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 3) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -6)) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3)))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p2 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p3 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p4 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p5 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -3)
  let p6 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p7 : Prop := ((r0 + (-1 * r3)) ≤ -3)
  let p8 : Prop := ((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)
  let p9 : Prop := ((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)
  let p10 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p11 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p12 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p13 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p14 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p15 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p16 : Prop := ((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 0)
  let p17 : Prop := (((2 * k) + (2 * r2) + (-1 * r1) + (-1 * r3)) ≤ 8)
  let p18 : Prop := (((2 * r2) + r0 + (-1 * r1)) ≤ 2)
  let p19 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p20 : Prop := (((2 * r2) + (-1 * r1)) ≤ 0)
  let p21 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p22 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)
  let p23 : Prop := (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8)
  let p24 : Prop := (((2 * r1) + r0 + (-1 * r2)) ≤ 2)
  let p25 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p26 : Prop := (((2 * r1) + (-1 * r2)) ≤ 0)
  let p27 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p28 : Prop := (r0 ≤ 0)
  let p29 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p30 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p31 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p32 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p33 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -3)
  let p34 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p35 : Prop := (((2 * r3) + (-1 * k)) ≤ 3)
  let p36 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p37 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p38 : Prop := (r1 ≤ 0)
  let p39 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -6)
  let p40 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let b41 : Prop := ((p4) ∧ (¬p5))
  let b42 : Prop := ((¬p3) ∧ (b41))
  let b43 : Prop := ((p2) ∧ (b42))
  let b44 : Prop := ((p1) ∧ (b43))
  let b45 : Prop := ((¬p8) ∨ (¬p9))
  let b46 : Prop := ((¬p7) ∧ (b45))
  let b47 : Prop := ((p6) ∧ (b46))
  let b48 : Prop := ((p12) ∧ (¬p13))
  let b49 : Prop := ((¬p11) ∧ (b48))
  let b50 : Prop := ((p10) ∧ (b49))
  let b51 : Prop := ((p10) ∧ (¬p13))
  let b52 : Prop := ((¬p11) ∧ (b51))
  let b53 : Prop := ((p14) ∧ (b52))
  let b54 : Prop := ((p19) ∧ (p20))
  let b55 : Prop := ((p17) ∧ (p18) ∨ ¬(p17) ∧ (b54))
  let b56 : Prop := ((¬p16) ∨ (b55))
  let b57 : Prop := ((p15) ∧ (b56))
  let b58 : Prop := ((p25) ∧ (p26))
  let b59 : Prop := ((p23) ∧ (p24) ∨ ¬(p23) ∧ (b58))
  let b60 : Prop := ((¬p22) ∨ (b59))
  let b61 : Prop := ((p21) ∧ (b60))
  let b62 : Prop := ((¬p27) ∧ (b51))
  let b63 : Prop := ((¬p32) ∧ (¬p33))
  let b64 : Prop := ((¬p31) ∧ (b63))
  let b65 : Prop := ((¬p31) ∧ (¬p37))
  let b66 : Prop := ((p36) ∧ (b65))
  let b67 : Prop := ((p35) ∧ (b66))
  let b68 : Prop := ((p34) ∨ (b67))
  let b69 : Prop := ((p30) ∧ (b64) ∨ ¬(p30) ∧ (b68))
  let b70 : Prop := ((¬p36) ∧ (¬p38))
  let b71 : Prop := ((p29) ∧ (b69) ∨ ¬(p29) ∧ (b70))
  let b72 : Prop := ((p40) ∧ (¬p13))
  let b73 : Prop := ((p11) ∧ (¬p39) ∨ ¬(p11) ∧ (b72))
  let b74 : Prop := ((p28) ∧ (b71) ∨ ¬(p28) ∧ (b73))
  let b75 : Prop := ((¬b62) ∨ (b74))
  let b76 : Prop := ((b61) ∨ (b75))
  let b77 : Prop := ((b57) ∨ (b76))
  let b78 : Prop := ((b53) ∨ (b77))
  let b79 : Prop := ((b50) ∨ (b78))
  let b80 : Prop := ((b47) ∨ (b79))
  let b81 : Prop := ((b44) ∨ (b80))
  simp only [ite_prop_iff_or]
  change b81
  apply Classical.byContradiction
  intro bad
  have c24 : ¬b48 → p12 → ¬p13 → False := gateRule16 p12 p13
  have c27 : ¬b49 → ¬p11 → b48 → False := gateRule12 p11 b48
  have c30 : ¬b50 → p10 → b49 → False := gateRule7 p10 b49
  have c31 : b51 → ¬p10 → False := gateRule1 p10 p13
  have c32 : b51 → p13 → False := gateRule17 p10 p13
  have c36 : ¬b52 → ¬p11 → b51 → False := gateRule12 p11 b51
  have c39 : ¬b53 → p14 → b52 → False := gateRule7 p14 b52
  have c66 : b62 → p27 → False := gateRule2 p27 b51
  have c67 : b62 → ¬b51 → False := gateRule3 p27 b51
  have c71 : ¬b63 → ¬p32 → ¬p33 → False := gateRule18 p32 p33
  have c74 : ¬b64 → ¬p31 → b63 → False := gateRule12 p31 b63
  have c77 : ¬b65 → ¬p31 → ¬p37 → False := gateRule18 p31 p37
  have c80 : ¬b66 → p36 → b65 → False := gateRule7 p36 b65
  have c83 : ¬b67 → p35 → b66 → False := gateRule7 p35 b66
  have c85 : ¬b68 → b67 → False := gateRule5 p34 b67
  have c87 : p30 → b64 → ¬b69 → False := gateRule19 p30 b64 b68
  have c89 : ¬p30 → b68 → ¬b69 → False := gateRule8 p30 b64 b68
  have c94 : p29 → b69 → ¬b71 → False := gateRule19 p29 b69 b70
  have c100 : ¬b72 → p40 → ¬p13 → False := gateRule16 p40 p13
  have c103 : ¬p11 → b72 → ¬b73 → False := gateRule13 p11 p39 b72
  have c105 : p28 → b71 → ¬b74 → False := gateRule19 p28 b71 b73
  have c107 : ¬p28 → b73 → ¬b74 → False := gateRule8 p28 b71 b73
  have c109 : ¬b75 → ¬b62 → False := gateRule4 b62 b74
  have c110 : ¬b75 → b74 → False := gateRule14 b62 b74
  have c113 : ¬b76 → b75 → False := gateRule5 b61 b75
  have c116 : ¬b77 → b76 → False := gateRule5 b57 b76
  have c118 : ¬b78 → b53 → False := gateRule6 b53 b77
  have c119 : ¬b78 → b77 → False := gateRule5 b53 b77
  have c121 : ¬b79 → b50 → False := gateRule6 b50 b78
  have c122 : ¬b79 → b78 → False := gateRule5 b50 b78
  have c125 : ¬b80 → b79 → False := gateRule5 b47 b79
  have c128 : ¬b81 → b80 → False := gateRule5 b44 b80
  have c130 : b81 → False := bad
  have c131 : ¬p40 → False := ar32_5_131 k r0 r1 r2 r3 dom
  have c133 : ¬p27 → p11 → False := ar32_5_133 k r0 r1 r2 r3 dom
  have c137 : ¬p35 → ¬p27 → ¬p13 → p28 → False := ar32_5_137 k r0 r1 r2 r3 dom
  have c138 : ¬p12 → ¬p36 → ¬p13 → p28 → ¬p14 → False := ar32_5_138 k r0 r1 r2 r3 dom
  have c139 : p31 → ¬p13 → False := ar32_5_139 k r0 r1 r2 r3 dom
  have c140 : ¬p30 → p37 → ¬p13 → p28 → False := ar32_5_140 k r0 r1 r2 r3 dom
  have c141 : p33 → ¬p13 → p28 → False := ar32_5_141 k r0 r1 r2 r3 dom
  have c142 : ¬p12 → p32 → ¬p13 → p28 → ¬p14 → False := ar32_5_142 k r0 r1 r2 r3 dom
  have c143 : ¬p29 → p28 → False := ar32_5_143 k r0 r1 r2 r3 dom
  have c145 : b80 → False := by
    intro h0
    have w0 : ¬b81 := fun hh => c130 hh
    exact c128 w0 h0
  have c147 : b79 → False := by
    intro h0
    have w0 : ¬b80 := fun hh => c145 hh
    exact c125 w0 h0
  have c148 : b50 → False := by
    intro h0
    have w0 : ¬b79 := fun hh => c147 hh
    exact c121 w0 h0
  have c149 : b78 → False := by
    intro h0
    have w0 : ¬b79 := fun hh => c147 hh
    exact c122 w0 h0
  have c150 : b53 → False := by
    intro h0
    have w0 : ¬b78 := fun hh => c149 hh
    exact c118 w0 h0
  have c151 : b77 → False := by
    intro h0
    have w0 : ¬b78 := fun hh => c149 hh
    exact c119 w0 h0
  have c153 : b76 → False := by
    intro h0
    have w0 : ¬b77 := fun hh => c151 hh
    exact c116 w0 h0
  have c155 : b75 → False := by
    intro h0
    have w0 : ¬b76 := fun hh => c153 hh
    exact c113 w0 h0
  have c156 : ¬b62 → False := by
    intro h0
    have w0 : ¬b75 := fun hh => c155 hh
    exact c109 w0 h0
  have c157 : b74 → False := by
    intro h0
    have w0 : ¬b75 := fun hh => c155 hh
    exact c110 w0 h0
  have c158 : p27 → False := by
    intro h0
    have w0 : b62 := Classical.byContradiction (fun hh => c156 hh)
    exact c66 w0 h0
  have c159 : ¬b51 → False := by
    intro h0
    have w0 : b62 := Classical.byContradiction (fun hh => c156 hh)
    exact c67 w0 h0
  have c160 : ¬p10 → False := by
    intro h0
    have w0 : b51 := Classical.byContradiction (fun hh => c159 hh)
    exact c31 w0 h0
  have c161 : p13 → False := by
    intro h0
    have w0 : b51 := Classical.byContradiction (fun hh => c159 hh)
    exact c32 w0 h0
  have c162 : b49 → False := by
    intro h0
    have w0 : p10 := Classical.byContradiction (fun hh => c160 hh)
    have w1 : ¬b50 := fun hh => c148 hh
    exact c30 w1 w0 h0
  have c163 : ¬b72 → False := by
    intro h0
    have w0 : p40 := Classical.byContradiction (fun hh => c131 hh)
    have w1 : ¬p13 := fun hh => c161 hh
    exact c100 h0 w0 w1
  have c164 : p11 → False := by
    intro h0
    have w0 : ¬p27 := fun hh => c158 hh
    exact c133 w0 h0
  have c165 : b48 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c164 hh
    have w1 : ¬b49 := fun hh => c162 hh
    exact c27 w1 w0 h0
  have c166 : ¬b52 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c164 hh
    have w1 : b51 := Classical.byContradiction (fun hh => c159 hh)
    exact c36 h0 w0 w1
  have c167 : ¬b73 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c164 hh
    have w1 : b72 := Classical.byContradiction (fun hh => c163 hh)
    exact c103 w0 w1 h0
  have c168 : p12 → False := by
    intro h0
    have w0 : ¬b48 := fun hh => c165 hh
    have w1 : ¬p13 := fun hh => c161 hh
    exact c24 w0 h0 w1
  have c169 : p14 → False := by
    intro h0
    have w0 : b52 := Classical.byContradiction (fun hh => c166 hh)
    have w1 : ¬b53 := fun hh => c150 hh
    exact c39 w1 h0 w0
  have c170 : ¬p28 → False := by
    intro h0
    have w0 : b73 := Classical.byContradiction (fun hh => c167 hh)
    have w1 : ¬b74 := fun hh => c157 hh
    exact c107 h0 w0 w1
  have c171 : b71 → False := by
    intro h0
    have w0 : p28 := Classical.byContradiction (fun hh => c170 hh)
    have w1 : ¬b74 := fun hh => c157 hh
    exact c105 w0 h0 w1
  have c179 : ¬p35 → False := by
    intro h0
    have w0 : ¬p27 := fun hh => c158 hh
    have w1 : ¬p13 := fun hh => c161 hh
    have w2 : p28 := Classical.byContradiction (fun hh => c170 hh)
    exact c137 h0 w0 w1 w2
  have c180 : ¬p36 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c168 hh
    have w1 : ¬p13 := fun hh => c161 hh
    have w2 : p28 := Classical.byContradiction (fun hh => c170 hh)
    have w3 : ¬p14 := fun hh => c169 hh
    exact c138 w0 h0 w1 w2 w3
  have c182 : p31 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c161 hh
    exact c139 h0 w0
  have c183 : ¬p30 → p37 → False := by
    intro h0 h1
    have w0 : ¬p13 := fun hh => c161 hh
    have w1 : p28 := Classical.byContradiction (fun hh => c170 hh)
    exact c140 h0 h1 w0 w1
  have c184 : p33 → False := by
    intro h0
    have w0 : ¬p13 := fun hh => c161 hh
    have w1 : p28 := Classical.byContradiction (fun hh => c170 hh)
    exact c141 h0 w0 w1
  have c185 : p32 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c168 hh
    have w1 : ¬p13 := fun hh => c161 hh
    have w2 : p28 := Classical.byContradiction (fun hh => c170 hh)
    have w3 : ¬p14 := fun hh => c169 hh
    exact c142 w0 h0 w1 w2 w3
  have c186 : ¬b63 → False := by
    intro h0
    have w0 : ¬p32 := fun hh => c185 hh
    have w1 : ¬p33 := fun hh => c184 hh
    exact c71 h0 w0 w1
  have c187 : ¬b64 → False := by
    intro h0
    have w0 : b63 := Classical.byContradiction (fun hh => c186 hh)
    have w1 : ¬p31 := fun hh => c182 hh
    exact c74 h0 w1 w0
  have c188 : ¬p29 → False := by
    intro h0
    have w0 : p28 := Classical.byContradiction (fun hh => c170 hh)
    exact c143 h0 w0
  have c189 : b69 → False := by
    intro h0
    have w0 : p29 := Classical.byContradiction (fun hh => c188 hh)
    have w1 : ¬b71 := fun hh => c171 hh
    exact c94 w0 h0 w1
  have c190 : p30 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c189 hh
    have w1 : b64 := Classical.byContradiction (fun hh => c187 hh)
    exact c87 h0 w1 w0
  have c191 : b68 → False := by
    intro h0
    have w0 : ¬p30 := fun hh => c190 hh
    have w1 : ¬b69 := fun hh => c189 hh
    exact c89 w0 h0 w1
  have c192 : p37 → False := by
    intro h0
    have w0 : ¬p30 := fun hh => c190 hh
    exact c183 w0 h0
  have c194 : b67 → False := by
    intro h0
    have w0 : ¬b68 := fun hh => c191 hh
    exact c85 w0 h0
  have c195 : ¬b65 → False := by
    intro h0
    have w0 : ¬p37 := fun hh => c192 hh
    have w1 : ¬p31 := fun hh => c182 hh
    exact c77 h0 w1 w0
  have c196 : b66 → False := by
    intro h0
    have w0 : ¬b67 := fun hh => c194 hh
    have w1 : p35 := Classical.byContradiction (fun hh => c179 hh)
    exact c83 w0 w1 h0
  have c197 : False := by
    have w0 : ¬b66 := fun hh => c196 hh
    have w1 : b65 := Classical.byContradiction (fun hh => c195 hh)
    have w2 : p36 := Classical.byContradiction (fun hh => c180 hh)
    exact c80 w0 w2 w1
  exact c197

private theorem ar32_6_628 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar32_6_630 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((2 * r0) + r2 + (-3 * r3)) ≤ -3) → False := by omega
private theorem ar32_6_632 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar32_6_633 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar32_6_634 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r0)) ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar32_6_635 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → ¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar32_6_636 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r1)) ≤ 0) → ((r1 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar32_6_638 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r3)) ≤ -3) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar32_6_639 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → ¬((r0 + r2 + r1 + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar32_6_640 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar32_6_642 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r0)) ≤ 0) → False := by omega
private theorem ar32_6_643 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r0) + (-1 * r1) + r3) ≤ 0) → False := by omega
private theorem ar32_6_652 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1) → ¬((r0 + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar32_6_656 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + r3 + r2 + (-1 * k)) ≤ -1) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar32_6_657 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((1 + r1 + r2 + r3 + k) % 2) = 0) → ¬(((1 + r1 + r3 + r2 + k) % 2) = 0) → False := by omega
private theorem ar32_6_659 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2)) ≤ -1) → ((r2 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar32_6_660 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((1 + r1 + r2 + r3 + k) % 2) = 0) → ¬(((1 + r2 + r1 + r3 + k) % 2) = 0) → False := by omega
private theorem ar32_6_662 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar32_6_663 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r1 ≥ 1) → False := by omega
private theorem ar32_6_665 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2 + r3 + (-1 * k)) ≤ -1) → ((r2 + r1 + r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar32_6_666 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2 + r3 + (-1 * k)) ≤ -1) → ((r1 + r2 + r3 + (-1 * k)) ≤ 0) → (((1 + r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar32_6_667 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2 + (-1 * r3)) ≤ -3) → ((r0 + r1 + r2 + (-1 * r3)) ≤ -3) → False := by omega
private theorem ar32_6_670 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((r1 + r2 + r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar32_6_675 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(((1 + r1 + r2 + r3 + k) % 2) = 0) → False := by omega
private theorem ar32_6_676 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar32_6_677 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((r1 + r2 + r3 + (-1 * k)) ≤ -1) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
theorem u32_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (¬((((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 2) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 4) then (((3 * r1) + r0 + (-1 * r3)) ≤ 0) else (((r1 + (-1 * r0) + r2) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 1) then (((2 * r1) + (-1 * r2) + r3) ≤ 2) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ ((r1 ≤ 1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)))) ∧ ((if (r2 ≤ 1) then (if (((r0 + r1 + r3 + k) % 2) = 0) then (((r0 + r1 + r3 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r1) + r3) ≤ 0) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + r1 + (-1 * r3)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 5))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ ((¬((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 7) then (((2 * r0) + r2 + (-1 * r1)) ≤ 2) else (((k + (2 * r0) + (-1 * r3)) ≤ 2) ∧ (((2 * r0) + (-1 * r1)) ≤ -2))))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (¬((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 2)) ∧ ((r2 + (-1 * r0)) ≤ 0) ∧ (¬((r2 + r0 + r1 + (-1 * r3)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (if (r2 ≤ 1) then (((2 * r2) + (-1 * r1) + r3) ≤ 2) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r2 + r1 + (-1 * r3)) ≤ -1))))) else ((¬(r2 ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1)))))) ∧ ((((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -2) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -3)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -3) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)))) else ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 3)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r3 + (-1 * r2)) ≤ 1) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (((r1 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r3 + r2 + (-1 * k)) ≤ 1) then (((r1 + r3 + (-1 * r2)) ≤ 0) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r3 + (-1 * r2)) ≤ 3) then (¬((r1 + (-1 * r2) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 0)))))))) else ((((r3 + (-1 * r2)) ≤ 1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((r0 + (-1 * r2)) ≤ -2)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)))) ∧ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)))) ∧ ((((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3))) ∧ ((((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -3))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((¬((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r2) + (-1 * r1) + (-1 * r3)) ≤ 8) then (((2 * r2) + r0 + (-1 * r1)) ≤ 2) else (((k + (2 * r2) + (-1 * r3)) ≤ 3) ∧ (((2 * r2) + (-1 * r1)) ≤ 0))))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8) then (((2 * r1) + r0 + (-1 * r2)) ≤ 2) else (((k + (2 * r1) + (-1 * r3)) ≤ 3) ∧ (((2 * r1) + (-1 * r2)) ≤ 0))))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ 1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -3))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 3) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -6)) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))))))))) := by
  classical
  let p1 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p3 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p4 : Prop := (r1 ≤ 1)
  let p5 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p6 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p7 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p8 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p9 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -5)
  let p10 : Prop := (r0 ≤ 0)
  let p11 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p12 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p13 : Prop := (r1 ≥ 2)
  let p14 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p15 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((r2 + (-1 * r3)) ≥ -2)
  let p17 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p18 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p19 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p20 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p21 : Prop := ((k + (-2 * r2)) ≤ 3)
  let p22 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p23 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p24 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p25 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p26 : Prop := ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 4)
  let p27 : Prop := (((3 * r1) + r0 + (-1 * r3)) ≤ 0)
  let p28 : Prop := ((r1 + (-1 * r0) + r2) ≤ 3)
  let p29 : Prop := (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -1)
  let p30 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)
  let p31 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p32 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 2)
  let p33 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p34 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p35 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p36 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p37 : Prop := (r2 ≤ 1)
  let p38 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p39 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p40 : Prop := (((2 * r0) + (-1 * r1) + r3) ≤ 0)
  let p41 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p42 : Prop := ((r0 + r1 + (-1 * r3)) ≤ -2)
  let p43 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -1)
  let p44 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)
  let p45 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p46 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p47 : Prop := (((2 * k) + r1 + r2 + (-2 * r3)) ≤ 5)
  let p48 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p49 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p50 : Prop := ((k + (-1 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p51 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r3)) ≤ 7)
  let p52 : Prop := (((2 * r0) + r2 + (-1 * r1)) ≤ 2)
  let p53 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 2)
  let p54 : Prop := (((2 * r0) + (-1 * r1)) ≤ -2)
  let p55 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p56 : Prop := ((k + r2 + (-1 * r0) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p57 : Prop := ((r2 + (-1 * r0)) ≤ 0)
  let p58 : Prop := ((r2 + r0 + r1 + (-1 * r3)) ≤ -1)
  let p59 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p60 : Prop := (r1 ≥ 1)
  let p61 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p62 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p63 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p64 : Prop := (r1 ≤ 0)
  let p65 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p66 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p67 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p68 : Prop := (((2 * r2) + (-1 * r1) + r3) ≤ 2)
  let p69 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p70 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p71 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p72 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p73 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p74 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p75 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p76 : Prop := ((r0 + (-1 * r3)) ≤ -3)
  let p77 : Prop := ((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)
  let p78 : Prop := ((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)
  let p79 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -3)
  let p80 : Prop := ((r2 + (-1 * r3)) ≥ -3)
  let p81 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p82 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p83 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p84 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p85 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ -1)
  let p86 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let p87 : Prop := ((r1 + r3 + (-1 * r2)) ≤ 0)
  let p88 : Prop := ((k + r3 + (-1 * r2)) ≤ 3)
  let p89 : Prop := ((r1 + (-1 * r2) + k) ≤ 1)
  let p90 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p91 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p92 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p93 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let p94 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p95 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p96 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p97 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p98 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p99 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p100 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p101 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p102 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p103 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p104 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -3)
  let p105 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p106 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p107 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -3)
  let p108 : Prop := ((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 0)
  let p109 : Prop := (((2 * k) + (2 * r2) + (-1 * r1) + (-1 * r3)) ≤ 8)
  let p110 : Prop := (((2 * r2) + r0 + (-1 * r1)) ≤ 2)
  let p111 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 3)
  let p112 : Prop := (((2 * r2) + (-1 * r1)) ≤ 0)
  let p113 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 0)
  let p114 : Prop := (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8)
  let p115 : Prop := (((2 * r1) + r0 + (-1 * r2)) ≤ 2)
  let p116 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 3)
  let p117 : Prop := (((2 * r1) + (-1 * r2)) ≤ 0)
  let p118 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p119 : Prop := (((2 * r3) + (-1 * k)) ≤ 3)
  let p120 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -6)
  let b121 : Prop := ((p2) ∧ (¬p3))
  let b122 : Prop := ((¬p1) ∧ (b121))
  let b123 : Prop := ((¬p6) ∨ (¬p7))
  let b124 : Prop := ((¬p5) ∧ (b123))
  let b125 : Prop := ((p2) ∧ (b124))
  let b126 : Prop := ((¬p4) ∧ (b125))
  let b127 : Prop := ((¬p8) ∨ (¬p9))
  let b128 : Prop := ((p2) ∧ (¬p1) ∨ ¬(p2) ∧ (b127))
  let b129 : Prop := ((¬p14) ∧ (¬p15))
  let b130 : Prop := ((p16) ∧ (¬p17))
  let b131 : Prop := ((p13) ∧ (b129) ∨ ¬(p13) ∧ (b130))
  let b132 : Prop := ((p20) ∧ (¬p21))
  let b133 : Prop := ((p19) ∧ (b132))
  let b134 : Prop := ((p18) ∧ (b133))
  let b135 : Prop := ((p12) ∧ (b131) ∨ ¬(p12) ∧ (b134))
  let b136 : Prop := ((¬p22) ∧ (¬p4))
  let b137 : Prop := ((p11) ∧ (b135) ∨ ¬(p11) ∧ (b136))
  let b138 : Prop := ((p2) ∧ (¬p23))
  let b139 : Prop := ((¬p1) ∧ (b138))
  let b140 : Prop := ((p10) ∧ (b137) ∨ ¬(p10) ∧ (b139))
  let b141 : Prop := ((p28) ∧ (p29))
  let b142 : Prop := ((p26) ∧ (p27) ∨ ¬(p26) ∧ (b141))
  let b143 : Prop := ((p25) ∧ (b142) ∨ ¬(p25) ∧ (¬p30))
  let b144 : Prop := ((p24) ∧ (b143))
  let b145 : Prop := ((¬p33) ∨ (¬p14))
  let b146 : Prop := ((p4) ∧ (p32) ∨ ¬(p4) ∧ (b145))
  let b147 : Prop := ((p31) ∧ (b146))
  let b148 : Prop := ((¬p20) ∧ (¬p34))
  let b149 : Prop := ((¬p4) ∧ (b148))
  let b150 : Prop := ((p11) ∧ (b147) ∨ ¬(p11) ∧ (b149))
  let b151 : Prop := ((p10) ∧ (b150) ∨ ¬(p10) ∧ (b139))
  let b152 : Prop := ((¬p36) ∧ (¬p10))
  let b153 : Prop := ((¬p35) ∧ (b152))
  let b154 : Prop := ((p4) ∧ (b153))
  let b155 : Prop := ((b151) ∨ (b154))
  let b156 : Prop := ((b144) ∨ (b155))
  let b157 : Prop := ((b140) ∨ (b156))
  let b158 : Prop := ((b128) ∨ (b157))
  let b159 : Prop := ((b126) ∨ (b158))
  let b160 : Prop := ((¬p41) ∨ (¬p42))
  let b161 : Prop := ((p10) ∧ (p40) ∨ ¬(p10) ∧ (b160))
  let b162 : Prop := ((p39) ∧ (b161))
  let b163 : Prop := ((¬p43) ∧ (¬p44))
  let b164 : Prop := ((¬p10) ∧ (b163))
  let b165 : Prop := ((p38) ∧ (b162) ∨ ¬(p38) ∧ (b164))
  let b166 : Prop := ((¬p46) ∨ (p47))
  let b167 : Prop := ((p45) ∧ (b166))
  let b168 : Prop := ((p53) ∧ (p54))
  let b169 : Prop := ((p51) ∧ (p52) ∨ ¬(p51) ∧ (b168))
  let b170 : Prop := ((¬p50) ∨ (b169))
  let b171 : Prop := ((p49) ∧ (b170))
  let b172 : Prop := ((p48) ∧ (b171))
  let b173 : Prop := ((p57) ∧ (¬p58))
  let b174 : Prop := ((¬p56) ∧ (b173))
  let b175 : Prop := ((p55) ∧ (b174))
  let b176 : Prop := ((b172) ∨ (b175))
  let b177 : Prop := ((b167) ∨ (b176))
  let b178 : Prop := ((p37) ∧ (b165) ∨ ¬(p37) ∧ (b177))
  let b179 : Prop := ((p61) ∧ (¬p62))
  let b180 : Prop := ((p60) ∧ (b129) ∨ ¬(p60) ∧ (b179))
  let b181 : Prop := ((p20) ∧ (¬p63))
  let b182 : Prop := ((p19) ∧ (b181))
  let b183 : Prop := ((p18) ∧ (b182))
  let b184 : Prop := ((p12) ∧ (b180) ∨ ¬(p12) ∧ (b183))
  let b185 : Prop := ((¬p22) ∧ (¬p64))
  let b186 : Prop := ((p11) ∧ (b184) ∨ ¬(p11) ∧ (b185))
  let b187 : Prop := ((p59) ∧ (b186))
  let b188 : Prop := ((¬p41) ∨ (¬p69))
  let b189 : Prop := ((p37) ∧ (p68) ∨ ¬(p37) ∧ (b188))
  let b190 : Prop := ((p67) ∧ (b189))
  let b191 : Prop := ((¬p70) ∧ (¬p71))
  let b192 : Prop := ((¬p37) ∧ (b191))
  let b193 : Prop := ((p66) ∧ (b190) ∨ ¬(p66) ∧ (b192))
  let b194 : Prop := ((p65) ∧ (b193))
  let b195 : Prop := ((b187) ∨ (b194))
  let b196 : Prop := ((p72) ∧ (¬p23))
  let b197 : Prop := ((¬p1) ∧ (b196))
  let b198 : Prop := ((p59) ∧ (b197))
  let b199 : Prop := ((p48) ∧ (¬p74))
  let b200 : Prop := ((¬p73) ∧ (b199))
  let b201 : Prop := ((p65) ∧ (b200))
  let b202 : Prop := ((b198) ∨ (b201))
  let b203 : Prop := ((p10) ∧ (b195) ∨ ¬(p10) ∧ (b202))
  let b204 : Prop := ((b178) ∨ (b203))
  let b205 : Prop := ((¬p77) ∨ (¬p78))
  let b206 : Prop := ((¬p76) ∧ (b205))
  let b207 : Prop := ((p75) ∧ (b206))
  let b208 : Prop := ((¬p79) ∧ (¬p15))
  let b209 : Prop := ((p80) ∧ (¬p81))
  let b210 : Prop := ((p60) ∧ (b208) ∨ ¬(p60) ∧ (b209))
  let b211 : Prop := ((p82) ∧ (b133))
  let b212 : Prop := ((p18) ∧ (b210) ∨ ¬(p18) ∧ (b211))
  let b213 : Prop := ((p11) ∧ (b212) ∨ ¬(p11) ∧ (b185))
  let b214 : Prop := ((p33) ∧ (b213))
  let b215 : Prop := ((p85) ∧ (¬p64))
  let b216 : Prop := ((p87) ∧ (¬p64))
  let b217 : Prop := ((p88) ∧ (¬p89) ∨ ¬(p88) ∧ (¬p90))
  let b218 : Prop := ((¬p64) ∧ (b217))
  let b219 : Prop := ((p86) ∧ (b216) ∨ ¬(p86) ∧ (b218))
  let b220 : Prop := ((p84) ∧ (b215) ∨ ¬(p84) ∧ (b219))
  let b221 : Prop := ((p83) ∧ (b220))
  let b222 : Prop := ((b214) ∨ (b221))
  let b223 : Prop := ((¬p91) ∧ (p72))
  let b224 : Prop := ((p83) ∧ (b223))
  let b225 : Prop := ((p72) ∧ (¬p3))
  let b226 : Prop := ((¬p1) ∧ (b225))
  let b227 : Prop := ((p33) ∧ (b226))
  let b228 : Prop := ((b224) ∨ (b227))
  let b229 : Prop := ((p10) ∧ (b222) ∨ ¬(p10) ∧ (b228))
  let b230 : Prop := ((¬p92) ∨ (¬p93))
  let b231 : Prop := ((¬p48) ∧ (b230))
  let b232 : Prop := ((p65) ∧ (b231))
  let b233 : Prop := ((p31) ∧ (¬p64))
  let b234 : Prop := ((p94) ∧ (¬p64))
  let b235 : Prop := ((p95) ∧ (¬p96) ∨ ¬(p95) ∧ (¬p34))
  let b236 : Prop := ((¬p64) ∧ (b235))
  let b237 : Prop := ((p22) ∧ (b234) ∨ ¬(p22) ∧ (b236))
  let b238 : Prop := ((p11) ∧ (b233) ∨ ¬(p11) ∧ (b237))
  let b239 : Prop := ((¬p1) ∧ (p72))
  let b240 : Prop := ((p10) ∧ (b238) ∨ ¬(p10) ∧ (b239))
  let b241 : Prop := ((b232) ∨ (b240))
  let b242 : Prop := ((b128) ∨ (b241))
  let b243 : Prop := ((b229) ∨ (b242))
  let b244 : Prop := ((b207) ∨ (b243))
  let b245 : Prop := ((¬p98) ∧ (¬p94))
  let b246 : Prop := ((¬p81) ∧ (b245))
  let b247 : Prop := ((¬p81) ∧ (¬p100))
  let b248 : Prop := ((p20) ∧ (b247))
  let b249 : Prop := ((p82) ∧ (b248))
  let b250 : Prop := ((p99) ∨ (b249))
  let b251 : Prop := ((p18) ∧ (b246) ∨ ¬(p18) ∧ (b250))
  let b252 : Prop := ((¬p20) ∧ (¬p64))
  let b253 : Prop := ((p97) ∧ (b251) ∨ ¬(p97) ∧ (b252))
  let b254 : Prop := ((b139) ∨ (b239))
  let b255 : Prop := ((b201) ∨ (b254))
  let b256 : Prop := ((b198) ∨ (b255))
  let b257 : Prop := ((p10) ∧ (¬b253) ∨ ¬(p10) ∧ (b256))
  let b258 : Prop := ((p5) ∧ (¬p23))
  let b259 : Prop := ((¬p101) ∧ (b258))
  let b260 : Prop := ((p2) ∧ (b259))
  let b261 : Prop := ((¬p102) ∧ (¬p14))
  let b262 : Prop := ((¬p62) ∧ (b261))
  let b263 : Prop := ((¬p62) ∧ (¬p31))
  let b264 : Prop := ((p22) ∧ (b263))
  let b265 : Prop := ((p82) ∧ (b264))
  let b266 : Prop := ((p103) ∨ (b265))
  let b267 : Prop := ((p18) ∧ (b262) ∨ ¬(p18) ∧ (b266))
  let b268 : Prop := ((p11) ∧ (b267) ∨ ¬(p11) ∧ (b136))
  let b269 : Prop := ((p101) ∧ (¬p104) ∨ ¬(p101) ∧ (b138))
  let b270 : Prop := ((p10) ∧ (b268) ∨ ¬(p10) ∧ (b269))
  let b271 : Prop := ((¬p101) ∧ (p5))
  let b272 : Prop := ((p2) ∧ (b271))
  let b273 : Prop := ((b270) ∨ (b272))
  let b274 : Prop := ((b126) ∨ (b273))
  let b275 : Prop := ((b260) ∨ (b274))
  let b276 : Prop := ((p106) ∧ (¬p107))
  let b277 : Prop := ((¬p105) ∧ (b276))
  let b278 : Prop := ((p65) ∧ (b277))
  let b279 : Prop := ((p48) ∧ (b278))
  let b280 : Prop := ((p5) ∧ (¬p3))
  let b281 : Prop := ((¬p101) ∧ (b280))
  let b282 : Prop := ((p2) ∧ (b281))
  let b283 : Prop := ((¬p101) ∧ (b121))
  let b284 : Prop := ((p59) ∧ (b283))
  let b285 : Prop := ((p111) ∧ (p112))
  let b286 : Prop := ((p109) ∧ (p110) ∨ ¬(p109) ∧ (b285))
  let b287 : Prop := ((¬p108) ∨ (b286))
  let b288 : Prop := ((p55) ∧ (b287))
  let b289 : Prop := ((p116) ∧ (p117))
  let b290 : Prop := ((p114) ∧ (p115) ∨ ¬(p114) ∧ (b289))
  let b291 : Prop := ((¬p113) ∨ (b290))
  let b292 : Prop := ((p24) ∧ (b291))
  let b293 : Prop := ((¬p102) ∧ (¬p79))
  let b294 : Prop := ((¬p118) ∧ (b293))
  let b295 : Prop := ((¬p118) ∧ (¬p31))
  let b296 : Prop := ((p22) ∧ (b295))
  let b297 : Prop := ((p119) ∧ (b296))
  let b298 : Prop := ((p99) ∨ (b297))
  let b299 : Prop := ((p82) ∧ (b294) ∨ ¬(p82) ∧ (b298))
  let b300 : Prop := ((p11) ∧ (b299) ∨ ¬(p11) ∧ (b185))
  let b301 : Prop := ((p101) ∧ (¬p120) ∨ ¬(p101) ∧ (b225))
  let b302 : Prop := ((p10) ∧ (b300) ∨ ¬(p10) ∧ (b301))
  let b303 : Prop := ((b292) ∨ (b302))
  let b304 : Prop := ((b288) ∨ (b303))
  let b305 : Prop := ((b284) ∨ (b304))
  let b306 : Prop := ((b282) ∨ (b305))
  let b307 : Prop := ((b207) ∨ (b306))
  let b308 : Prop := ((b279) ∨ (b307))
  let b309 : Prop := ((b275) ∧ (b308))
  let b310 : Prop := ((b257) ∧ (b309))
  let b311 : Prop := ((b244) ∧ (b310))
  let b312 : Prop := ((b204) ∧ (b311))
  let b313 : Prop := ((b159) ∧ (b312))
  let b314 : Prop := ((b122) ∨ (¬b313))
  simp only [ite_prop_iff_or]
  change b314
  apply Classical.byContradiction
  intro bad
  have c2 : b121 → p3 → False := gateRule17 p2 p3
  have c3 : ¬b121 → p2 → ¬p3 → False := gateRule16 p2 p3
  have c6 : ¬b122 → ¬p1 → b121 → False := gateRule12 p1 b121
  have c13 : b125 → ¬p2 → False := gateRule20 p2 b124
  have c17 : b126 → ¬b125 → False := gateRule3 p4 b125
  have c23 : p2 → p1 → b128 → False := gateRule21 p2 p1 b127
  have c36 : b132 → ¬p20 → False := gateRule1 p20 p21
  have c40 : b133 → ¬b132 → False := gateRule22 p19 b132
  have c56 : b138 → ¬p2 → False := gateRule1 p2 p23
  have c57 : b138 → p23 → False := gateRule17 p2 p23
  have c59 : b139 → p1 → False := gateRule2 p1 b138
  have c132 : p10 → ¬p40 → b161 → False := gateRule23 p10 p40 b160
  have c136 : b162 → ¬b161 → False := gateRule22 p39 b161
  have c141 : b164 → p10 → False := gateRule2 p10 b163
  have c145 : p38 → ¬b162 → b165 → False := gateRule23 p38 b162 b164
  have c147 : ¬p38 → ¬b164 → b165 → False := gateRule11 p38 b162 b164
  have c151 : b167 → ¬p45 → False := gateRule20 p45 b166
  have c167 : b172 → ¬p48 → False := gateRule20 p48 b171
  have c170 : b173 → ¬p57 → False := gateRule1 p57 p58
  have c174 : b174 → ¬b173 → False := gateRule3 p56 b173
  have c177 : b175 → ¬b174 → False := gateRule22 p55 b174
  have c181 : b176 → ¬b172 → ¬b175 → False := gateRule24 b172 b175
  have c184 : b177 → ¬b167 → ¬b176 → False := gateRule24 b167 b176
  have c186 : p37 → ¬b165 → b178 → False := gateRule23 p37 b165 b177
  have c188 : ¬p37 → ¬b177 → b178 → False := gateRule11 p37 b165 b177
  have c209 : b185 → p22 → False := gateRule10 p22 p64
  have c216 : b187 → ¬p59 → False := gateRule20 p59 b186
  have c226 : b190 → ¬p67 → False := gateRule20 p67 b189
  have c236 : p66 → ¬b190 → b193 → False := gateRule23 p66 b190 b192
  have c240 : b194 → ¬b193 → False := gateRule22 p65 b193
  have c244 : b195 → ¬b187 → ¬b194 → False := gateRule24 b187 b194
  have c248 : b197 → p1 → False := gateRule2 p1 b196
  have c252 : b198 → ¬b197 → False := gateRule22 p59 b197
  have c257 : b200 → p73 → False := gateRule2 p73 b199
  have c261 : b201 → ¬b200 → False := gateRule22 p65 b200
  have c267 : p10 → ¬b195 → b203 → False := gateRule23 p10 b195 b202
  have c272 : b204 → ¬b178 → ¬b203 → False := gateRule24 b178 b203
  have c276 : b206 → p76 → False := gateRule2 p76 b205
  have c280 : b207 → ¬b206 → False := gateRule22 p75 b206
  have c283 : b208 → p15 → False := gateRule25 p79 p15
  have c289 : p60 → ¬b208 → b210 → False := gateRule23 p60 b208 b209
  have c292 : b211 → ¬p82 → False := gateRule20 p82 b133
  have c293 : b211 → ¬b133 → False := gateRule22 p82 b133
  have c296 : p18 → ¬b210 → b212 → False := gateRule23 p18 b210 b211
  have c298 : ¬p18 → ¬b211 → b212 → False := gateRule11 p18 b210 b211
  have c300 : p11 → ¬b212 → b213 → False := gateRule23 p11 b212 b185
  have c304 : b214 → ¬b213 → False := gateRule22 p33 b213
  have c306 : b215 → ¬p85 → False := gateRule1 p85 p64
  have c324 : p84 → ¬b215 → b220 → False := gateRule23 p84 b215 b219
  have c328 : b221 → ¬b220 → False := gateRule22 p83 b220
  have c332 : b222 → ¬b214 → ¬b221 → False := gateRule24 b214 b221
  have c340 : b225 → p3 → False := gateRule17 p72 p3
  have c352 : p10 → ¬b222 → b229 → False := gateRule23 p10 b222 b228
  have c358 : b231 → p48 → False := gateRule2 p48 b230
  have c361 : b232 → ¬p65 → False := gateRule20 p65 b231
  have c362 : b232 → ¬b231 → False := gateRule22 p65 b231
  have c364 : b233 → ¬p31 → False := gateRule1 p31 p64
  have c382 : p11 → ¬b233 → b238 → False := gateRule23 p11 b233 b237
  have c385 : b239 → p1 → False := gateRule2 p1 p72
  have c389 : p10 → ¬b238 → b240 → False := gateRule23 p10 b238 b239
  have c394 : b241 → ¬b232 → ¬b240 → False := gateRule24 b232 b240
  have c397 : b242 → ¬b128 → ¬b241 → False := gateRule24 b128 b241
  have c400 : b243 → ¬b229 → ¬b242 → False := gateRule24 b229 b242
  have c403 : b244 → ¬b207 → ¬b243 → False := gateRule24 b207 b243
  have c435 : b254 → ¬b139 → ¬b239 → False := gateRule24 b139 b239
  have c438 : b255 → ¬b201 → ¬b254 → False := gateRule24 b201 b254
  have c441 : b256 → ¬b198 → ¬b255 → False := gateRule24 b198 b255
  have c445 : ¬p10 → ¬b256 → b257 → False := gateRule26 p10 b253 b256
  have c447 : b258 → p23 → False := gateRule17 p5 p23
  have c450 : b259 → ¬b258 → False := gateRule3 p101 b258
  have c452 : b260 → ¬p2 → False := gateRule20 p2 b259
  have c453 : b260 → ¬b259 → False := gateRule22 p2 b259
  have c458 : b262 → p62 → False := gateRule2 p62 b261
  have c461 : b263 → p62 → False := gateRule10 p62 p31
  have c465 : b264 → ¬b263 → False := gateRule22 p22 b263
  have c468 : b265 → ¬b264 → False := gateRule22 p82 b264
  have c472 : b266 → ¬p103 → ¬b265 → False := gateRule24 p103 b265
  have c474 : p18 → ¬b262 → b267 → False := gateRule23 p18 b262 b266
  have c476 : ¬p18 → ¬b266 → b267 → False := gateRule11 p18 b262 b266
  have c478 : p11 → ¬b267 → b268 → False := gateRule23 p11 b267 b136
  have c482 : p101 → p104 → b269 → False := gateRule21 p101 p104 b138
  have c484 : ¬p101 → ¬b138 → b269 → False := gateRule26 p101 p104 b138
  have c486 : p10 → ¬b268 → b270 → False := gateRule23 p10 b268 b269
  have c488 : ¬p10 → ¬b269 → b270 → False := gateRule11 p10 b268 b269
  have c492 : b272 → ¬p2 → False := gateRule20 p2 b271
  have c497 : b273 → ¬b270 → ¬b272 → False := gateRule24 b270 b272
  have c500 : b274 → ¬b126 → ¬b273 → False := gateRule24 b126 b273
  have c503 : b275 → ¬b260 → ¬b274 → False := gateRule24 b260 b274
  have c505 : b276 → p107 → False := gateRule17 p106 p107
  have c508 : b277 → ¬b276 → False := gateRule3 p105 b276
  have c511 : b278 → ¬b277 → False := gateRule22 p65 b277
  have c514 : b279 → ¬b278 → False := gateRule22 p48 b278
  have c517 : b280 → p3 → False := gateRule17 p5 p3
  have c520 : b281 → ¬b280 → False := gateRule3 p101 b280
  have c523 : b282 → ¬b281 → False := gateRule22 p2 b281
  have c526 : b283 → ¬b121 → False := gateRule3 p101 b121
  have c529 : b284 → ¬b283 → False := gateRule22 p59 b283
  have c541 : b288 → ¬p55 → False := gateRule20 p55 b287
  have c554 : b292 → ¬p24 → False := gateRule20 p24 b291
  have c558 : b293 → p79 → False := gateRule25 p102 p79
  have c561 : b294 → ¬b293 → False := gateRule3 p118 b293
  have c564 : b295 → p31 → False := gateRule25 p118 p31
  have c566 : b296 → ¬p22 → False := gateRule20 p22 b295
  have c567 : b296 → ¬b295 → False := gateRule22 p22 b295
  have c570 : b297 → ¬b296 → False := gateRule22 p119 b296
  have c574 : b298 → ¬p99 → ¬b297 → False := gateRule24 p99 b297
  have c576 : p82 → ¬b294 → b299 → False := gateRule23 p82 b294 b298
  have c578 : ¬p82 → ¬b298 → b299 → False := gateRule11 p82 b294 b298
  have c580 : p11 → ¬b299 → b300 → False := gateRule23 p11 b299 b185
  have c582 : ¬p11 → ¬b185 → b300 → False := gateRule11 p11 b299 b185
  have c586 : ¬p101 → ¬b225 → b301 → False := gateRule26 p101 p120 b225
  have c588 : p10 → ¬b300 → b302 → False := gateRule23 p10 b300 b301
  have c590 : ¬p10 → ¬b301 → b302 → False := gateRule11 p10 b300 b301
  have c593 : b303 → ¬b292 → ¬b302 → False := gateRule24 b292 b302
  have c596 : b304 → ¬b288 → ¬b303 → False := gateRule24 b288 b303
  have c599 : b305 → ¬b284 → ¬b304 → False := gateRule24 b284 b304
  have c602 : b306 → ¬b282 → ¬b305 → False := gateRule24 b282 b305
  have c605 : b307 → ¬b207 → ¬b306 → False := gateRule24 b207 b306
  have c608 : b308 → ¬b279 → ¬b307 → False := gateRule24 b279 b307
  have c609 : b309 → ¬b275 → False := gateRule20 b275 b308
  have c610 : b309 → ¬b308 → False := gateRule22 b275 b308
  have c612 : b310 → ¬b257 → False := gateRule20 b257 b309
  have c613 : b310 → ¬b309 → False := gateRule22 b257 b309
  have c615 : b311 → ¬b244 → False := gateRule20 b244 b310
  have c616 : b311 → ¬b310 → False := gateRule22 b244 b310
  have c618 : b312 → ¬b204 → False := gateRule20 b204 b311
  have c619 : b312 → ¬b311 → False := gateRule22 b204 b311
  have c622 : b313 → ¬b312 → False := gateRule22 b159 b312
  have c624 : ¬b314 → b122 → False := gateRule27 b122 b313
  have c625 : ¬b314 → ¬b313 → False := gateRule9 b122 b313
  have c627 : b314 → False := bad
  have c628 : p24 → p2 → False := ar32_6_628 k r0 r1 r2 r3 dom
  have c630 : ¬p104 → False := ar32_6_630 k r0 r1 r2 r3 dom
  have c632 : p103 → False := ar32_6_632 k r0 r1 r2 r3 dom
  have c633 : ¬p73 → p1 → False := ar32_6_633 k r0 r1 r2 r3 dom
  have c634 : p55 → p2 → False := ar32_6_634 k r0 r1 r2 r3 dom
  have c635 : p3 → ¬p23 → False := ar32_6_635 k r0 r1 r2 r3 dom
  have c636 : p65 → p45 → False := ar32_6_636 k r0 r1 r2 r3 dom
  have c638 : ¬p76 → p2 → False := ar32_6_638 k r0 r1 r2 r3 dom
  have c639 : p3 → ¬p107 → False := ar32_6_639 k r0 r1 r2 r3 dom
  have c640 : p101 → ¬p1 → False := ar32_6_640 k r0 r1 r2 r3 dom
  have c642 : p57 → False := ar32_6_642 k r0 r1 r2 r3 dom
  have c643 : p40 → False := ar32_6_643 k r0 r1 r2 r3 dom
  have c652 : p10 → ¬p62 → ¬p2 → False := ar32_6_652 k r0 r1 r2 r3 dom
  have c656 : p85 → ¬p31 → False := ar32_6_656 k r0 r1 r2 r3 dom
  have c657 : p11 → ¬p84 → False := ar32_6_657 k r0 r1 r2 r3 dom
  have c659 : p59 → p65 → False := ar32_6_659 k r0 r1 r2 r3 dom
  have c660 : p11 → ¬p66 → False := ar32_6_660 k r0 r1 r2 r3 dom
  have c662 : ¬p15 → p1 → False := ar32_6_662 k r0 r1 r2 r3 dom
  have c663 : ¬p60 → False := ar32_6_663 k r0 r1 r2 r3 dom
  have c665 : ¬p31 → p67 → False := ar32_6_665 k r0 r1 r2 r3 dom
  have c666 : ¬p31 → p20 → p11 → False := ar32_6_666 k r0 r1 r2 r3 dom
  have c667 : ¬p79 → p3 → False := ar32_6_667 k r0 r1 r2 r3 dom
  have c670 : p1 → p31 → False := ar32_6_670 k r0 r1 r2 r3 dom
  have c675 : p10 → ¬p11 → False := ar32_6_675 k r0 r1 r2 r3 dom
  have c676 : p99 → False := ar32_6_676 k r0 r1 r2 r3 dom
  have c677 : p10 → ¬p31 → ¬p1 → False := ar32_6_677 k r0 r1 r2 r3 dom
  have c678 : b122 → False := by
    intro h0
    have w0 : ¬b314 := fun hh => c627 hh
    exact c624 w0 h0
  have c679 : ¬b313 → False := by
    intro h0
    have w0 : ¬b314 := fun hh => c627 hh
    exact c625 w0 h0
  have c681 : ¬b312 → False := by
    intro h0
    have w0 : b313 := Classical.byContradiction (fun hh => c679 hh)
    exact c622 w0 h0
  have c682 : ¬b204 → False := by
    intro h0
    have w0 : b312 := Classical.byContradiction (fun hh => c681 hh)
    exact c618 w0 h0
  have c683 : ¬b311 → False := by
    intro h0
    have w0 : b312 := Classical.byContradiction (fun hh => c681 hh)
    exact c619 w0 h0
  have c684 : ¬b244 → False := by
    intro h0
    have w0 : b311 := Classical.byContradiction (fun hh => c683 hh)
    exact c615 w0 h0
  have c685 : ¬b310 → False := by
    intro h0
    have w0 : b311 := Classical.byContradiction (fun hh => c683 hh)
    exact c616 w0 h0
  have c686 : ¬b257 → False := by
    intro h0
    have w0 : b310 := Classical.byContradiction (fun hh => c685 hh)
    exact c612 w0 h0
  have c687 : ¬b309 → False := by
    intro h0
    have w0 : b310 := Classical.byContradiction (fun hh => c685 hh)
    exact c613 w0 h0
  have c688 : ¬b275 → False := by
    intro h0
    have w0 : b309 := Classical.byContradiction (fun hh => c687 hh)
    exact c609 w0 h0
  have c689 : ¬b308 → False := by
    intro h0
    have w0 : b309 := Classical.byContradiction (fun hh => c687 hh)
    exact c610 w0 h0
  have c690 : b173 → False := by
    intro h0
    have w0 : ¬p57 := fun hh => c642 hh
    exact c170 h0 w0
  have c691 : b174 → False := by
    intro h0
    have w0 : ¬b173 := fun hh => c690 hh
    exact c174 h0 w0
  have c692 : b175 → False := by
    intro h0
    have w0 : ¬b174 := fun hh => c691 hh
    exact c177 h0 w0
  have c694 : p10 → ¬p2 → p11 → False := by
    intro h0 h1 h2
    have w0 : b275 := Classical.byContradiction (fun hh => c688 hh)
    have w1 : ¬p103 := fun hh => c632 hh
    have w2 : ¬b272 := fun hh => c492 hh h1
    have w3 : ¬b260 := fun hh => c452 hh h1
    have w4 : b274 := Classical.byContradiction (fun hh => c503 w0 w3 hh)
    have w5 : ¬b125 := fun hh => c13 hh h1
    have w6 : ¬b126 := fun hh => c17 hh w5
    have w7 : b273 := Classical.byContradiction (fun hh => c500 w4 w6 hh)
    have w8 : b270 := Classical.byContradiction (fun hh => c497 w7 hh w2)
    have w9 : p62 := Classical.byContradiction (fun hh => c652 h0 hh h1)
    have w10 : b268 := Classical.byContradiction (fun hh => c486 h0 hh w8)
    have w11 : ¬b262 := fun hh => c458 hh w9
    have w12 : ¬b263 := fun hh => c461 hh w9
    have w13 : b267 := Classical.byContradiction (fun hh => c478 h2 hh w10)
    have w14 : ¬b264 := fun hh => c465 hh w12
    have w15 : ¬p18 := fun hh => c474 hh w11 w13
    have w16 : b266 := Classical.byContradiction (fun hh => c476 w15 hh w13)
    have w17 : ¬b265 := fun hh => c468 hh w14
    exact c472 w16 w1 w17
  have c695 : ¬p2 → p11 → False := by
    intro h0 h1
    have w0 : b275 := Classical.byContradiction (fun hh => c688 hh)
    have w1 : p104 := Classical.byContradiction (fun hh => c630 hh)
    have w2 : ¬b125 := fun hh => c13 hh h0
    have w3 : ¬b138 := fun hh => c56 hh h0
    have w4 : ¬b260 := fun hh => c452 hh h0
    have w5 : ¬b272 := fun hh => c492 hh h0
    have w6 : ¬b126 := fun hh => c17 hh w2
    have w7 : b274 := Classical.byContradiction (fun hh => c503 w0 w4 hh)
    have w8 : b273 := Classical.byContradiction (fun hh => c500 w7 w6 hh)
    have w9 : b270 := Classical.byContradiction (fun hh => c497 w8 hh w5)
    have w10 : ¬p10 := fun hh => c694 hh h0 h1
    have w11 : b269 := Classical.byContradiction (fun hh => c488 w10 hh w9)
    have w12 : ¬p101 := fun hh => c482 hh w1 w11
    exact c484 w12 w3 w11
  have c698 : b212 → ¬b210 → ¬b211 → False := by
    intro h0 h1 h2
    have w0 : ¬p18 := fun hh => c296 hh h1 h0
    exact c298 w0 h2 h0
  have c699 : p1 → ¬b211 → ¬b194 → ¬b221 → ¬b238 → p11 → False := by
    intro h0 h1 h2 h3 h4 h5
    have w0 : b244 := Classical.byContradiction (fun hh => c684 hh)
    have w1 : p60 := Classical.byContradiction (fun hh => c663 hh)
    have w2 : b257 := Classical.byContradiction (fun hh => c686 hh)
    have w3 : ¬p40 := fun hh => c643 hh
    have w4 : ¬b175 := fun hh => c692 hh
    have w5 : b204 := Classical.byContradiction (fun hh => c682 hh)
    have w6 : p2 := Classical.byContradiction (fun hh => c695 hh h5)
    have w7 : p76 := Classical.byContradiction (fun hh => c638 hh w6)
    have w8 : ¬b206 := fun hh => c276 hh w7
    have w9 : ¬b207 := fun hh => c280 hh w8
    have w10 : b243 := Classical.byContradiction (fun hh => c403 w0 w9 hh)
    have w11 : ¬b139 := fun hh => c59 hh h0
    have w12 : ¬b197 := fun hh => c248 hh h0
    have w13 : ¬b239 := fun hh => c385 hh h0
    have w14 : p73 := Classical.byContradiction (fun hh => c633 hh h0)
    have w15 : p15 := Classical.byContradiction (fun hh => c662 hh h0)
    have w16 : ¬b128 := fun hh => c23 w6 h0 hh
    have w17 : ¬b198 := fun hh => c252 hh w12
    have w18 : ¬b254 := fun hh => c435 hh w11 w13
    have w19 : ¬b200 := fun hh => c257 hh w14
    have w20 : ¬b208 := fun hh => c283 hh w15
    have w21 : ¬b201 := fun hh => c261 hh w19
    have w22 : ¬b210 := fun hh => c289 w1 w20 hh
    have w23 : ¬b255 := fun hh => c438 hh w21 w18
    have w24 : ¬b256 := fun hh => c441 hh w17 w23
    have w25 : p10 := Classical.byContradiction (fun hh => c445 hh w24 w2)
    have w26 : ¬b161 := fun hh => c132 w25 w3 hh
    have w27 : ¬b164 := fun hh => c141 hh w25
    have w28 : ¬b240 := fun hh => c389 w25 h4 hh
    have w29 : ¬b162 := fun hh => c136 hh w26
    have w30 : ¬b212 := fun hh => c698 hh w22 h1
    have w31 : ¬b213 := fun hh => c300 h5 w30 hh
    have w32 : ¬b214 := fun hh => c304 hh w31
    have w33 : ¬b222 := fun hh => c332 hh w32 h3
    have w34 : ¬b229 := fun hh => c352 w25 w33 hh
    have w35 : b242 := Classical.byContradiction (fun hh => c400 w10 w34 hh)
    have w36 : b241 := Classical.byContradiction (fun hh => c397 w35 w16 hh)
    have w37 : b232 := Classical.byContradiction (fun hh => c394 w36 hh w28)
    have w38 : p65 := Classical.byContradiction (fun hh => c361 w37 hh)
    have w39 : b231 := Classical.byContradiction (fun hh => c362 w37 hh)
    have w40 : ¬p45 := fun hh => c636 w38 hh
    have w41 : ¬p59 := fun hh => c659 hh w38
    have w42 : ¬p48 := fun hh => c358 w39 hh
    have w43 : ¬b167 := fun hh => c151 hh w40
    have w44 : ¬b187 := fun hh => c216 hh w41
    have w45 : ¬b172 := fun hh => c167 hh w42
    have w46 : ¬b195 := fun hh => c244 hh w44 h2
    have w47 : ¬b176 := fun hh => c181 hh w45 w4
    have w48 : ¬b203 := fun hh => c267 w25 w46 hh
    have w49 : ¬b177 := fun hh => c184 hh w43 w47
    have w50 : b178 := Classical.byContradiction (fun hh => c272 w5 hh w48)
    have w51 : p37 := Classical.byContradiction (fun hh => c188 hh w49 w50)
    have w52 : b165 := Classical.byContradiction (fun hh => c186 w51 hh w50)
    have w53 : p38 := Classical.byContradiction (fun hh => c147 hh w27 w52)
    exact c145 w53 w29 w52
  have c700 : b296 → b300 → b301 → False := by
    intro h0 h1 h2
    have w0 : ¬b122 := fun hh => c678 hh
    have w1 : p22 := Classical.byContradiction (fun hh => c566 h0 hh)
    have w2 : b295 := Classical.byContradiction (fun hh => c567 h0 hh)
    have w3 : ¬b185 := fun hh => c209 hh w1
    have w4 : ¬p31 := fun hh => c564 w2 hh
    have w5 : p11 := Classical.byContradiction (fun hh => c582 hh w3 h1)
    have w6 : ¬b233 := fun hh => c364 hh w4
    have w7 : ¬p85 := fun hh => c656 hh w4
    have w8 : ¬p67 := fun hh => c665 w4 hh
    have w9 : p84 := Classical.byContradiction (fun hh => c657 w5 hh)
    have w10 : p66 := Classical.byContradiction (fun hh => c660 w5 hh)
    have w11 : ¬p20 := fun hh => c666 w4 hh w5
    have w12 : ¬b238 := fun hh => c382 w5 w6 hh
    have w13 : ¬b215 := fun hh => c306 hh w7
    have w14 : ¬b190 := fun hh => c226 hh w8
    have w15 : ¬b220 := fun hh => c324 w9 w13 hh
    have w16 : ¬b193 := fun hh => c236 w10 w14 hh
    have w17 : ¬b132 := fun hh => c36 hh w11
    have w18 : ¬b221 := fun hh => c328 hh w15
    have w19 : ¬b194 := fun hh => c240 hh w16
    have w20 : ¬b133 := fun hh => c40 hh w17
    have w21 : ¬b211 := fun hh => c293 hh w20
    have w22 : p2 := Classical.byContradiction (fun hh => c695 hh w5)
    have w23 : ¬p1 := fun hh => c699 hh w21 w19 w18 w12 w5
    have w24 : ¬b121 := fun hh => c6 w0 w23 hh
    have w25 : ¬p101 := fun hh => c640 hh w23
    have w26 : p3 := Classical.byContradiction (fun hh => c3 w24 w22 hh)
    have w27 : b225 := Classical.byContradiction (fun hh => c586 w25 hh h2)
    exact c340 w27 w26
  have c701 : p11 → ¬p3 → False := by
    intro h0 h1
    have w0 : ¬b122 := fun hh => c678 hh
    have w1 : p84 := Classical.byContradiction (fun hh => c657 h0 hh)
    have w2 : p66 := Classical.byContradiction (fun hh => c660 h0 hh)
    have w3 : p2 := Classical.byContradiction (fun hh => c695 hh h0)
    have w4 : b121 := Classical.byContradiction (fun hh => c3 hh w3 h1)
    have w5 : p1 := Classical.byContradiction (fun hh => c6 w0 hh w4)
    have w6 : ¬p31 := fun hh => c670 w5 hh
    have w7 : ¬b233 := fun hh => c364 hh w6
    have w8 : ¬p85 := fun hh => c656 hh w6
    have w9 : ¬p67 := fun hh => c665 w6 hh
    have w10 : ¬p20 := fun hh => c666 w6 hh h0
    have w11 : ¬b238 := fun hh => c382 h0 w7 hh
    have w12 : ¬b215 := fun hh => c306 hh w8
    have w13 : ¬b190 := fun hh => c226 hh w9
    have w14 : ¬b132 := fun hh => c36 hh w10
    have w15 : ¬b220 := fun hh => c324 w1 w12 hh
    have w16 : ¬b193 := fun hh => c236 w2 w13 hh
    have w17 : ¬b133 := fun hh => c40 hh w14
    have w18 : ¬b221 := fun hh => c328 hh w15
    have w19 : ¬b194 := fun hh => c240 hh w16
    have w20 : ¬b211 := fun hh => c293 hh w17
    exact c699 w5 w20 w19 w18 w11 h0
  have c702 : p1 → b256 → False := by
    intro h0 h1
    have w0 : ¬b139 := fun hh => c59 hh h0
    have w1 : ¬b197 := fun hh => c248 hh h0
    have w2 : ¬b239 := fun hh => c385 hh h0
    have w3 : p73 := Classical.byContradiction (fun hh => c633 hh h0)
    have w4 : ¬b198 := fun hh => c252 hh w1
    have w5 : ¬b254 := fun hh => c435 hh w0 w2
    have w6 : ¬b200 := fun hh => c257 hh w3
    have w7 : b255 := Classical.byContradiction (fun hh => c441 h1 w4 hh)
    have w8 : ¬b201 := fun hh => c261 hh w6
    exact c438 w7 w8 w5
  have c703 : ¬p3 → False := by
    intro h0
    have w0 : b257 := Classical.byContradiction (fun hh => c686 hh)
    have w1 : ¬b122 := fun hh => c678 hh
    have w2 : b275 := Classical.byContradiction (fun hh => c688 hh)
    have w3 : ¬p11 := fun hh => c701 hh h0
    have w4 : ¬p10 := fun hh => c675 hh w3
    have w5 : b256 := Classical.byContradiction (fun hh => c445 w4 hh w0)
    have w6 : ¬p1 := fun hh => c702 hh w5
    have w7 : ¬b121 := fun hh => c6 w1 w6 hh
    have w8 : ¬p101 := fun hh => c640 hh w6
    have w9 : ¬p2 := fun hh => c3 w7 hh h0
    have w10 : ¬b125 := fun hh => c13 hh w9
    have w11 : ¬b138 := fun hh => c56 hh w9
    have w12 : ¬b260 := fun hh => c452 hh w9
    have w13 : ¬b272 := fun hh => c492 hh w9
    have w14 : ¬b126 := fun hh => c17 hh w10
    have w15 : ¬b269 := fun hh => c484 w8 w11 hh
    have w16 : b274 := Classical.byContradiction (fun hh => c503 w2 w12 hh)
    have w17 : b273 := Classical.byContradiction (fun hh => c500 w16 w14 hh)
    have w18 : ¬b270 := fun hh => c488 w4 w15 hh
    exact c497 w17 w18 w13
  have c704 : b121 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c2 h0 w0
  have c705 : b225 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c340 h0 w0
  have c706 : b280 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c517 h0 w0
  have c707 : ¬p23 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c635 w0 h0
  have c709 : ¬p107 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c639 w0 h0
  have c711 : ¬p79 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c703 hh)
    exact c667 h0 w0
  have c712 : b283 → False := by
    intro h0
    have w0 : ¬b121 := fun hh => c704 hh
    exact c526 h0 w0
  have c714 : b281 → False := by
    intro h0
    have w0 : ¬b280 := fun hh => c706 hh
    exact c520 h0 w0
  have c715 : b138 → False := by
    intro h0
    have w0 : p23 := Classical.byContradiction (fun hh => c707 hh)
    exact c57 h0 w0
  have c717 : b258 → False := by
    intro h0
    have w0 : p23 := Classical.byContradiction (fun hh => c707 hh)
    exact c447 h0 w0
  have c719 : b276 → False := by
    intro h0
    have w0 : p107 := Classical.byContradiction (fun hh => c709 hh)
    exact c505 h0 w0
  have c723 : b293 → False := by
    intro h0
    have w0 : p79 := Classical.byContradiction (fun hh => c711 hh)
    exact c558 h0 w0
  have c724 : b284 → False := by
    intro h0
    have w0 : ¬b283 := fun hh => c712 hh
    exact c529 h0 w0
  have c726 : b282 → False := by
    intro h0
    have w0 : ¬b281 := fun hh => c714 hh
    exact c523 h0 w0
  have c730 : b277 → False := by
    intro h0
    have w0 : ¬b276 := fun hh => c719 hh
    exact c508 h0 w0
  have c734 : b294 → False := by
    intro h0
    have w0 : ¬b293 := fun hh => c723 hh
    exact c561 h0 w0
  have c737 : b278 → False := by
    intro h0
    have w0 : ¬b277 := fun hh => c730 hh
    exact c511 h0 w0
  have c739 : b279 → False := by
    intro h0
    have w0 : ¬b278 := fun hh => c737 hh
    exact c514 h0 w0
  have c740 : b299 → ¬b298 → False := by
    intro h0 h1
    have w0 : ¬b294 := fun hh => c734 hh
    have w1 : p82 := Classical.byContradiction (fun hh => c578 hh h1 h0)
    exact c576 w1 w0 h0
  have c741 : b300 → b301 → False := by
    intro h0 h1
    have w0 : ¬b225 := fun hh => c705 hh
    have w1 : b257 := Classical.byContradiction (fun hh => c686 hh)
    have w2 : ¬p99 := fun hh => c676 hh
    have w3 : p101 := Classical.byContradiction (fun hh => c586 hh w0 h1)
    have w4 : p1 := Classical.byContradiction (fun hh => c640 w3 hh)
    have w5 : ¬b256 := fun hh => c702 w4 hh
    have w6 : p10 := Classical.byContradiction (fun hh => c445 hh w5 w1)
    have w7 : p11 := Classical.byContradiction (fun hh => c675 w6 hh)
    have w8 : ¬b296 := fun hh => c700 hh h0 h1
    have w9 : ¬b297 := fun hh => c570 hh w8
    have w10 : ¬b298 := fun hh => c574 hh w2 w9
    have w11 : b299 := Classical.byContradiction (fun hh => c580 w7 hh h0)
    exact c740 w11 w10
  have c742 : b301 → b302 → False := by
    intro h0 h1
    have w0 : ¬b225 := fun hh => c705 hh
    have w1 : b257 := Classical.byContradiction (fun hh => c686 hh)
    have w2 : p101 := Classical.byContradiction (fun hh => c586 hh w0 h0)
    have w3 : p1 := Classical.byContradiction (fun hh => c640 w2 hh)
    have w4 : ¬b256 := fun hh => c702 w3 hh
    have w5 : p10 := Classical.byContradiction (fun hh => c445 hh w4 w1)
    have w6 : ¬b300 := fun hh => c741 hh h0
    exact c588 w5 w6 h1
  have c743 : b259 → False := by
    intro h0
    have w0 : ¬b258 := fun hh => c717 hh
    exact c450 h0 w0
  have c744 : b260 → False := by
    intro h0
    have w0 : ¬b259 := fun hh => c743 hh
    exact c453 h0 w0
  have c745 : ¬b274 → False := by
    intro h0
    have w0 : ¬b260 := fun hh => c744 hh
    have w1 : b275 := Classical.byContradiction (fun hh => c688 hh)
    exact c503 w1 w0 h0
  have c746 : ¬b301 → b302 → False := by
    intro h0 h1
    have w0 : ¬p99 := fun hh => c676 hh
    have w1 : ¬b294 := fun hh => c734 hh
    have w2 : p10 := Classical.byContradiction (fun hh => c590 hh h0 h1)
    have w3 : p11 := Classical.byContradiction (fun hh => c675 w2 hh)
    have w4 : b300 := Classical.byContradiction (fun hh => c588 w2 hh h1)
    have w5 : p84 := Classical.byContradiction (fun hh => c657 w3 hh)
    have w6 : p66 := Classical.byContradiction (fun hh => c660 w3 hh)
    have w7 : b299 := Classical.byContradiction (fun hh => c580 w3 hh w4)
    have w8 : b298 := Classical.byContradiction (fun hh => c740 w7 hh)
    have w9 : ¬p82 := fun hh => c576 hh w1 w7
    have w10 : b297 := Classical.byContradiction (fun hh => c574 w8 w0 hh)
    have w11 : ¬b211 := fun hh => c292 hh w9
    have w12 : b296 := Classical.byContradiction (fun hh => c570 w10 hh)
    have w13 : b295 := Classical.byContradiction (fun hh => c567 w12 hh)
    have w14 : ¬p31 := fun hh => c564 w13 hh
    have w15 : ¬b233 := fun hh => c364 hh w14
    have w16 : ¬p85 := fun hh => c656 hh w14
    have w17 : ¬p67 := fun hh => c665 w14 hh
    have w18 : p1 := Classical.byContradiction (fun hh => c677 w2 w14 hh)
    have w19 : ¬b238 := fun hh => c382 w3 w15 hh
    have w20 : ¬b215 := fun hh => c306 hh w16
    have w21 : ¬b190 := fun hh => c226 hh w17
    have w22 : ¬b220 := fun hh => c324 w5 w20 hh
    have w23 : ¬b193 := fun hh => c236 w6 w21 hh
    have w24 : ¬b221 := fun hh => c328 hh w22
    have w25 : ¬b194 := fun hh => c240 hh w23
    exact c699 w18 w11 w25 w24 w19 w3
  have c747 : b302 → False := by
    intro h0
    have w0 : ¬b301 := fun hh => c742 hh h0
    exact c746 w0 h0
  have c748 : ¬p2 → False := by
    intro h0
    have w0 : b274 := Classical.byContradiction (fun hh => c745 hh)
    have w1 : b257 := Classical.byContradiction (fun hh => c686 hh)
    have w2 : ¬b138 := fun hh => c715 hh
    have w3 : ¬b125 := fun hh => c13 hh h0
    have w4 : ¬b272 := fun hh => c492 hh h0
    have w5 : ¬p11 := fun hh => c695 h0 hh
    have w6 : ¬b126 := fun hh => c17 hh w3
    have w7 : ¬p10 := fun hh => c675 hh w5
    have w8 : b273 := Classical.byContradiction (fun hh => c500 w0 w6 hh)
    have w9 : b256 := Classical.byContradiction (fun hh => c445 w7 hh w1)
    have w10 : b270 := Classical.byContradiction (fun hh => c497 w8 hh w4)
    have w11 : ¬p1 := fun hh => c702 hh w9
    have w12 : b269 := Classical.byContradiction (fun hh => c488 w7 hh w10)
    have w13 : ¬p101 := fun hh => c640 hh w11
    exact c484 w13 w2 w12
  have c749 : p24 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c748 hh)
    exact c628 h0 w0
  have c750 : p55 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c748 hh)
    exact c634 h0 w0
  have c751 : ¬p76 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c748 hh)
    exact c638 h0 w0
  have c753 : b292 → False := by
    intro h0
    have w0 : ¬p24 := fun hh => c749 hh
    exact c554 h0 w0
  have c754 : b288 → False := by
    intro h0
    have w0 : ¬p55 := fun hh => c750 hh
    exact c541 h0 w0
  have c755 : b206 → False := by
    intro h0
    have w0 : p76 := Classical.byContradiction (fun hh => c751 hh)
    exact c276 h0 w0
  have c756 : b303 → False := by
    intro h0
    have w0 : ¬b292 := fun hh => c753 hh
    have w1 : ¬b302 := fun hh => c747 hh
    exact c593 h0 w0 w1
  have c757 : b304 → False := by
    intro h0
    have w0 : ¬b288 := fun hh => c754 hh
    have w1 : ¬b303 := fun hh => c756 hh
    exact c596 h0 w0 w1
  have c758 : b305 → False := by
    intro h0
    have w0 : ¬b284 := fun hh => c724 hh
    have w1 : ¬b304 := fun hh => c757 hh
    exact c599 h0 w0 w1
  have c759 : b306 → False := by
    intro h0
    have w0 : ¬b282 := fun hh => c726 hh
    have w1 : ¬b305 := fun hh => c758 hh
    exact c602 h0 w0 w1
  have c760 : b207 → False := by
    intro h0
    have w0 : ¬b206 := fun hh => c755 hh
    exact c280 h0 w0
  have c761 : b307 → False := by
    intro h0
    have w0 : ¬b207 := fun hh => c760 hh
    have w1 : ¬b306 := fun hh => c759 hh
    exact c605 h0 w0 w1
  have c762 : False := by
    have w0 : ¬b279 := fun hh => c739 hh
    have w1 : ¬b307 := fun hh => c761 hh
    have w2 : b308 := Classical.byContradiction (fun hh => c689 hh)
    exact c608 w2 w0 w1
  exact c762

end DirectQ4_32
#print axioms DirectQ4_32.u32_6
