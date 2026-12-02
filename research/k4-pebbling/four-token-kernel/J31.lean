import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_31
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule1 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule2 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule3 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule4 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule5 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule6 (x y : Prop) : ¬((x) ∧ (y)) → x → y → False := by tauto

private theorem gateRule7 (x y z : Prop) : ¬x → z → ¬((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule8 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule9 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule10 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∧ (y)) → ¬x → y → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((x) ∧ (¬y)) → x → ¬y → False := by tauto

private theorem gateRule13 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule14 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule15 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule16 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule17 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule18 (x y : Prop) : ¬((¬x) ∧ (¬y)) → ¬x → ¬y → False := by tauto

private theorem gateRule19 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule20 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule21 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule22 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule23 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

theorem u31_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 4) then (((3 * r1) + r0 + (-1 * r2)) ≤ 0) else (((r1 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 1) then (((2 * r1) + (-1 * r2) + r3) ≤ 2) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 1))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r1 ≤ 1))) else ((¬(r1 ≤ 1)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + k) ≤ 2)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2)))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p4 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p5 : Prop := (r1 ≤ 1)
  let p6 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p7 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p9 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p10 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p11 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p12 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)
  let p13 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p14 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p15 : Prop := ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 4)
  let p16 : Prop := (((3 * r1) + r0 + (-1 * r2)) ≤ 0)
  let p17 : Prop := ((r1 + (-1 * r0) + r3) ≤ 3)
  let p18 : Prop := (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -1)
  let p19 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)
  let p20 : Prop := (r0 ≤ 0)
  let p21 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p22 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p23 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 2)
  let p24 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p25 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p26 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p27 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p28 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r1 + r2 + (-1 * r3)) ≤ 0)
  let p31 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p32 : Prop := ((r1 + (-1 * r3) + k) ≤ 2)
  let p33 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p34 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p35 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p36 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p37 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p38 : Prop := (r2 ≤ 2)
  let p39 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p40 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p41 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let b42 : Prop := ((¬p3) ∨ (¬p4))
  let b43 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b42))
  let b44 : Prop := ((¬p7) ∨ (¬p8))
  let b45 : Prop := ((¬p6) ∧ (b44))
  let b46 : Prop := ((p1) ∧ (b45))
  let b47 : Prop := ((¬p5) ∧ (b46))
  let b48 : Prop := ((¬p11) ∧ (¬p12))
  let b49 : Prop := ((p10) ∧ (b48))
  let b50 : Prop := ((p9) ∧ (b49))
  let b51 : Prop := ((p17) ∧ (p18))
  let b52 : Prop := ((p15) ∧ (p16) ∨ ¬(p15) ∧ (b51))
  let b53 : Prop := ((p14) ∧ (b52) ∨ ¬(p14) ∧ (¬p19))
  let b54 : Prop := ((p13) ∧ (b53))
  let b55 : Prop := ((p9) ∧ (b54))
  let b56 : Prop := ((¬p24) ∨ (¬p25))
  let b57 : Prop := ((p5) ∧ (p23) ∨ ¬(p5) ∧ (b56))
  let b58 : Prop := ((p22) ∧ (b57))
  let b59 : Prop := ((¬p26) ∧ (¬p27))
  let b60 : Prop := ((¬p5) ∧ (b59))
  let b61 : Prop := ((p21) ∧ (b58) ∨ ¬(p21) ∧ (b60))
  let b62 : Prop := ((p1) ∧ (¬p28))
  let b63 : Prop := ((¬p2) ∧ (b62))
  let b64 : Prop := ((p20) ∧ (b61) ∨ ¬(p20) ∧ (b63))
  let b65 : Prop := ((¬p2) ∧ (p1))
  let b66 : Prop := ((p22) ∧ (¬p5))
  let b67 : Prop := ((p30) ∧ (¬p5))
  let b68 : Prop := ((p31) ∧ (¬p32) ∨ ¬(p31) ∧ (¬p33))
  let b69 : Prop := ((¬p5) ∧ (b68))
  let b70 : Prop := ((p29) ∧ (b67) ∨ ¬(p29) ∧ (b69))
  let b71 : Prop := ((p21) ∧ (b66) ∨ ¬(p21) ∧ (b70))
  let b72 : Prop := ((p20) ∧ (b71) ∨ ¬(p20) ∧ (b65))
  let b73 : Prop := ((¬p37) ∧ (¬p38))
  let b74 : Prop := ((¬p36) ∧ (b73))
  let b75 : Prop := ((¬p35) ∧ (b74))
  let b76 : Prop := ((p34) ∧ (b75))
  let b77 : Prop := ((¬p20) ∧ (¬p31))
  let b78 : Prop := ((¬p41) ∧ (b77))
  let b79 : Prop := ((¬p40) ∧ (b78))
  let b80 : Prop := ((p39) ∧ (b79))
  let b81 : Prop := ((b76) ∨ (b80))
  let b82 : Prop := ((p5) ∧ (b81))
  let b83 : Prop := ((b72) ∨ (b82))
  let b84 : Prop := ((¬b65) ∨ (b83))
  let b85 : Prop := ((b64) ∨ (b84))
  let b86 : Prop := ((b55) ∨ (b85))
  let b87 : Prop := ((b50) ∨ (b86))
  let b88 : Prop := ((b47) ∨ (b87))
  let b89 : Prop := ((b43) ∨ (b88))
  simp only [ite_prop_iff_or]
  change b89
  apply Classical.byContradiction
  intro bad
  have c4 : p1 → ¬p2 → ¬b43 → False := gateRule0 p1 p2 b42
  have c76 : b65 → p2 → False := gateRule1 p2 p1
  have c77 : b65 → ¬p1 → False := gateRule2 p2 p1
  have c137 : ¬b84 → ¬b65 → False := gateRule3 b65 b83
  have c141 : ¬b85 → b84 → False := gateRule4 b64 b84
  have c144 : ¬b86 → b85 → False := gateRule4 b55 b85
  have c147 : ¬b87 → b86 → False := gateRule4 b50 b86
  have c150 : ¬b88 → b87 → False := gateRule4 b47 b87
  have c152 : ¬b89 → b43 → False := gateRule5 b43 b88
  have c153 : ¬b89 → b88 → False := gateRule4 b43 b88
  have c155 : b89 → False := bad
  have c156 : b43 → False := by
    intro h0
    have w0 : ¬b89 := fun hh => c155 hh
    exact c152 w0 h0
  have c157 : b88 → False := by
    intro h0
    have w0 : ¬b89 := fun hh => c155 hh
    exact c153 w0 h0
  have c159 : b87 → False := by
    intro h0
    have w0 : ¬b88 := fun hh => c157 hh
    exact c150 w0 h0
  have c161 : b86 → False := by
    intro h0
    have w0 : ¬b87 := fun hh => c159 hh
    exact c147 w0 h0
  have c163 : b85 → False := by
    intro h0
    have w0 : ¬b86 := fun hh => c161 hh
    exact c144 w0 h0
  have c165 : b84 → False := by
    intro h0
    have w0 : ¬b85 := fun hh => c163 hh
    exact c141 w0 h0
  have c166 : ¬b65 → False := by
    intro h0
    have w0 : ¬b84 := fun hh => c165 hh
    exact c137 w0 h0
  have c168 : p2 → False := by
    intro h0
    have w0 : b65 := Classical.byContradiction (fun hh => c166 hh)
    exact c76 w0 h0
  have c169 : ¬p1 → False := by
    intro h0
    have w0 : b65 := Classical.byContradiction (fun hh => c166 hh)
    exact c77 w0 h0
  have c172 : False := by
    have w0 : p1 := Classical.byContradiction (fun hh => c169 hh)
    have w1 : ¬p2 := fun hh => c168 hh
    have w2 : ¬b43 := fun hh => c156 hh
    exact c4 w0 w1 w2
  exact c172


theorem u31_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r2 + (-1 * r0)) ≤ 1) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r2) + r0 + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r1 + k + r3) % 2) = 0)) ∧ (¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r1 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2))))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (if (r2 ≤ 1) then (((2 * r2) + (-1 * r1) + r3) ≤ 2) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r2 + r1 + (-1 * r3)) ≤ -1))))) else ((¬(r2 ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 3) then (¬((r1 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r2 ≤ 1))) else (if ((r2 + r1 + r3 + (-1 * k)) ≤ 1) then (((r2 + r1 + (-1 * r3)) ≤ 0) ∧ (¬(r2 ≤ 1))) else ((¬(r2 ≤ 1)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((r2 + (-1 * r3) + k) ≤ 2)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)))))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2)))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r2) + r0 + (-1 * r3) + (-1 * r1)) ≤ -2) then (if ((k + (2 * r2) + (-1 * r0) + r3 + (-1 * r1)) ≤ 4) then (((3 * r2) + r0 + (-1 * r1)) ≤ 0) else (((r2 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r2 + (-1 * r3) + (-2 * r1)) ≤ -1))) else (¬((k + (-1 * r2) + (-1 * r0) + (-1 * r3) + r1) ≤ 2)))) ∨ ((¬(r2 ≤ 1)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3))))) := by
  classical
  let p1 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p2 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p3 : Prop := ((k + (-1 * r2) + r0 + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 2)
  let p5 : Prop := (r2 ≤ 1)
  let p6 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p7 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p8 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p9 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p10 : Prop := (r1 ≤ 2)
  let p11 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p12 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p13 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p14 : Prop := (r0 ≤ 0)
  let p15 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p16 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p17 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p18 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p19 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p20 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p21 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p22 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p23 : Prop := (r1 ≥ 1)
  let p24 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p26 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p27 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p28 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p29 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p30 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p31 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p32 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p33 : Prop := (r1 ≤ 0)
  let p34 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p35 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p36 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p37 : Prop := (((2 * r2) + (-1 * r1) + r3) ≤ 2)
  let p38 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p39 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p40 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p41 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p42 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p43 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p45 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p46 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p47 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p48 : Prop := ((r1 + r2 + (-1 * r3)) ≤ 0)
  let p49 : Prop := ((k + r2 + (-1 * r3)) ≤ 3)
  let p50 : Prop := ((r1 + (-1 * r3) + k) ≤ 1)
  let p51 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p52 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 1)
  let p53 : Prop := ((r2 + r1 + (-1 * r3)) ≤ 0)
  let p54 : Prop := ((r2 + (-1 * r3) + k) ≤ 2)
  let p55 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)
  let p56 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p57 : Prop := ((k + (-1 * r2) + r0 + (-1 * r3) + (-1 * r1)) ≤ -2)
  let p58 : Prop := ((k + (2 * r2) + (-1 * r0) + r3 + (-1 * r1)) ≤ 4)
  let p59 : Prop := (((3 * r2) + r0 + (-1 * r1)) ≤ 0)
  let p60 : Prop := ((r2 + (-1 * r0) + r3) ≤ 3)
  let p61 : Prop := (((2 * k) + r2 + (-1 * r3) + (-2 * r1)) ≤ -1)
  let p62 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3) + r1) ≤ 2)
  let p63 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p64 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p65 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p66 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let b67 : Prop := ((¬p3) ∧ (¬p4))
  let b68 : Prop := ((p2) ∧ (b67))
  let b69 : Prop := ((p1) ∧ (b68))
  let b70 : Prop := ((¬p9) ∧ (¬p10))
  let b71 : Prop := ((¬p8) ∧ (b70))
  let b72 : Prop := ((¬p7) ∧ (b71))
  let b73 : Prop := ((p6) ∧ (b72))
  let b74 : Prop := ((¬p14) ∧ (¬p15))
  let b75 : Prop := ((¬p13) ∧ (b74))
  let b76 : Prop := ((¬p12) ∧ (b75))
  let b77 : Prop := ((p11) ∧ (b76))
  let b78 : Prop := ((b73) ∨ (b77))
  let b79 : Prop := ((p5) ∧ (b78))
  let b80 : Prop := ((¬p18) ∨ (¬p19))
  let b81 : Prop := ((p16) ∧ (¬p17) ∨ ¬(p16) ∧ (b80))
  let b82 : Prop := ((¬p24) ∧ (¬p25))
  let b83 : Prop := ((p26) ∧ (¬p27))
  let b84 : Prop := ((p23) ∧ (b82) ∨ ¬(p23) ∧ (b83))
  let b85 : Prop := ((p30) ∧ (¬p31))
  let b86 : Prop := ((p29) ∧ (b85))
  let b87 : Prop := ((p28) ∧ (b86))
  let b88 : Prop := ((p22) ∧ (b84) ∨ ¬(p22) ∧ (b87))
  let b89 : Prop := ((¬p32) ∧ (¬p33))
  let b90 : Prop := ((p21) ∧ (b88) ∨ ¬(p21) ∧ (b89))
  let b91 : Prop := ((p20) ∧ (b90))
  let b92 : Prop := ((¬p38) ∨ (¬p39))
  let b93 : Prop := ((p5) ∧ (p37) ∨ ¬(p5) ∧ (b92))
  let b94 : Prop := ((p36) ∧ (b93))
  let b95 : Prop := ((¬p40) ∧ (¬p41))
  let b96 : Prop := ((¬p5) ∧ (b95))
  let b97 : Prop := ((p35) ∧ (b94) ∨ ¬(p35) ∧ (b96))
  let b98 : Prop := ((p34) ∧ (b97))
  let b99 : Prop := ((b91) ∨ (b98))
  let b100 : Prop := ((p42) ∧ (¬p43))
  let b101 : Prop := ((¬p17) ∧ (b100))
  let b102 : Prop := ((p20) ∧ (b101))
  let b103 : Prop := ((p45) ∧ (¬p46))
  let b104 : Prop := ((¬p44) ∧ (b103))
  let b105 : Prop := ((p34) ∧ (b104))
  let b106 : Prop := ((b102) ∨ (b105))
  let b107 : Prop := ((p14) ∧ (b99) ∨ ¬(p14) ∧ (b106))
  let b108 : Prop := ((¬p17) ∧ (p16))
  let b109 : Prop := ((p47) ∧ (¬p33))
  let b110 : Prop := ((p48) ∧ (¬p33))
  let b111 : Prop := ((p49) ∧ (¬p50) ∨ ¬(p49) ∧ (¬p51))
  let b112 : Prop := ((¬p33) ∧ (b111))
  let b113 : Prop := ((p32) ∧ (b110) ∨ ¬(p32) ∧ (b112))
  let b114 : Prop := ((p21) ∧ (b109) ∨ ¬(p21) ∧ (b113))
  let b115 : Prop := ((p20) ∧ (b114))
  let b116 : Prop := ((p36) ∧ (¬p5))
  let b117 : Prop := ((p53) ∧ (¬p5))
  let b118 : Prop := ((p15) ∧ (¬p54) ∨ ¬(p15) ∧ (¬p55))
  let b119 : Prop := ((¬p5) ∧ (b118))
  let b120 : Prop := ((p52) ∧ (b117) ∨ ¬(p52) ∧ (b119))
  let b121 : Prop := ((p35) ∧ (b116) ∨ ¬(p35) ∧ (b120))
  let b122 : Prop := ((p34) ∧ (b121))
  let b123 : Prop := ((b115) ∨ (b122))
  let b124 : Prop := ((¬p17) ∧ (p42))
  let b125 : Prop := ((p20) ∧ (b124))
  let b126 : Prop := ((¬p44) ∧ (p45))
  let b127 : Prop := ((p34) ∧ (b126))
  let b128 : Prop := ((b125) ∨ (b127))
  let b129 : Prop := ((p14) ∧ (b123) ∨ ¬(p14) ∧ (b128))
  let b130 : Prop := ((p60) ∧ (p61))
  let b131 : Prop := ((p58) ∧ (p59) ∨ ¬(p58) ∧ (b130))
  let b132 : Prop := ((p57) ∧ (b131) ∨ ¬(p57) ∧ (¬p62))
  let b133 : Prop := ((p56) ∧ (b132))
  let b134 : Prop := ((p1) ∧ (b133))
  let b135 : Prop := ((¬p65) ∨ (¬p66))
  let b136 : Prop := ((¬p64) ∧ (b135))
  let b137 : Prop := ((p63) ∧ (b136))
  let b138 : Prop := ((p45) ∧ (b137))
  let b139 : Prop := ((¬p5) ∧ (b138))
  let b140 : Prop := ((b134) ∨ (b139))
  let b141 : Prop := ((b129) ∨ (b140))
  let b142 : Prop := ((¬b108) ∨ (b141))
  let b143 : Prop := ((b107) ∨ (b142))
  let b144 : Prop := ((b81) ∨ (b143))
  let b145 : Prop := ((b79) ∨ (b144))
  let b146 : Prop := ((b69) ∨ (b145))
  simp only [ite_prop_iff_or]
  change b146
  apply Classical.byContradiction
  intro bad
  have c43 : p16 → ¬p17 → ¬b81 → False := gateRule0 p16 p17 b80
  have c131 : b108 → p17 → False := gateRule1 p17 p16
  have c132 : b108 → ¬p16 → False := gateRule2 p17 p16
  have c242 : ¬b142 → ¬b108 → False := gateRule3 b108 b141
  have c246 : ¬b143 → b142 → False := gateRule4 b107 b142
  have c248 : ¬b144 → b81 → False := gateRule5 b81 b143
  have c249 : ¬b144 → b143 → False := gateRule4 b81 b143
  have c252 : ¬b145 → b144 → False := gateRule4 b79 b144
  have c255 : ¬b146 → b145 → False := gateRule4 b69 b145
  have c257 : b146 → False := bad
  have c259 : b145 → False := by
    intro h0
    have w0 : ¬b146 := fun hh => c257 hh
    exact c255 w0 h0
  have c261 : b144 → False := by
    intro h0
    have w0 : ¬b145 := fun hh => c259 hh
    exact c252 w0 h0
  have c262 : b81 → False := by
    intro h0
    have w0 : ¬b144 := fun hh => c261 hh
    exact c248 w0 h0
  have c263 : b143 → False := by
    intro h0
    have w0 : ¬b144 := fun hh => c261 hh
    exact c249 w0 h0
  have c265 : b142 → False := by
    intro h0
    have w0 : ¬b143 := fun hh => c263 hh
    exact c246 w0 h0
  have c266 : ¬b108 → False := by
    intro h0
    have w0 : ¬b142 := fun hh => c265 hh
    exact c242 w0 h0
  have c268 : p17 → False := by
    intro h0
    have w0 : b108 := Classical.byContradiction (fun hh => c266 hh)
    exact c131 w0 h0
  have c269 : ¬p16 → False := by
    intro h0
    have w0 : b108 := Classical.byContradiction (fun hh => c266 hh)
    exact c132 w0 h0
  have c272 : False := by
    have w0 : p16 := Classical.byContradiction (fun hh => c269 hh)
    have w1 : ¬p17 := fun hh => c268 hh
    have w2 : ¬b81 := fun hh => c262 hh
    exact c43 w0 w1 w2
  exact c272

private theorem ar31_2_216 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar31_2_217 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -2) → ¬((r3 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar31_2_222 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar31_2_223 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r3 ≤ 1) → False := by omega
private theorem ar31_2_227 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + (-1 * r2)) ≤ 1) → ¬((r2 + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar31_2_228 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar31_2_229 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
theorem u31_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if (r0 ≤ 0) then ((((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r1) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r1 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r1 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r3 + r1 + r2 + k) % 2) = 0) then (((r3 + r1 + r2 + (-1 * k)) ≤ -1) ∧ (if (r3 ≤ 1) then (((2 * r3) + (-1 * r1) + r2) ≤ 2) else ((¬((r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r3 + r1 + (-1 * r2)) ≤ -1))))) else ((¬(r3 ≤ 1)) ∧ (¬((r3 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r3) + (-1 * r1)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))))) else ((((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (((r0 + r1 + r2 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r1) + r2) ≤ 0) else ((¬((r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + r1 + (-1 * r2)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5))) ∨ (((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 7) then (((2 * r0) + r3 + (-1 * r1)) ≤ 2) else (((k + (2 * r0) + (-1 * r2)) ≤ 2) ∧ (((2 * r0) + (-1 * r1)) ≤ -2))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (¬((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 2)) ∧ ((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1)))))) := by
  classical
  let p1 : Prop := (r0 ≤ 0)
  let p2 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p3 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p4 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p5 : Prop := (((2 * r2) + (-1 * k)) ≤ -3)
  let p6 : Prop := (r1 ≥ 1)
  let p7 : Prop := ((r1 + r3 + (-1 * r2)) ≤ -1)
  let p8 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p9 : Prop := ((r3 + (-1 * r2)) ≥ -1)
  let p10 : Prop := (((2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p11 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p12 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p13 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 0)
  let p14 : Prop := ((k + (-2 * r3)) ≤ 1)
  let p15 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let p16 : Prop := (r1 ≤ 0)
  let p17 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p18 : Prop := (((1 + r3 + r1 + r2 + k) % 2) = 0)
  let p19 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ -1)
  let p20 : Prop := (r3 ≤ 1)
  let p21 : Prop := (((2 * r3) + (-1 * r1) + r2) ≤ 2)
  let p22 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p23 : Prop := ((r3 + r1 + (-1 * r2)) ≤ -1)
  let p24 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 0)
  let p25 : Prop := (((2 * k) + (-1 * r3) + (-1 * r1)) ≤ 1)
  let p26 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p27 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p28 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p29 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p31 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p32 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p33 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p34 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p35 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p36 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p37 : Prop := ((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p38 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p39 : Prop := ((r0 + r3 + r1 + (-1 * r2)) ≤ -1)
  let p40 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p41 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p42 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p43 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p44 : Prop := (((2 * r0) + (-1 * r1) + r2) ≤ 0)
  let p45 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p46 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -1)
  let p47 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)
  let p48 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p49 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p50 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p51 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p52 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p53 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p54 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5)
  let p55 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p56 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p57 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 7)
  let p58 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 2)
  let p59 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 2)
  let p60 : Prop := (((2 * r0) + (-1 * r1)) ≤ -2)
  let p61 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p62 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p63 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p64 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let b65 : Prop := ((¬p7) ∧ (¬p8))
  let b66 : Prop := ((p9) ∧ (¬p10))
  let b67 : Prop := ((p6) ∧ (b65) ∨ ¬(p6) ∧ (b66))
  let b68 : Prop := ((p13) ∧ (¬p14))
  let b69 : Prop := ((p12) ∧ (b68))
  let b70 : Prop := ((p11) ∧ (b69))
  let b71 : Prop := ((p5) ∧ (b67) ∨ ¬(p5) ∧ (b70))
  let b72 : Prop := ((¬p15) ∧ (¬p16))
  let b73 : Prop := ((p4) ∧ (b71) ∨ ¬(p4) ∧ (b72))
  let b74 : Prop := ((p3) ∧ (b73))
  let b75 : Prop := ((p2) ∧ (b74))
  let b76 : Prop := ((¬p22) ∨ (¬p23))
  let b77 : Prop := ((p20) ∧ (p21) ∨ ¬(p20) ∧ (b76))
  let b78 : Prop := ((p19) ∧ (b77))
  let b79 : Prop := ((¬p24) ∧ (¬p25))
  let b80 : Prop := ((¬p20) ∧ (b79))
  let b81 : Prop := ((p18) ∧ (b78) ∨ ¬(p18) ∧ (b80))
  let b82 : Prop := ((p17) ∧ (b81))
  let b83 : Prop := ((p28) ∧ (¬p16))
  let b84 : Prop := ((p30) ∧ (¬p16))
  let b85 : Prop := ((p31) ∧ (¬p32) ∨ ¬(p31) ∧ (¬p33))
  let b86 : Prop := ((¬p16) ∧ (b85))
  let b87 : Prop := ((p29) ∧ (b84) ∨ ¬(p29) ∧ (b86))
  let b88 : Prop := ((p27) ∧ (b83) ∨ ¬(p27) ∧ (b87))
  let b89 : Prop := ((p26) ∧ (b88))
  let b90 : Prop := ((b82) ∨ (b89))
  let b91 : Prop := ((b75) ∨ (b90))
  let b92 : Prop := ((p35) ∧ (¬p36))
  let b93 : Prop := ((¬p34) ∧ (b92))
  let b94 : Prop := ((p3) ∧ (b93))
  let b95 : Prop := ((p2) ∧ (b94))
  let b96 : Prop := ((p38) ∧ (¬p39))
  let b97 : Prop := ((¬p37) ∧ (b96))
  let b98 : Prop := ((p17) ∧ (b97))
  let b99 : Prop := ((¬p40) ∧ (p35))
  let b100 : Prop := ((p26) ∧ (b99))
  let b101 : Prop := ((b98) ∨ (b100))
  let b102 : Prop := ((b95) ∨ (b101))
  let b103 : Prop := ((p1) ∧ (b91) ∨ ¬(p1) ∧ (b102))
  let b104 : Prop := ((¬p40) ∧ (p41))
  let b105 : Prop := ((¬p22) ∨ (¬p45))
  let b106 : Prop := ((p1) ∧ (p44) ∨ ¬(p1) ∧ (b105))
  let b107 : Prop := ((p43) ∧ (b106))
  let b108 : Prop := ((¬p46) ∧ (¬p47))
  let b109 : Prop := ((¬p1) ∧ (b108))
  let b110 : Prop := ((p42) ∧ (b107) ∨ ¬(p42) ∧ (b109))
  let b111 : Prop := ((¬p49) ∨ (p50))
  let b112 : Prop := ((p48) ∧ (b111))
  let b113 : Prop := ((¬p53) ∨ (p54))
  let b114 : Prop := ((p52) ∧ (b113))
  let b115 : Prop := ((p51) ∧ (b114))
  let b116 : Prop := ((p59) ∧ (p60))
  let b117 : Prop := ((p57) ∧ (p58) ∨ ¬(p57) ∧ (b116))
  let b118 : Prop := ((¬p56) ∨ (b117))
  let b119 : Prop := ((p55) ∧ (b118))
  let b120 : Prop := ((p38) ∧ (b119))
  let b121 : Prop := ((p63) ∧ (¬p64))
  let b122 : Prop := ((¬p62) ∧ (b121))
  let b123 : Prop := ((p61) ∧ (b122))
  let b124 : Prop := ((b120) ∨ (b123))
  let b125 : Prop := ((b115) ∨ (b124))
  let b126 : Prop := ((b112) ∨ (b125))
  let b127 : Prop := ((p20) ∧ (b110) ∨ ¬(p20) ∧ (b126))
  let b128 : Prop := ((¬b104) ∨ (b127))
  let b129 : Prop := ((b103) ∨ (b128))
  simp only [ite_prop_iff_or]
  change b129
  apply Classical.byContradiction
  intro bad
  have c127 : b104 → p40 → False := gateRule1 p40 p41
  have c150 : ¬b111 → ¬p49 → False := gateRule3 p49 p50
  have c155 : ¬b112 → p48 → b111 → False := gateRule6 p48 b111
  have c156 : ¬b113 → ¬p53 → False := gateRule3 p53 p54
  have c161 : ¬b114 → p52 → b113 → False := gateRule6 p52 b113
  have c164 : ¬b115 → p51 → b114 → False := gateRule6 p51 b114
  have c172 : ¬b118 → ¬p56 → False := gateRule3 p56 b117
  have c177 : ¬b119 → p55 → b118 → False := gateRule6 p55 b118
  have c180 : ¬b120 → p38 → b119 → False := gateRule6 p38 b119
  have c190 : ¬b124 → b120 → False := gateRule5 b120 b123
  have c193 : ¬b125 → b115 → False := gateRule5 b115 b124
  have c194 : ¬b125 → b124 → False := gateRule4 b115 b124
  have c196 : ¬b126 → b112 → False := gateRule5 b112 b125
  have c197 : ¬b126 → b125 → False := gateRule4 b112 b125
  have c201 : ¬p20 → b126 → ¬b127 → False := gateRule7 p20 b110 b126
  have c203 : ¬b128 → ¬b104 → False := gateRule3 b104 b127
  have c204 : ¬b128 → b127 → False := gateRule8 b104 b127
  have c207 : ¬b129 → b128 → False := gateRule4 b103 b128
  have c209 : b129 → False := bad
  have c216 : ¬p38 → False := ar31_2_216 k r0 r1 r2 r3 dom
  have c217 : ¬p51 → ¬p55 → False := ar31_2_217 k r0 r1 r2 r3 dom
  have c222 : ¬p40 → p56 → False := ar31_2_222 k r0 r1 r2 r3 dom
  have c223 : p20 → False := ar31_2_223 k r0 r1 r2 r3 dom
  have c227 : ¬p52 → ¬p48 → False := ar31_2_227 k r0 r1 r2 r3 dom
  have c228 : ¬p40 → p49 → False := ar31_2_228 k r0 r1 r2 r3 dom
  have c229 : ¬p40 → p53 → False := ar31_2_229 k r0 r1 r2 r3 dom
  have c231 : b128 → False := by
    intro h0
    have w0 : ¬b129 := fun hh => c209 hh
    exact c207 w0 h0
  have c232 : ¬b104 → False := by
    intro h0
    have w0 : ¬b128 := fun hh => c231 hh
    exact c203 w0 h0
  have c233 : b127 → False := by
    intro h0
    have w0 : ¬b128 := fun hh => c231 hh
    exact c204 w0 h0
  have c234 : p40 → False := by
    intro h0
    have w0 : b104 := Classical.byContradiction (fun hh => c232 hh)
    exact c127 w0 h0
  have c243 : p56 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c234 hh
    exact c222 w0 h0
  have c244 : ¬b118 → False := by
    intro h0
    have w0 : ¬p56 := fun hh => c243 hh
    exact c172 h0 w0
  have c245 : b126 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c223 hh
    have w1 : ¬b127 := fun hh => c233 hh
    exact c201 w0 h0 w1
  have c246 : b112 → False := by
    intro h0
    have w0 : ¬b126 := fun hh => c245 hh
    exact c196 w0 h0
  have c247 : b125 → False := by
    intro h0
    have w0 : ¬b126 := fun hh => c245 hh
    exact c197 w0 h0
  have c248 : b115 → False := by
    intro h0
    have w0 : ¬b125 := fun hh => c247 hh
    exact c193 w0 h0
  have c249 : b124 → False := by
    intro h0
    have w0 : ¬b125 := fun hh => c247 hh
    exact c194 w0 h0
  have c250 : b120 → False := by
    intro h0
    have w0 : ¬b124 := fun hh => c249 hh
    exact c190 w0 h0
  have c252 : b119 → False := by
    intro h0
    have w0 : ¬b120 := fun hh => c250 hh
    have w1 : p38 := Classical.byContradiction (fun hh => c216 hh)
    exact c180 w0 w1 h0
  have c253 : p55 → False := by
    intro h0
    have w0 : ¬b119 := fun hh => c252 hh
    have w1 : b118 := Classical.byContradiction (fun hh => c244 hh)
    exact c177 w0 h0 w1
  have c254 : ¬p51 → False := by
    intro h0
    have w0 : ¬p55 := fun hh => c253 hh
    exact c217 h0 w0
  have c255 : b114 → False := by
    intro h0
    have w0 : p51 := Classical.byContradiction (fun hh => c254 hh)
    have w1 : ¬b115 := fun hh => c248 hh
    exact c164 w1 w0 h0
  have c256 : p49 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c234 hh
    exact c228 w0 h0
  have c257 : ¬b111 → False := by
    intro h0
    have w0 : ¬p49 := fun hh => c256 hh
    exact c150 h0 w0
  have c258 : p48 → False := by
    intro h0
    have w0 : b111 := Classical.byContradiction (fun hh => c257 hh)
    have w1 : ¬b112 := fun hh => c246 hh
    exact c155 w1 h0 w0
  have c259 : ¬p52 → False := by
    intro h0
    have w0 : ¬p48 := fun hh => c258 hh
    exact c227 h0 w0
  have c260 : b113 → False := by
    intro h0
    have w0 : p52 := Classical.byContradiction (fun hh => c259 hh)
    have w1 : ¬b114 := fun hh => c255 hh
    exact c161 w1 w0 h0
  have c261 : ¬p53 → False := by
    intro h0
    have w0 : ¬b113 := fun hh => c260 hh
    exact c156 w0 h0
  have c265 : False := by
    have w0 : ¬p40 := fun hh => c234 hh
    have w1 : p53 := Classical.byContradiction (fun hh => c261 hh)
    exact c229 w0 w1
  exact c265

private theorem ar31_3_109 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + r2 + (-1 * r3)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar31_3_110 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar31_3_112 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar31_3_113 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + r2 + r3 + (-1 * k)) ≤ 0) → (r0 ≤ 0) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
theorem u31_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))))) := by
  classical
  let p1 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p2 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p3 : Prop := (r0 ≤ 0)
  let p4 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p5 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p6 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p7 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p8 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p9 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p10 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p11 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p12 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p13 : Prop := (r1 ≤ 0)
  let p14 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p15 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p16 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p17 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p19 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p20 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p21 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p22 : Prop := ((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p23 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p24 : Prop := ((r0 + r3 + r1 + (-1 * r2)) ≤ -1)
  let p25 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p26 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p27 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p28 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let b30 : Prop := ((¬p1) ∧ (p2))
  let b31 : Prop := ((¬p7) ∧ (¬p8))
  let b32 : Prop := ((¬p6) ∧ (b31))
  let b33 : Prop := ((¬p6) ∧ (¬p12))
  let b34 : Prop := ((p11) ∧ (b33))
  let b35 : Prop := ((p10) ∧ (b34))
  let b36 : Prop := ((p9) ∨ (b35))
  let b37 : Prop := ((p5) ∧ (b32) ∨ ¬(p5) ∧ (b36))
  let b38 : Prop := ((¬p11) ∧ (¬p13))
  let b39 : Prop := ((p4) ∧ (b37) ∨ ¬(p4) ∧ (b38))
  let b40 : Prop := ((p15) ∧ (¬p16))
  let b41 : Prop := ((¬p1) ∧ (b40))
  let b42 : Prop := ((p14) ∧ (b41))
  let b43 : Prop := ((p15) ∧ (¬p20))
  let b44 : Prop := ((¬p19) ∧ (b43))
  let b45 : Prop := ((p18) ∧ (b44))
  let b46 : Prop := ((p17) ∧ (b45))
  let b47 : Prop := ((p23) ∧ (¬p24))
  let b48 : Prop := ((¬p22) ∧ (b47))
  let b49 : Prop := ((p21) ∧ (b48))
  let b50 : Prop := ((p27) ∧ (¬p28))
  let b51 : Prop := ((¬p26) ∧ (b50))
  let b52 : Prop := ((p25) ∧ (b51))
  let b53 : Prop := ((¬p1) ∧ (p15))
  let b54 : Prop := ((p29) ∧ (b53))
  let b55 : Prop := ((p2) ∧ (¬p16))
  let b56 : Prop := ((¬p1) ∧ (b55))
  let b57 : Prop := ((b54) ∨ (b56))
  let b58 : Prop := ((b52) ∨ (b57))
  let b59 : Prop := ((b49) ∨ (b58))
  let b60 : Prop := ((b46) ∨ (b59))
  let b61 : Prop := ((b42) ∨ (b60))
  let b62 : Prop := ((p3) ∧ (¬b39) ∨ ¬(p3) ∧ (b61))
  let b63 : Prop := ((¬b30) ∨ (b62))
  simp only [ite_prop_iff_or]
  change b63
  apply Classical.byContradiction
  intro bad
  have c1 : b30 → p1 → False := gateRule1 p1 p2
  have c2 : b30 → ¬p2 → False := gateRule2 p1 p2
  have c26 : b38 → p11 → False := gateRule9 p11 p13
  have c32 : ¬p4 → ¬b38 → b39 → False := gateRule10 p4 b37 b38
  have c74 : ¬b53 → ¬p1 → p15 → False := gateRule11 p1 p15
  have c77 : ¬b54 → p29 → b53 → False := gateRule6 p29 b53
  have c80 : ¬b55 → p2 → ¬p16 → False := gateRule12 p2 p16
  have c83 : ¬b56 → ¬p1 → b55 → False := gateRule11 p1 b55
  have c84 : ¬b57 → b54 → False := gateRule5 b54 b56
  have c85 : ¬b57 → b56 → False := gateRule4 b54 b56
  have c88 : ¬b58 → b57 → False := gateRule4 b52 b57
  have c91 : ¬b59 → b58 → False := gateRule4 b49 b58
  have c94 : ¬b60 → b59 → False := gateRule4 b46 b59
  have c97 : ¬b61 → b60 → False := gateRule4 b42 b60
  have c99 : p3 → ¬b39 → ¬b62 → False := gateRule0 p3 b39 b61
  have c101 : ¬p3 → b61 → ¬b62 → False := gateRule13 p3 b39 b61
  have c103 : ¬b63 → ¬b30 → False := gateRule3 b30 b62
  have c104 : ¬b63 → b62 → False := gateRule8 b30 b62
  have c106 : b63 → False := bad
  have c109 : p16 → ¬p29 → False := ar31_3_109 k r0 r1 r2 r3 dom
  have c110 : ¬p15 → False := ar31_3_110 k r0 r1 r2 r3 dom
  have c112 : p4 → p3 → False := ar31_3_112 k r0 r1 r2 r3 dom
  have c113 : ¬p11 → p3 → ¬p1 → False := ar31_3_113 k r0 r1 r2 r3 dom
  have c114 : ¬b30 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c106 hh
    exact c103 w0 h0
  have c115 : b62 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c106 hh
    exact c104 w0 h0
  have c116 : p1 → False := by
    intro h0
    have w0 : b30 := Classical.byContradiction (fun hh => c114 hh)
    exact c1 w0 h0
  have c117 : ¬p2 → False := by
    intro h0
    have w0 : b30 := Classical.byContradiction (fun hh => c114 hh)
    exact c2 w0 h0
  have c118 : ¬b53 → False := by
    intro h0
    have w0 : p15 := Classical.byContradiction (fun hh => c110 hh)
    have w1 : ¬p1 := fun hh => c116 hh
    exact c74 h0 w1 w0
  have c119 : ¬p11 → p3 → False := by
    intro h0 h1
    have w0 : ¬p1 := fun hh => c116 hh
    exact c113 h0 h1 w0
  have c120 : p3 → False := by
    intro h0
    have w0 : ¬b62 := fun hh => c115 hh
    have w1 : b39 := Classical.byContradiction (fun hh => c99 h0 hh w0)
    have w2 : ¬p4 := fun hh => c112 hh h0
    have w3 : p11 := Classical.byContradiction (fun hh => c119 hh h0)
    have w4 : b38 := Classical.byContradiction (fun hh => c32 w2 hh w1)
    exact c26 w4 w3
  have c121 : b61 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c120 hh
    have w1 : ¬b62 := fun hh => c115 hh
    exact c101 w0 h0 w1
  have c123 : b60 → False := by
    intro h0
    have w0 : ¬b61 := fun hh => c121 hh
    exact c97 w0 h0
  have c125 : b59 → False := by
    intro h0
    have w0 : ¬b60 := fun hh => c123 hh
    exact c94 w0 h0
  have c127 : b58 → False := by
    intro h0
    have w0 : ¬b59 := fun hh => c125 hh
    exact c91 w0 h0
  have c129 : b57 → False := by
    intro h0
    have w0 : ¬b58 := fun hh => c127 hh
    exact c88 w0 h0
  have c130 : b54 → False := by
    intro h0
    have w0 : ¬b57 := fun hh => c129 hh
    exact c84 w0 h0
  have c131 : b56 → False := by
    intro h0
    have w0 : ¬b57 := fun hh => c129 hh
    exact c85 w0 h0
  have c132 : p29 → False := by
    intro h0
    have w0 : ¬b54 := fun hh => c130 hh
    have w1 : b53 := Classical.byContradiction (fun hh => c118 hh)
    exact c77 w0 h0 w1
  have c133 : b55 → False := by
    intro h0
    have w0 : ¬b56 := fun hh => c131 hh
    have w1 : ¬p1 := fun hh => c116 hh
    exact c83 w0 w1 h0
  have c134 : p16 → False := by
    intro h0
    have w0 : ¬p29 := fun hh => c132 hh
    exact c109 h0 w0
  have c135 : False := by
    have w0 : ¬b55 := fun hh => c133 hh
    have w1 : ¬p16 := fun hh => c134 hh
    have w2 : p2 := Classical.byContradiction (fun hh => c117 hh)
    exact c80 w0 w2 w1
  exact c135

private theorem ar31_4_103 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r1 + r2 + (-1 * r3)) ≤ -1) → ¬((r2 + (-1 * r3)) ≤ -1) → False := by omega
private theorem ar31_4_104 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar31_4_105 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar31_4_106 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ((r0 + (-1 * r1)) ≤ -2) → False := by omega
theorem u31_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3)) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1)))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p2 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p3 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p4 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p5 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p6 : Prop := (r1 ≤ 1)
  let p7 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p9 : Prop := (r0 ≤ 0)
  let p10 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p11 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p12 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p13 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p14 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p15 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p16 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p17 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p18 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p19 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -3)
  let p20 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p21 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p22 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p23 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let b24 : Prop := ((¬p3) ∧ (p4))
  let b25 : Prop := ((p2) ∧ (b24))
  let b26 : Prop := ((p1) ∧ (b25))
  let b27 : Prop := ((p4) ∧ (¬p5))
  let b28 : Prop := ((¬p3) ∧ (b27))
  let b29 : Prop := ((p1) ∧ (b28))
  let b30 : Prop := ((¬p7) ∨ (¬p8))
  let b31 : Prop := ((¬p4) ∧ (b30))
  let b32 : Prop := ((p1) ∧ (b31))
  let b33 : Prop := ((¬p6) ∧ (b32))
  let b34 : Prop := ((¬p13) ∧ (¬p14))
  let b35 : Prop := ((¬p12) ∧ (b34))
  let b36 : Prop := ((¬p12) ∧ (¬p18))
  let b37 : Prop := ((p17) ∧ (b36))
  let b38 : Prop := ((p16) ∧ (b37))
  let b39 : Prop := ((p15) ∨ (b38))
  let b40 : Prop := ((p11) ∧ (b35) ∨ ¬(p11) ∧ (b39))
  let b41 : Prop := ((¬p17) ∧ (¬p6))
  let b42 : Prop := ((p10) ∧ (b40) ∨ ¬(p10) ∧ (b41))
  let b43 : Prop := ((p1) ∧ (¬p5))
  let b44 : Prop := ((p3) ∧ (¬p19) ∨ ¬(p3) ∧ (b43))
  let b45 : Prop := ((p9) ∧ (b42) ∨ ¬(p9) ∧ (b44))
  let b46 : Prop := ((¬p20) ∧ (p1))
  let b47 : Prop := ((p4) ∧ (¬p23))
  let b48 : Prop := ((¬p22) ∧ (b47))
  let b49 : Prop := ((p21) ∧ (b48))
  let b50 : Prop := ((p1) ∧ (b49))
  let b51 : Prop := ((¬b46) ∨ (b50))
  let b52 : Prop := ((b45) ∨ (b51))
  let b53 : Prop := ((b33) ∨ (b52))
  let b54 : Prop := ((b29) ∨ (b53))
  let b55 : Prop := ((b26) ∨ (b54))
  simp only [ite_prop_iff_or]
  change b55
  apply Classical.byContradiction
  intro bad
  have c3 : ¬b24 → ¬p3 → p4 → False := gateRule11 p3 p4
  have c6 : ¬b25 → p2 → b24 → False := gateRule6 p2 b24
  have c9 : ¬b26 → p1 → b25 → False := gateRule6 p1 b25
  have c12 : ¬b27 → p4 → ¬p5 → False := gateRule12 p4 p5
  have c15 : ¬b28 → ¬p3 → b27 → False := gateRule11 p3 b27
  have c18 : ¬b29 → p1 → b28 → False := gateRule6 p1 b28
  have c19 : ¬b30 → ¬p7 → False := gateRule14 p7 p8
  have c24 : ¬b31 → ¬p4 → b30 → False := gateRule11 p4 b30
  have c27 : ¬b32 → p1 → b31 → False := gateRule6 p1 b31
  have c30 : ¬b33 → ¬p6 → b32 → False := gateRule11 p6 b32
  have c71 : b46 → p20 → False := gateRule1 p20 p1
  have c72 : b46 → ¬p1 → False := gateRule2 p20 p1
  have c86 : ¬b51 → ¬b46 → False := gateRule3 b46 b50
  have c90 : ¬b52 → b51 → False := gateRule4 b45 b51
  have c92 : ¬b53 → b33 → False := gateRule5 b33 b52
  have c93 : ¬b53 → b52 → False := gateRule4 b33 b52
  have c95 : ¬b54 → b29 → False := gateRule5 b29 b53
  have c96 : ¬b54 → b53 → False := gateRule4 b29 b53
  have c98 : ¬b55 → b26 → False := gateRule5 b26 b54
  have c99 : ¬b55 → b54 → False := gateRule4 b26 b54
  have c101 : b55 → False := bad
  have c103 : p5 → ¬p2 → False := ar31_4_103 k r0 r1 r2 r3 dom
  have c104 : p3 → ¬p20 → False := ar31_4_104 k r0 r1 r2 r3 dom
  have c105 : p7 → ¬p20 → False := ar31_4_105 k r0 r1 r2 r3 dom
  have c106 : p6 → p1 → False := ar31_4_106 k r0 r1 r2 r3 dom
  have c107 : b26 → False := by
    intro h0
    have w0 : ¬b55 := fun hh => c101 hh
    exact c98 w0 h0
  have c108 : b54 → False := by
    intro h0
    have w0 : ¬b55 := fun hh => c101 hh
    exact c99 w0 h0
  have c109 : b29 → False := by
    intro h0
    have w0 : ¬b54 := fun hh => c108 hh
    exact c95 w0 h0
  have c110 : b53 → False := by
    intro h0
    have w0 : ¬b54 := fun hh => c108 hh
    exact c96 w0 h0
  have c111 : b33 → False := by
    intro h0
    have w0 : ¬b53 := fun hh => c110 hh
    exact c92 w0 h0
  have c112 : b52 → False := by
    intro h0
    have w0 : ¬b53 := fun hh => c110 hh
    exact c93 w0 h0
  have c114 : b51 → False := by
    intro h0
    have w0 : ¬b52 := fun hh => c112 hh
    exact c90 w0 h0
  have c115 : ¬b46 → False := by
    intro h0
    have w0 : ¬b51 := fun hh => c114 hh
    exact c86 w0 h0
  have c117 : p20 → False := by
    intro h0
    have w0 : b46 := Classical.byContradiction (fun hh => c115 hh)
    exact c71 w0 h0
  have c118 : ¬p1 → False := by
    intro h0
    have w0 : b46 := Classical.byContradiction (fun hh => c115 hh)
    exact c72 w0 h0
  have c119 : b25 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c118 hh)
    have w1 : ¬b26 := fun hh => c107 hh
    exact c9 w1 w0 h0
  have c120 : b28 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c118 hh)
    have w1 : ¬b29 := fun hh => c109 hh
    exact c18 w1 w0 h0
  have c122 : p3 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c117 hh
    exact c104 h0 w0
  have c123 : b27 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c122 hh
    have w1 : ¬b28 := fun hh => c120 hh
    exact c15 w1 w0 h0
  have c124 : p7 → False := by
    intro h0
    have w0 : ¬p20 := fun hh => c117 hh
    exact c105 h0 w0
  have c125 : ¬b30 → False := by
    intro h0
    have w0 : ¬p7 := fun hh => c124 hh
    exact c19 h0 w0
  have c126 : p6 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c118 hh)
    exact c106 h0 w0
  have c127 : b32 → False := by
    intro h0
    have w0 : ¬p6 := fun hh => c126 hh
    have w1 : ¬b33 := fun hh => c111 hh
    exact c30 w1 w0 h0
  have c128 : b31 → False := by
    intro h0
    have w0 : ¬b32 := fun hh => c127 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c118 hh)
    exact c27 w0 w1 h0
  have c129 : ¬p4 → False := by
    intro h0
    have w0 : ¬b31 := fun hh => c128 hh
    have w1 : b30 := Classical.byContradiction (fun hh => c125 hh)
    exact c24 w0 h0 w1
  have c130 : ¬p5 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c129 hh)
    have w1 : ¬b27 := fun hh => c123 hh
    exact c12 w1 w0 h0
  have c131 : ¬b24 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c129 hh)
    have w1 : ¬p3 := fun hh => c122 hh
    exact c3 h0 w1 w0
  have c133 : ¬p2 → False := by
    intro h0
    have w0 : p5 := Classical.byContradiction (fun hh => c130 hh)
    exact c103 w0 h0
  have c134 : False := by
    have w0 : p2 := Classical.byContradiction (fun hh => c133 hh)
    have w1 : b24 := Classical.byContradiction (fun hh => c131 hh)
    have w2 : ¬b25 := fun hh => c119 hh
    exact c6 w2 w0 w1
  exact c134

private theorem ar31_5_208 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar31_5_209 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar31_5_210 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r1 + (-1 * r3)) ≤ -1) → ¬((r3 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar31_5_211 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r2 + (-1 * r1)) ≤ 1) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar31_5_212 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar31_5_213 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → ¬((r0 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar31_5_214 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2) → ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((r1 + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar31_5_217 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -2) → (r2 ≤ 1) → False := by omega
private theorem ar31_5_218 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r2) + (-1 * r3) + (-1 * r1)) ≤ -2) → False := by omega
private theorem ar31_5_219 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + r3 + (-1 * r1)) ≤ -1) → False := by omega
theorem u31_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((((r0 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r3) + (-1 * r1)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r3 + (-1 * r1)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3)) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ (¬((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8) then (((2 * r1) + r0 + (-1 * r2)) ≤ 1) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r2)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r2) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ (¬((r2 + r1 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r2 + r1 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r2 + r1 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -2)) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r1 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))))) ∨ ((¬(r2 ≤ 1)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -2))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p2 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p3 : Prop := ((k + r0 + (-1 * r2) + (-1 * r3) + (-1 * r1)) ≤ -2)
  let p4 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p5 : Prop := ((r0 + r2 + r3 + (-1 * r1)) ≤ -1)
  let p6 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p7 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p8 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p9 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p10 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p11 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p12 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p13 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p14 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p15 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p16 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p17 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)
  let p18 : Prop := (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8)
  let p19 : Prop := (((2 * r1) + r0 + (-1 * r2)) ≤ 1)
  let p20 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 4)
  let p21 : Prop := (((2 * r1) + (-1 * r2)) ≤ -1)
  let p22 : Prop := (r0 ≤ 0)
  let p23 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p24 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p25 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p26 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p27 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p28 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p29 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p31 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p32 : Prop := (r1 ≤ 0)
  let p33 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p34 : Prop := (((2 * r2) + r1 + (-1 * r3)) ≤ 1)
  let p35 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p36 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p37 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1)
  let p38 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 1)
  let p39 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p40 : Prop := (r2 ≤ 1)
  let p41 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -2)
  let p42 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p43 : Prop := (((2 * r0) + r1 + (-3 * r3)) ≤ -3)
  let p44 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p45 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p46 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let b47 : Prop := ((p4) ∧ (¬p5))
  let b48 : Prop := ((¬p3) ∧ (b47))
  let b49 : Prop := ((p2) ∧ (b48))
  let b50 : Prop := ((p1) ∧ (b49))
  let b51 : Prop := ((p9) ∧ (¬p10))
  let b52 : Prop := ((¬p8) ∧ (b51))
  let b53 : Prop := ((p7) ∧ (b52))
  let b54 : Prop := ((p6) ∧ (b53))
  let b55 : Prop := ((¬p13) ∧ (p4))
  let b56 : Prop := ((p12) ∧ (b55))
  let b57 : Prop := ((p11) ∧ (b56))
  let b58 : Prop := ((p1) ∧ (b57))
  let b59 : Prop := ((p4) ∧ (¬p14))
  let b60 : Prop := ((¬p13) ∧ (b59))
  let b61 : Prop := ((p11) ∧ (b60))
  let b62 : Prop := ((p1) ∧ (b61))
  let b63 : Prop := ((¬p15) ∧ (p6))
  let b64 : Prop := ((p20) ∧ (p21))
  let b65 : Prop := ((p18) ∧ (p19) ∨ ¬(p18) ∧ (b64))
  let b66 : Prop := ((¬p17) ∨ (b65))
  let b67 : Prop := ((p1) ∧ (b66))
  let b68 : Prop := ((p16) ∧ (b67))
  let b69 : Prop := ((¬p26) ∧ (¬p27))
  let b70 : Prop := ((¬p25) ∧ (b69))
  let b71 : Prop := ((¬p25) ∧ (¬p31))
  let b72 : Prop := ((p30) ∧ (b71))
  let b73 : Prop := ((p29) ∧ (b72))
  let b74 : Prop := ((p28) ∨ (b73))
  let b75 : Prop := ((p24) ∧ (b70) ∨ ¬(p24) ∧ (b74))
  let b76 : Prop := ((¬p30) ∧ (¬p32))
  let b77 : Prop := ((p23) ∧ (b75) ∨ ¬(p23) ∧ (b76))
  let b78 : Prop := ((p7) ∧ (b77))
  let b79 : Prop := ((¬p35) ∧ (¬p36))
  let b80 : Prop := ((¬p34) ∧ (b79))
  let b81 : Prop := ((¬p34) ∧ (¬p39))
  let b82 : Prop := ((p38) ∧ (b81))
  let b83 : Prop := ((p29) ∧ (b82))
  let b84 : Prop := ((p37) ∨ (b83))
  let b85 : Prop := ((p24) ∧ (b80) ∨ ¬(p24) ∧ (b84))
  let b86 : Prop := ((¬p38) ∧ (¬p40))
  let b87 : Prop := ((p33) ∧ (b85) ∨ ¬(p33) ∧ (b86))
  let b88 : Prop := ((p11) ∧ (b87))
  let b89 : Prop := ((b78) ∨ (b88))
  let b90 : Prop := ((p42) ∧ (¬p10))
  let b91 : Prop := ((p8) ∧ (¬p41) ∨ ¬(p8) ∧ (b90))
  let b92 : Prop := ((p7) ∧ (b91))
  let b93 : Prop := ((p1) ∧ (¬p14))
  let b94 : Prop := ((p13) ∧ (¬p43) ∨ ¬(p13) ∧ (b93))
  let b95 : Prop := ((p11) ∧ (b94))
  let b96 : Prop := ((b92) ∨ (b95))
  let b97 : Prop := ((p22) ∧ (b89) ∨ ¬(p22) ∧ (b96))
  let b98 : Prop := ((¬p45) ∨ (¬p46))
  let b99 : Prop := ((¬p4) ∧ (b98))
  let b100 : Prop := ((p44) ∧ (b99))
  let b101 : Prop := ((p1) ∧ (b100))
  let b102 : Prop := ((¬p40) ∧ (b101))
  let b103 : Prop := ((¬p8) ∧ (p6))
  let b104 : Prop := ((p7) ∧ (b103))
  let b105 : Prop := ((b102) ∨ (b104))
  let b106 : Prop := ((b97) ∨ (b105))
  let b107 : Prop := ((b68) ∨ (b106))
  let b108 : Prop := ((¬b63) ∨ (b107))
  let b109 : Prop := ((b62) ∨ (b108))
  let b110 : Prop := ((b58) ∨ (b109))
  let b111 : Prop := ((b54) ∨ (b110))
  let b112 : Prop := ((b50) ∨ (b111))
  simp only [ite_prop_iff_or]
  change b112
  apply Classical.byContradiction
  intro bad
  have c3 : ¬b47 → p4 → ¬p5 → False := gateRule12 p4 p5
  have c6 : ¬b48 → ¬p3 → b47 → False := gateRule11 p3 b47
  have c9 : ¬b49 → p2 → b48 → False := gateRule6 p2 b48
  have c12 : ¬b50 → p1 → b49 → False := gateRule6 p1 b49
  have c27 : ¬b55 → ¬p13 → p4 → False := gateRule11 p13 p4
  have c30 : ¬b56 → p12 → b55 → False := gateRule6 p12 b55
  have c33 : ¬b57 → p11 → b56 → False := gateRule6 p11 b56
  have c36 : ¬b58 → p1 → b57 → False := gateRule6 p1 b57
  have c49 : b63 → p15 → False := gateRule1 p15 p6
  have c50 : b63 → ¬p6 → False := gateRule2 p15 p6
  have c162 : ¬b98 → ¬p45 → False := gateRule14 p45 p46
  have c167 : ¬b99 → ¬p4 → b98 → False := gateRule11 p4 b98
  have c170 : ¬b100 → p44 → b99 → False := gateRule6 p44 b99
  have c173 : ¬b101 → p1 → b100 → False := gateRule6 p1 b100
  have c176 : ¬b102 → ¬p40 → b101 → False := gateRule11 p40 b101
  have c179 : ¬b103 → ¬p8 → p6 → False := gateRule11 p8 p6
  have c182 : ¬b104 → p7 → b103 → False := gateRule6 p7 b103
  have c183 : ¬b105 → b102 → False := gateRule5 b102 b104
  have c184 : ¬b105 → b104 → False := gateRule4 b102 b104
  have c187 : ¬b106 → b105 → False := gateRule4 b97 b105
  have c190 : ¬b107 → b106 → False := gateRule4 b68 b106
  have c192 : ¬b108 → ¬b63 → False := gateRule3 b63 b107
  have c193 : ¬b108 → b107 → False := gateRule8 b63 b107
  have c196 : ¬b109 → b108 → False := gateRule4 b62 b108
  have c198 : ¬b110 → b58 → False := gateRule5 b58 b109
  have c199 : ¬b110 → b109 → False := gateRule4 b58 b109
  have c202 : ¬b111 → b110 → False := gateRule4 b54 b110
  have c204 : ¬b112 → b50 → False := gateRule5 b50 b111
  have c205 : ¬b112 → b111 → False := gateRule4 b50 b111
  have c207 : b112 → False := bad
  have c208 : ¬p11 → ¬p7 → False := ar31_5_208 k r0 r1 r2 r3 dom
  have c209 : p8 → ¬p15 → False := ar31_5_209 k r0 r1 r2 r3 dom
  have c210 : ¬p12 → ¬p2 → False := ar31_5_210 k r0 r1 r2 r3 dom
  have c211 : ¬p44 → ¬p7 → False := ar31_5_211 k r0 r1 r2 r3 dom
  have c212 : ¬p15 → p13 → False := ar31_5_212 k r0 r1 r2 r3 dom
  have c213 : p6 → ¬p1 → False := ar31_5_213 k r0 r1 r2 r3 dom
  have c214 : p45 → ¬p15 → ¬p7 → False := ar31_5_214 k r0 r1 r2 r3 dom
  have c217 : p6 → p40 → False := ar31_5_217 k r0 r1 r2 r3 dom
  have c218 : ¬p15 → p3 → False := ar31_5_218 k r0 r1 r2 r3 dom
  have c219 : p5 → False := ar31_5_219 k r0 r1 r2 r3 dom
  have c220 : b50 → False := by
    intro h0
    have w0 : ¬b112 := fun hh => c207 hh
    exact c204 w0 h0
  have c221 : b111 → False := by
    intro h0
    have w0 : ¬b112 := fun hh => c207 hh
    exact c205 w0 h0
  have c223 : b110 → False := by
    intro h0
    have w0 : ¬b111 := fun hh => c221 hh
    exact c202 w0 h0
  have c224 : b58 → False := by
    intro h0
    have w0 : ¬b110 := fun hh => c223 hh
    exact c198 w0 h0
  have c225 : b109 → False := by
    intro h0
    have w0 : ¬b110 := fun hh => c223 hh
    exact c199 w0 h0
  have c227 : b108 → False := by
    intro h0
    have w0 : ¬b109 := fun hh => c225 hh
    exact c196 w0 h0
  have c228 : ¬b63 → False := by
    intro h0
    have w0 : ¬b108 := fun hh => c227 hh
    exact c192 w0 h0
  have c229 : b107 → False := by
    intro h0
    have w0 : ¬b108 := fun hh => c227 hh
    exact c193 w0 h0
  have c230 : p15 → False := by
    intro h0
    have w0 : b63 := Classical.byContradiction (fun hh => c228 hh)
    exact c49 w0 h0
  have c231 : ¬p6 → False := by
    intro h0
    have w0 : b63 := Classical.byContradiction (fun hh => c228 hh)
    exact c50 w0 h0
  have c233 : b106 → False := by
    intro h0
    have w0 : ¬b107 := fun hh => c229 hh
    exact c190 w0 h0
  have c236 : b105 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c233 hh
    exact c187 w0 h0
  have c237 : b102 → False := by
    intro h0
    have w0 : ¬b105 := fun hh => c236 hh
    exact c183 w0 h0
  have c238 : b104 → False := by
    intro h0
    have w0 : ¬b105 := fun hh => c236 hh
    exact c184 w0 h0
  have c239 : p8 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c230 hh
    exact c209 h0 w0
  have c240 : ¬b103 → False := by
    intro h0
    have w0 : ¬p8 := fun hh => c239 hh
    have w1 : p6 := Classical.byContradiction (fun hh => c231 hh)
    exact c179 h0 w0 w1
  have c241 : p7 → False := by
    intro h0
    have w0 : b103 := Classical.byContradiction (fun hh => c240 hh)
    have w1 : ¬b104 := fun hh => c238 hh
    exact c182 w1 h0 w0
  have c244 : ¬p11 → False := by
    intro h0
    have w0 : ¬p7 := fun hh => c241 hh
    exact c208 h0 w0
  have c245 : ¬p44 → False := by
    intro h0
    have w0 : ¬p7 := fun hh => c241 hh
    exact c211 h0 w0
  have c246 : p13 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c230 hh
    exact c212 w0 h0
  have c247 : ¬p1 → False := by
    intro h0
    have w0 : p6 := Classical.byContradiction (fun hh => c231 hh)
    exact c213 w0 h0
  have c248 : b49 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c247 hh)
    have w1 : ¬b50 := fun hh => c220 hh
    exact c12 w1 w0 h0
  have c249 : b57 → False := by
    intro h0
    have w0 : p1 := Classical.byContradiction (fun hh => c247 hh)
    have w1 : ¬b58 := fun hh => c224 hh
    exact c36 w1 w0 h0
  have c251 : b56 → False := by
    intro h0
    have w0 : ¬b57 := fun hh => c249 hh
    have w1 : p11 := Classical.byContradiction (fun hh => c244 hh)
    exact c33 w0 w1 h0
  have c254 : p45 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c230 hh
    have w1 : ¬p7 := fun hh => c241 hh
    exact c214 h0 w0 w1
  have c255 : ¬b98 → False := by
    intro h0
    have w0 : ¬p45 := fun hh => c254 hh
    exact c162 h0 w0
  have c256 : p40 → False := by
    intro h0
    have w0 : p6 := Classical.byContradiction (fun hh => c231 hh)
    exact c217 w0 h0
  have c257 : b101 → False := by
    intro h0
    have w0 : ¬p40 := fun hh => c256 hh
    have w1 : ¬b102 := fun hh => c237 hh
    exact c176 w1 w0 h0
  have c258 : b100 → False := by
    intro h0
    have w0 : ¬b101 := fun hh => c257 hh
    have w1 : p1 := Classical.byContradiction (fun hh => c247 hh)
    exact c173 w0 w1 h0
  have c259 : b99 → False := by
    intro h0
    have w0 : ¬b100 := fun hh => c258 hh
    have w1 : p44 := Classical.byContradiction (fun hh => c245 hh)
    exact c170 w0 w1 h0
  have c260 : ¬p4 → False := by
    intro h0
    have w0 : ¬b99 := fun hh => c259 hh
    have w1 : b98 := Classical.byContradiction (fun hh => c255 hh)
    exact c167 w0 h0 w1
  have c262 : ¬b55 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c260 hh)
    have w1 : ¬p13 := fun hh => c246 hh
    exact c27 h0 w1 w0
  have c264 : p12 → False := by
    intro h0
    have w0 : b55 := Classical.byContradiction (fun hh => c262 hh)
    have w1 : ¬b56 := fun hh => c251 hh
    exact c30 w1 h0 w0
  have c266 : ¬p2 → False := by
    intro h0
    have w0 : ¬p12 := fun hh => c264 hh
    exact c210 w0 h0
  have c268 : b48 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c266 hh)
    have w1 : ¬b49 := fun hh => c248 hh
    exact c9 w1 w0 h0
  have c270 : p3 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c230 hh
    exact c218 w0 h0
  have c271 : b47 → False := by
    intro h0
    have w0 : ¬p3 := fun hh => c270 hh
    have w1 : ¬b48 := fun hh => c268 hh
    exact c6 w1 w0 h0
  have c272 : ¬p5 → False := by
    intro h0
    have w0 : ¬b47 := fun hh => c271 hh
    have w1 : p4 := Classical.byContradiction (fun hh => c260 hh)
    exact c3 w0 w1 h0
  have c273 : False := by
    have w0 : p5 := Classical.byContradiction (fun hh => c272 hh)
    exact c219 w0
  exact c273

private theorem ar31_6_916 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) → False := by omega
private theorem ar31_6_923 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -2) → ¬(r1 ≤ 1) → (r0 ≤ 0) → False := by omega
private theorem ar31_6_926 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r2)) ≤ -1) → ((r2 + (-1 * r1)) ≤ 0) → False := by omega
private theorem ar31_6_931 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → False := by omega
private theorem ar31_6_932 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
private theorem ar31_6_938 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((r1 + r2 + r3 + (-1 * k)) ≤ 0) → False := by omega
private theorem ar31_6_942 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -2) → ¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1) → (r0 ≤ 0) → False := by omega
private theorem ar31_6_943 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar31_6_944 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0) → False := by omega
private theorem ar31_6_945 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar31_6_948 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
private theorem ar31_6_949 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) → ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) → False := by omega
theorem u31_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ ((r1 + (-1 * r2)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬(((if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 4) then (((3 * r1) + r0 + (-1 * r2)) ≤ 0) else (((r1 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 1) then (((2 * r1) + (-1 * r2) + r3) ≤ 2) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 1))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r1 ≤ 1))) else ((¬(r1 ≤ 1)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 2) then (¬((r1 + (-1 * r3) + k) ≤ 2)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)))))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) ∨ ((r1 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r2 + k + r3) % 2) = 0)) ∧ (¬((r0 + r2 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r2 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 2)))))) ∧ ((((r2 + (-1 * r0)) ≤ 1) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + (-1 * r2) + r0 + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 2))) ∨ ((r2 ≤ 1) ∧ ((((k + (-1 * r3)) ≤ 0) ∧ (¬(((r0 + r1 + k + r3) % 2) = 0)) ∧ (¬((r0 + r1 + k + (-1 * r3)) ≤ -2)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0)) ∧ (¬(r1 ≤ 2))) ∨ (((r3 + (-1 * k)) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r1 + (-1 * r3)) ≤ 2))))) ∨ (if ((r0 + (-1 * r1)) ≤ -2) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (if (r2 ≤ 1) then (((2 * r2) + (-1 * r1) + r3) ≤ 2) else ((¬((r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r2 + r1 + (-1 * r3)) ≤ -1))))) else ((¬(r2 ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ 0) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 3) then (¬((r1 + (-1 * r3) + k) ≤ 1)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0))))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (((r2 + r1 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r2 ≤ 1))) else (if ((r2 + r1 + r3 + (-1 * k)) ≤ 1) then (((r2 + r1 + (-1 * r3)) ≤ 0) ∧ (¬(r2 ≤ 1))) else ((¬(r2 ≤ 1)) ∧ (if ((k + r1 + (-1 * r3)) ≤ 2) then (¬((r2 + (-1 * r3) + k) ≤ 2)) else (¬(((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)))))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2)))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (if ((k + (-1 * r2) + r0 + (-1 * r3) + (-1 * r1)) ≤ -2) then (if ((k + (2 * r2) + (-1 * r0) + r3 + (-1 * r1)) ≤ 4) then (((3 * r2) + r0 + (-1 * r1)) ≤ 0) else (((r2 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r2 + (-1 * r3) + (-2 * r1)) ≤ -1))) else (¬((k + (-1 * r2) + (-1 * r0) + (-1 * r3) + r1) ≤ 2)))) ∨ ((¬(r2 ≤ 1)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3))))) ∧ ((if (r0 ≤ 0) then ((((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r1) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r1 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r1 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r3 + r1 + r2 + k) % 2) = 0) then (((r3 + r1 + r2 + (-1 * k)) ≤ -1) ∧ (if (r3 ≤ 1) then (((2 * r3) + (-1 * r1) + r2) ≤ 2) else ((¬((r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r3 + r1 + (-1 * r2)) ≤ -1))))) else ((¬(r3 ≤ 1)) ∧ (¬((r3 + r1 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r3) + (-1 * r1)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)))))))) else ((((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)))) ∨ (if (r3 ≤ 1) then (if (((r0 + r1 + r2 + k) % 2) = 0) then (((r0 + r1 + r2 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r1) + r2) ≤ 0) else ((¬((r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + r1 + (-1 * r2)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)))) else ((((r2 + (-1 * r3)) ≤ -2) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)) ∨ ((r0 + (3 * r2)) ≤ 4))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ ((¬((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)) ∨ (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5))) ∨ (((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ ((¬((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 7) then (((2 * r0) + r3 + (-1 * r1)) ≤ 2) else (((k + (2 * r0) + (-1 * r2)) ≤ 2) ∧ (((2 * r0) + (-1 * r1)) ≤ -2))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (¬((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 2)) ∧ ((r3 + (-1 * r0)) ≤ 0) ∧ (¬((r3 + r0 + r1 + (-1 * r2)) ≤ -1)))))) ∧ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r1 + (-1 * r3)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∧ ((((r0 + (-1 * r1)) ≤ -2) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3)) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬(r1 ≤ 1)) ∧ ((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ -3)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 1)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r1)) ≤ -2) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1)))) ∧ ((((r0 + (-1 * r2)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r3) + (-1 * r1)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r3 + (-1 * r1)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -2) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -3) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3)) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 0) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r2)) ≤ -3) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))) ∨ (((r1 + (-1 * r0)) ≤ 1) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)) ∨ (if (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8) then (((2 * r1) + r0 + (-1 * r2)) ≤ 1) else (((k + (2 * r1) + (-1 * r3)) ≤ 4) ∧ (((2 * r1) + (-1 * r2)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r2) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)) ∧ (¬((r2 + r1 + (-1 * r3)) ≤ -1))) else ((((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r2 + r1 + r3 + (-1 * k)) ≤ 1) ∧ (¬(((2 * r2) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((r2 + r1 + r3 + (-1 * k)) ≤ -1))))) else ((¬((r2 + r1 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -1) ∧ (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -2)) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r2 + (-1 * r1)) ≤ 0) ∧ (if ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2) then (¬(((2 * r0) + r1 + (-3 * r3)) ≤ -3)) else (((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))))) ∨ ((¬(r2 ≤ 1)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r2)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ ((r0 + (-1 * r1)) ≤ -2))))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -2))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p4 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -1)
  let p5 : Prop := (r1 ≤ 1)
  let p6 : Prop := ((r0 + (-1 * r1)) ≤ -3)
  let p7 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -2)
  let p8 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p9 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p10 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p11 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p12 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)
  let p13 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p14 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p15 : Prop := ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 4)
  let p16 : Prop := (((3 * r1) + r0 + (-1 * r2)) ≤ 0)
  let p17 : Prop := ((r1 + (-1 * r0) + r3) ≤ 3)
  let p18 : Prop := (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -1)
  let p19 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)
  let p20 : Prop := (r0 ≤ 0)
  let p21 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p22 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p23 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 2)
  let p24 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p25 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p26 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p27 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p28 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p29 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r1 + r2 + (-1 * r3)) ≤ 0)
  let p31 : Prop := ((k + r2 + (-1 * r3)) ≤ 2)
  let p32 : Prop := ((r1 + (-1 * r3) + k) ≤ 2)
  let p33 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p34 : Prop := ((k + (-1 * r3)) ≤ 0)
  let p35 : Prop := (((r0 + r2 + k + r3) % 2) = 0)
  let p36 : Prop := ((r0 + r2 + k + (-1 * r3)) ≤ -2)
  let p37 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p38 : Prop := (r2 ≤ 2)
  let p39 : Prop := ((r3 + (-1 * k)) ≤ -1)
  let p40 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p41 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p42 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p43 : Prop := ((r1 + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((k + (-1 * r2) + r0 + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p45 : Prop := ((k + (-1 * r2) + (-1 * r0) + r1 + (-1 * r3)) ≤ 2)
  let p46 : Prop := (r2 ≤ 1)
  let p47 : Prop := (((r0 + r1 + k + r3) % 2) = 0)
  let p48 : Prop := ((r0 + r1 + k + (-1 * r3)) ≤ -2)
  let p49 : Prop := (r1 ≤ 2)
  let p50 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p51 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p52 : Prop := ((k + r1 + (-1 * r3)) ≤ 2)
  let p53 : Prop := ((r1 + (-1 * r2)) ≤ -1)
  let p54 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p55 : Prop := (r1 ≥ 1)
  let p56 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p57 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p58 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p59 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p60 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p61 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p62 : Prop := (r1 ≤ 0)
  let p63 : Prop := ((r2 + (-1 * r1)) ≤ 0)
  let p64 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p65 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ -1)
  let p66 : Prop := (((2 * r2) + (-1 * r1) + r3) ≤ 2)
  let p67 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p68 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p69 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p70 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 1)
  let p71 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p72 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p73 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p74 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p75 : Prop := ((k + r2 + (-1 * r3)) ≤ 3)
  let p76 : Prop := ((r1 + (-1 * r3) + k) ≤ 1)
  let p77 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 1)
  let p78 : Prop := ((r2 + r1 + (-1 * r3)) ≤ 0)
  let p79 : Prop := ((r2 + (-1 * r3) + k) ≤ 2)
  let p80 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ 0)
  let p81 : Prop := ((r3 + (-1 * r1)) ≤ 0)
  let p82 : Prop := ((k + (-1 * r2) + r0 + (-1 * r3) + (-1 * r1)) ≤ -2)
  let p83 : Prop := ((k + (2 * r2) + (-1 * r0) + r3 + (-1 * r1)) ≤ 4)
  let p84 : Prop := (((3 * r2) + r0 + (-1 * r1)) ≤ 0)
  let p85 : Prop := ((r2 + (-1 * r0) + r3) ≤ 3)
  let p86 : Prop := (((2 * k) + r2 + (-1 * r3) + (-2 * r1)) ≤ -1)
  let p87 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3) + r1) ≤ 2)
  let p88 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p89 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p90 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p91 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let p92 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p93 : Prop := (((2 * r2) + (-1 * k)) ≤ -3)
  let p94 : Prop := ((r1 + r3 + (-1 * r2)) ≤ -1)
  let p95 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p96 : Prop := ((r3 + (-1 * r2)) ≥ -1)
  let p97 : Prop := (((2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p98 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p99 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p100 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 0)
  let p101 : Prop := ((k + (-2 * r3)) ≤ 1)
  let p102 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let p103 : Prop := (((1 + r3 + r1 + r2 + k) % 2) = 0)
  let p104 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ -1)
  let p105 : Prop := (r3 ≤ 1)
  let p106 : Prop := (((2 * r3) + (-1 * r1) + r2) ≤ 2)
  let p107 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p108 : Prop := ((r3 + r1 + (-1 * r2)) ≤ -1)
  let p109 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 0)
  let p110 : Prop := (((2 * k) + (-1 * r3) + (-1 * r1)) ≤ 1)
  let p111 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p112 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p113 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p114 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p115 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p116 : Prop := ((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p117 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p118 : Prop := ((r0 + r3 + r1 + (-1 * r2)) ≤ -1)
  let p119 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p120 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p121 : Prop := (((2 * r0) + (-1 * r1) + r2) ≤ 0)
  let p122 : Prop := ((r0 + r1 + (-1 * r2)) ≤ -2)
  let p123 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -1)
  let p124 : Prop := (((2 * k) + (-1 * r0) + (-1 * r1)) ≤ 2)
  let p125 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p126 : Prop := ((r0 + (3 * r2)) ≤ 4)
  let p127 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p128 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p129 : Prop := (((2 * k) + r1 + r3 + (-2 * r2)) ≤ 5)
  let p130 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p131 : Prop := ((k + (-1 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p132 : Prop := (((2 * k) + (2 * r0) + (-1 * r1) + (-1 * r2)) ≤ 7)
  let p133 : Prop := (((2 * r0) + r3 + (-1 * r1)) ≤ 2)
  let p134 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 2)
  let p135 : Prop := (((2 * r0) + (-1 * r1)) ≤ -2)
  let p136 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p137 : Prop := ((k + r3 + (-1 * r0) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p138 : Prop := ((r3 + (-1 * r0)) ≤ 0)
  let p139 : Prop := ((r3 + r0 + r1 + (-1 * r2)) ≤ -1)
  let p140 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p141 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p142 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p143 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p144 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p145 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p146 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p147 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ -1)
  let p148 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -3)
  let p149 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p150 : Prop := ((k + r0 + (-1 * r2) + (-1 * r3) + (-1 * r1)) ≤ -2)
  let p151 : Prop := ((r0 + r2 + r3 + (-1 * r1)) ≤ -1)
  let p152 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p153 : Prop := (((2 * k) + (2 * r1) + (-1 * r2) + (-1 * r3)) ≤ 8)
  let p154 : Prop := (((2 * r1) + r0 + (-1 * r2)) ≤ 1)
  let p155 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 4)
  let p156 : Prop := (((2 * r1) + (-1 * r2)) ≤ -1)
  let p157 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p158 : Prop := (((2 * r2) + r1 + (-1 * r3)) ≤ 1)
  let p159 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ -2)
  let p160 : Prop := (((2 * k) + (-1 * r2) + (-1 * r1)) ≤ -1)
  let p161 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -2)
  let p162 : Prop := (((2 * r0) + r1 + (-3 * r3)) ≤ -3)
  let b163 : Prop := ((¬p3) ∨ (¬p4))
  let b164 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b163))
  let b165 : Prop := ((¬p7) ∨ (¬p8))
  let b166 : Prop := ((¬p6) ∧ (b165))
  let b167 : Prop := ((p1) ∧ (b166))
  let b168 : Prop := ((¬p5) ∧ (b167))
  let b169 : Prop := ((¬p11) ∧ (¬p12))
  let b170 : Prop := ((p10) ∧ (b169))
  let b171 : Prop := ((p9) ∧ (b170))
  let b172 : Prop := ((p17) ∧ (p18))
  let b173 : Prop := ((p15) ∧ (p16) ∨ ¬(p15) ∧ (b172))
  let b174 : Prop := ((p14) ∧ (b173) ∨ ¬(p14) ∧ (¬p19))
  let b175 : Prop := ((p13) ∧ (b174))
  let b176 : Prop := ((p9) ∧ (b175))
  let b177 : Prop := ((¬p24) ∨ (¬p25))
  let b178 : Prop := ((p5) ∧ (p23) ∨ ¬(p5) ∧ (b177))
  let b179 : Prop := ((p22) ∧ (b178))
  let b180 : Prop := ((¬p26) ∧ (¬p27))
  let b181 : Prop := ((¬p5) ∧ (b180))
  let b182 : Prop := ((p21) ∧ (b179) ∨ ¬(p21) ∧ (b181))
  let b183 : Prop := ((p1) ∧ (¬p28))
  let b184 : Prop := ((¬p2) ∧ (b183))
  let b185 : Prop := ((p20) ∧ (b182) ∨ ¬(p20) ∧ (b184))
  let b186 : Prop := ((p22) ∧ (¬p5))
  let b187 : Prop := ((p30) ∧ (¬p5))
  let b188 : Prop := ((p31) ∧ (¬p32) ∨ ¬(p31) ∧ (¬p33))
  let b189 : Prop := ((¬p5) ∧ (b188))
  let b190 : Prop := ((p29) ∧ (b187) ∨ ¬(p29) ∧ (b189))
  let b191 : Prop := ((p21) ∧ (b186) ∨ ¬(p21) ∧ (b190))
  let b192 : Prop := ((¬p2) ∧ (p1))
  let b193 : Prop := ((p20) ∧ (b191) ∨ ¬(p20) ∧ (b192))
  let b194 : Prop := ((¬p37) ∧ (¬p38))
  let b195 : Prop := ((¬p36) ∧ (b194))
  let b196 : Prop := ((¬p35) ∧ (b195))
  let b197 : Prop := ((p34) ∧ (b196))
  let b198 : Prop := ((¬p20) ∧ (¬p31))
  let b199 : Prop := ((¬p41) ∧ (b198))
  let b200 : Prop := ((¬p40) ∧ (b199))
  let b201 : Prop := ((p39) ∧ (b200))
  let b202 : Prop := ((b197) ∨ (b201))
  let b203 : Prop := ((p5) ∧ (b202))
  let b204 : Prop := ((b193) ∨ (b203))
  let b205 : Prop := ((b185) ∨ (b204))
  let b206 : Prop := ((b176) ∨ (b205))
  let b207 : Prop := ((b171) ∨ (b206))
  let b208 : Prop := ((b168) ∨ (b207))
  let b209 : Prop := ((b164) ∨ (b208))
  let b210 : Prop := ((¬p44) ∧ (¬p45))
  let b211 : Prop := ((p43) ∧ (b210))
  let b212 : Prop := ((p42) ∧ (b211))
  let b213 : Prop := ((¬p37) ∧ (¬p49))
  let b214 : Prop := ((¬p48) ∧ (b213))
  let b215 : Prop := ((¬p47) ∧ (b214))
  let b216 : Prop := ((p34) ∧ (b215))
  let b217 : Prop := ((¬p20) ∧ (¬p52))
  let b218 : Prop := ((¬p51) ∧ (b217))
  let b219 : Prop := ((¬p50) ∧ (b218))
  let b220 : Prop := ((p39) ∧ (b219))
  let b221 : Prop := ((b216) ∨ (b220))
  let b222 : Prop := ((p46) ∧ (b221))
  let b223 : Prop := ((¬p25) ∧ (¬p56))
  let b224 : Prop := ((p57) ∧ (¬p58))
  let b225 : Prop := ((p55) ∧ (b223) ∨ ¬(p55) ∧ (b224))
  let b226 : Prop := ((p26) ∧ (¬p61))
  let b227 : Prop := ((p60) ∧ (b226))
  let b228 : Prop := ((p59) ∧ (b227))
  let b229 : Prop := ((p54) ∧ (b225) ∨ ¬(p54) ∧ (b228))
  let b230 : Prop := ((¬p29) ∧ (¬p62))
  let b231 : Prop := ((p21) ∧ (b229) ∨ ¬(p21) ∧ (b230))
  let b232 : Prop := ((p53) ∧ (b231))
  let b233 : Prop := ((¬p67) ∨ (¬p68))
  let b234 : Prop := ((p46) ∧ (p66) ∨ ¬(p46) ∧ (b233))
  let b235 : Prop := ((p65) ∧ (b234))
  let b236 : Prop := ((¬p69) ∧ (¬p70))
  let b237 : Prop := ((¬p46) ∧ (b236))
  let b238 : Prop := ((p64) ∧ (b235) ∨ ¬(p64) ∧ (b237))
  let b239 : Prop := ((p63) ∧ (b238))
  let b240 : Prop := ((b232) ∨ (b239))
  let b241 : Prop := ((p71) ∧ (¬p28))
  let b242 : Prop := ((¬p2) ∧ (b241))
  let b243 : Prop := ((p53) ∧ (b242))
  let b244 : Prop := ((p73) ∧ (¬p74))
  let b245 : Prop := ((¬p72) ∧ (b244))
  let b246 : Prop := ((p63) ∧ (b245))
  let b247 : Prop := ((b243) ∨ (b246))
  let b248 : Prop := ((p20) ∧ (b240) ∨ ¬(p20) ∧ (b247))
  let b249 : Prop := ((p22) ∧ (¬p62))
  let b250 : Prop := ((p30) ∧ (¬p62))
  let b251 : Prop := ((p75) ∧ (¬p76) ∨ ¬(p75) ∧ (¬p33))
  let b252 : Prop := ((¬p62) ∧ (b251))
  let b253 : Prop := ((p29) ∧ (b250) ∨ ¬(p29) ∧ (b252))
  let b254 : Prop := ((p21) ∧ (b249) ∨ ¬(p21) ∧ (b253))
  let b255 : Prop := ((p53) ∧ (b254))
  let b256 : Prop := ((p65) ∧ (¬p46))
  let b257 : Prop := ((p78) ∧ (¬p46))
  let b258 : Prop := ((p52) ∧ (¬p79) ∨ ¬(p52) ∧ (¬p80))
  let b259 : Prop := ((¬p46) ∧ (b258))
  let b260 : Prop := ((p77) ∧ (b257) ∨ ¬(p77) ∧ (b259))
  let b261 : Prop := ((p64) ∧ (b256) ∨ ¬(p64) ∧ (b260))
  let b262 : Prop := ((p63) ∧ (b261))
  let b263 : Prop := ((b255) ∨ (b262))
  let b264 : Prop := ((¬p2) ∧ (p71))
  let b265 : Prop := ((p53) ∧ (b264))
  let b266 : Prop := ((¬p72) ∧ (p73))
  let b267 : Prop := ((p63) ∧ (b266))
  let b268 : Prop := ((b265) ∨ (b267))
  let b269 : Prop := ((p20) ∧ (b263) ∨ ¬(p20) ∧ (b268))
  let b270 : Prop := ((p85) ∧ (p86))
  let b271 : Prop := ((p83) ∧ (p84) ∨ ¬(p83) ∧ (b270))
  let b272 : Prop := ((p82) ∧ (b271) ∨ ¬(p82) ∧ (¬p87))
  let b273 : Prop := ((p81) ∧ (b272))
  let b274 : Prop := ((p42) ∧ (b273))
  let b275 : Prop := ((¬p90) ∨ (¬p91))
  let b276 : Prop := ((¬p89) ∧ (b275))
  let b277 : Prop := ((p88) ∧ (b276))
  let b278 : Prop := ((p73) ∧ (b277))
  let b279 : Prop := ((¬p46) ∧ (b278))
  let b280 : Prop := ((b274) ∨ (b279))
  let b281 : Prop := ((b269) ∨ (b280))
  let b282 : Prop := ((b248) ∨ (b281))
  let b283 : Prop := ((b164) ∨ (b282))
  let b284 : Prop := ((b222) ∨ (b283))
  let b285 : Prop := ((b212) ∨ (b284))
  let b286 : Prop := ((¬p94) ∧ (¬p95))
  let b287 : Prop := ((p96) ∧ (¬p97))
  let b288 : Prop := ((p55) ∧ (b286) ∨ ¬(p55) ∧ (b287))
  let b289 : Prop := ((p100) ∧ (¬p101))
  let b290 : Prop := ((p99) ∧ (b289))
  let b291 : Prop := ((p98) ∧ (b290))
  let b292 : Prop := ((p93) ∧ (b288) ∨ ¬(p93) ∧ (b291))
  let b293 : Prop := ((¬p102) ∧ (¬p62))
  let b294 : Prop := ((p92) ∧ (b292) ∨ ¬(p92) ∧ (b293))
  let b295 : Prop := ((p13) ∧ (b294))
  let b296 : Prop := ((p43) ∧ (b295))
  let b297 : Prop := ((¬p107) ∨ (¬p108))
  let b298 : Prop := ((p105) ∧ (p106) ∨ ¬(p105) ∧ (b297))
  let b299 : Prop := ((p104) ∧ (b298))
  let b300 : Prop := ((¬p109) ∧ (¬p110))
  let b301 : Prop := ((¬p105) ∧ (b300))
  let b302 : Prop := ((p103) ∧ (b299) ∨ ¬(p103) ∧ (b301))
  let b303 : Prop := ((p81) ∧ (b302))
  let b304 : Prop := ((p111) ∧ (¬p62))
  let b305 : Prop := ((p112) ∧ (¬p113) ∨ ¬(p112) ∧ (¬p27))
  let b306 : Prop := ((¬p62) ∧ (b305))
  let b307 : Prop := ((p29) ∧ (b304) ∨ ¬(p29) ∧ (b306))
  let b308 : Prop := ((p21) ∧ (b249) ∨ ¬(p21) ∧ (b307))
  let b309 : Prop := ((p10) ∧ (b308))
  let b310 : Prop := ((b303) ∨ (b309))
  let b311 : Prop := ((b296) ∨ (b310))
  let b312 : Prop := ((p71) ∧ (¬p115))
  let b313 : Prop := ((¬p114) ∧ (b312))
  let b314 : Prop := ((p13) ∧ (b313))
  let b315 : Prop := ((p43) ∧ (b314))
  let b316 : Prop := ((p117) ∧ (¬p118))
  let b317 : Prop := ((¬p116) ∧ (b316))
  let b318 : Prop := ((p81) ∧ (b317))
  let b319 : Prop := ((p10) ∧ (b264))
  let b320 : Prop := ((b318) ∨ (b319))
  let b321 : Prop := ((b315) ∨ (b320))
  let b322 : Prop := ((p20) ∧ (b311) ∨ ¬(p20) ∧ (b321))
  let b323 : Prop := ((¬p107) ∨ (¬p122))
  let b324 : Prop := ((p20) ∧ (p121) ∨ ¬(p20) ∧ (b323))
  let b325 : Prop := ((p120) ∧ (b324))
  let b326 : Prop := ((¬p123) ∧ (¬p124))
  let b327 : Prop := ((¬p20) ∧ (b326))
  let b328 : Prop := ((p119) ∧ (b325) ∨ ¬(p119) ∧ (b327))
  let b329 : Prop := ((¬p125) ∨ (p126))
  let b330 : Prop := ((p24) ∧ (b329))
  let b331 : Prop := ((¬p128) ∨ (p129))
  let b332 : Prop := ((p127) ∧ (b331))
  let b333 : Prop := ((p67) ∧ (b332))
  let b334 : Prop := ((p134) ∧ (p135))
  let b335 : Prop := ((p132) ∧ (p133) ∨ ¬(p132) ∧ (b334))
  let b336 : Prop := ((¬p131) ∨ (b335))
  let b337 : Prop := ((p130) ∧ (b336))
  let b338 : Prop := ((p117) ∧ (b337))
  let b339 : Prop := ((p138) ∧ (¬p139))
  let b340 : Prop := ((¬p137) ∧ (b339))
  let b341 : Prop := ((p136) ∧ (b340))
  let b342 : Prop := ((b338) ∨ (b341))
  let b343 : Prop := ((b333) ∨ (b342))
  let b344 : Prop := ((b330) ∨ (b343))
  let b345 : Prop := ((p105) ∧ (b328) ∨ ¬(p105) ∧ (b344))
  let b346 : Prop := ((b322) ∨ (b345))
  let b347 : Prop := ((¬p142) ∧ (¬p111))
  let b348 : Prop := ((¬p141) ∧ (b347))
  let b349 : Prop := ((¬p141) ∧ (¬p144))
  let b350 : Prop := ((p26) ∧ (b349))
  let b351 : Prop := ((p143) ∧ (b350))
  let b352 : Prop := ((p33) ∨ (b351))
  let b353 : Prop := ((p59) ∧ (b348) ∨ ¬(p59) ∧ (b352))
  let b354 : Prop := ((¬p26) ∧ (¬p62))
  let b355 : Prop := ((p140) ∧ (b353) ∨ ¬(p140) ∧ (b354))
  let b356 : Prop := ((b319) ∨ (b184))
  let b357 : Prop := ((b246) ∨ (b356))
  let b358 : Prop := ((b318) ∨ (b357))
  let b359 : Prop := ((b315) ∨ (b358))
  let b360 : Prop := ((b243) ∨ (b359))
  let b361 : Prop := ((p20) ∧ (¬b355) ∨ ¬(p20) ∧ (b360))
  let b362 : Prop := ((¬p145) ∧ (p6))
  let b363 : Prop := ((p10) ∧ (b362))
  let b364 : Prop := ((p1) ∧ (b363))
  let b365 : Prop := ((p6) ∧ (¬p28))
  let b366 : Prop := ((¬p145) ∧ (b365))
  let b367 : Prop := ((p1) ∧ (b366))
  let b368 : Prop := ((¬p146) ∧ (¬p25))
  let b369 : Prop := ((¬p58) ∧ (b368))
  let b370 : Prop := ((¬p58) ∧ (¬p22))
  let b371 : Prop := ((p29) ∧ (b370))
  let b372 : Prop := ((p143) ∧ (b371))
  let b373 : Prop := ((p147) ∨ (b372))
  let b374 : Prop := ((p59) ∧ (b369) ∨ ¬(p59) ∧ (b373))
  let b375 : Prop := ((¬p29) ∧ (¬p5))
  let b376 : Prop := ((p21) ∧ (b374) ∨ ¬(p21) ∧ (b375))
  let b377 : Prop := ((p145) ∧ (¬p148) ∨ ¬(p145) ∧ (b183))
  let b378 : Prop := ((p20) ∧ (b376) ∨ ¬(p20) ∧ (b377))
  let b379 : Prop := ((p6) ∧ (¬p115))
  let b380 : Prop := ((¬p149) ∧ (b379))
  let b381 : Prop := ((p13) ∧ (b380))
  let b382 : Prop := ((p1) ∧ (b381))
  let b383 : Prop := ((b378) ∨ (b382))
  let b384 : Prop := ((b168) ∨ (b383))
  let b385 : Prop := ((b367) ∨ (b384))
  let b386 : Prop := ((b364) ∨ (b385))
  let b387 : Prop := ((p89) ∧ (¬p151))
  let b388 : Prop := ((¬p150) ∧ (b387))
  let b389 : Prop := ((p81) ∧ (b388))
  let b390 : Prop := ((p73) ∧ (b389))
  let b391 : Prop := ((p53) ∧ (b366))
  let b392 : Prop := ((p1) ∧ (b391))
  let b393 : Prop := ((¬p152) ∧ (p89))
  let b394 : Prop := ((p43) ∧ (b393))
  let b395 : Prop := ((p63) ∧ (b394))
  let b396 : Prop := ((p73) ∧ (b395))
  let b397 : Prop := ((p89) ∧ (¬p74))
  let b398 : Prop := ((¬p152) ∧ (b397))
  let b399 : Prop := ((p63) ∧ (b398))
  let b400 : Prop := ((p73) ∧ (b399))
  let b401 : Prop := ((p155) ∧ (p156))
  let b402 : Prop := ((p153) ∧ (p154) ∨ ¬(p153) ∧ (b401))
  let b403 : Prop := ((¬p12) ∨ (b402))
  let b404 : Prop := ((p73) ∧ (b403))
  let b405 : Prop := ((p9) ∧ (b404))
  let b406 : Prop := ((¬p157) ∧ (b368))
  let b407 : Prop := ((¬p157) ∧ (¬p22))
  let b408 : Prop := ((p29) ∧ (b407))
  let b409 : Prop := ((p143) ∧ (b408))
  let b410 : Prop := ((p147) ∨ (b409))
  let b411 : Prop := ((p59) ∧ (b406) ∨ ¬(p59) ∧ (b410))
  let b412 : Prop := ((p21) ∧ (b411) ∨ ¬(p21) ∧ (b230))
  let b413 : Prop := ((p53) ∧ (b412))
  let b414 : Prop := ((¬p159) ∧ (¬p68))
  let b415 : Prop := ((¬p158) ∧ (b414))
  let b416 : Prop := ((¬p158) ∧ (¬p65))
  let b417 : Prop := ((p77) ∧ (b416))
  let b418 : Prop := ((p143) ∧ (b417))
  let b419 : Prop := ((p160) ∨ (b418))
  let b420 : Prop := ((p59) ∧ (b415) ∨ ¬(p59) ∧ (b419))
  let b421 : Prop := ((¬p77) ∧ (¬p46))
  let b422 : Prop := ((p64) ∧ (b420) ∨ ¬(p64) ∧ (b421))
  let b423 : Prop := ((p63) ∧ (b422))
  let b424 : Prop := ((b413) ∨ (b423))
  let b425 : Prop := ((p145) ∧ (¬p161) ∨ ¬(p145) ∧ (b241))
  let b426 : Prop := ((p53) ∧ (b425))
  let b427 : Prop := ((p152) ∧ (¬p162) ∨ ¬(p152) ∧ (b244))
  let b428 : Prop := ((p63) ∧ (b427))
  let b429 : Prop := ((b426) ∨ (b428))
  let b430 : Prop := ((p20) ∧ (b424) ∨ ¬(p20) ∧ (b429))
  let b431 : Prop := ((¬p145) ∧ (p1))
  let b432 : Prop := ((p53) ∧ (b431))
  let b433 : Prop := ((b279) ∨ (b432))
  let b434 : Prop := ((b430) ∨ (b433))
  let b435 : Prop := ((b405) ∨ (b434))
  let b436 : Prop := ((b400) ∨ (b435))
  let b437 : Prop := ((b396) ∨ (b436))
  let b438 : Prop := ((b392) ∨ (b437))
  let b439 : Prop := ((b390) ∨ (b438))
  let b440 : Prop := ((b386) ∧ (b439))
  let b441 : Prop := ((b361) ∧ (b440))
  let b442 : Prop := ((b346) ∧ (b441))
  let b443 : Prop := ((b285) ∧ (b442))
  let b444 : Prop := ((b209) ∧ (b443))
  let b445 : Prop := ((¬b444) ∨ (b192))
  simp only [ite_prop_iff_or]
  change b445
  apply Classical.byContradiction
  intro bad
  have c14 : b167 → ¬p1 → False := gateRule15 p1 b166
  have c18 : b168 → ¬b167 → False := gateRule2 p5 b167
  have c66 : b183 → ¬p1 → False := gateRule16 p1 p28
  have c69 : b184 → p2 → False := gateRule1 p2 b183
  have c99 : ¬b192 → ¬p2 → p1 → False := gateRule11 p2 p1
  have c253 : b242 → p2 → False := gateRule1 p2 b241
  have c256 : b243 → ¬p53 → False := gateRule15 p53 b242
  have c257 : b243 → ¬b242 → False := gateRule17 p53 b242
  have c262 : b245 → p72 → False := gateRule1 p72 b244
  have c265 : b246 → ¬p63 → False := gateRule15 p63 b245
  have c266 : b246 → ¬b245 → False := gateRule17 p63 b245
  have c326 : b264 → p2 → False := gateRule1 p2 p71
  have c484 : b313 → p114 → False := gateRule1 p114 b312
  have c488 : b314 → ¬b313 → False := gateRule17 p13 b313
  have c491 : b315 → ¬b314 → False := gateRule17 p43 b314
  have c496 : b317 → p116 → False := gateRule1 p116 b316
  have c500 : b318 → ¬b317 → False := gateRule17 p81 b317
  have c503 : b319 → ¬b264 → False := gateRule17 p10 b264
  have c615 : ¬b354 → ¬p26 → ¬p62 → False := gateRule18 p26 p62
  have c618 : ¬p140 → b354 → ¬b355 → False := gateRule7 p140 b353 b354
  have c622 : b356 → ¬b319 → ¬b184 → False := gateRule19 b319 b184
  have c625 : b357 → ¬b246 → ¬b356 → False := gateRule19 b246 b356
  have c628 : b358 → ¬b318 → ¬b357 → False := gateRule19 b318 b357
  have c631 : b359 → ¬b315 → ¬b358 → False := gateRule19 b315 b358
  have c634 : b360 → ¬b243 → ¬b359 → False := gateRule19 b243 b359
  have c636 : p20 → b355 → b361 → False := gateRule20 p20 b355 b360
  have c638 : ¬p20 → ¬b360 → b361 → False := gateRule21 p20 b355 b360
  have c645 : b364 → ¬p1 → False := gateRule15 p1 b363
  have c654 : b367 → ¬p1 → False := gateRule15 p1 b366
  have c660 : b369 → p58 → False := gateRule1 p58 b368
  have c663 : b370 → p58 → False := gateRule9 p58 p22
  have c667 : b371 → ¬b370 → False := gateRule17 p29 b370
  have c670 : b372 → ¬b371 → False := gateRule17 p143 b371
  have c674 : b373 → ¬p147 → ¬b372 → False := gateRule19 p147 b372
  have c676 : p59 → ¬b369 → b374 → False := gateRule22 p59 b369 b373
  have c678 : ¬p59 → ¬b373 → b374 → False := gateRule10 p59 b369 b373
  have c680 : b375 → p5 → False := gateRule23 p29 p5
  have c683 : p21 → ¬b374 → b376 → False := gateRule22 p21 b374 b375
  have c685 : ¬p21 → ¬b375 → b376 → False := gateRule10 p21 b374 b375
  have c689 : ¬p145 → ¬b183 → b377 → False := gateRule21 p145 p148 b183
  have c691 : p20 → ¬b376 → b378 → False := gateRule22 p20 b376 b377
  have c693 : ¬p20 → ¬b377 → b378 → False := gateRule10 p20 b376 b377
  have c703 : b382 → ¬p1 → False := gateRule15 p1 b381
  have c708 : b383 → ¬b378 → ¬b382 → False := gateRule19 b378 b382
  have c711 : b384 → ¬b168 → ¬b383 → False := gateRule19 b168 b383
  have c714 : b385 → ¬b367 → ¬b384 → False := gateRule19 b367 b384
  have c717 : b386 → ¬b364 → ¬b385 → False := gateRule19 b364 b385
  have c859 : b431 → ¬p1 → False := gateRule2 p145 p1
  have c860 : ¬b431 → ¬p145 → p1 → False := gateRule11 p145 p1
  have c861 : b432 → ¬p53 → False := gateRule15 p53 b431
  have c862 : b432 → ¬b431 → False := gateRule17 p53 b431
  have c863 : ¬b432 → p53 → b431 → False := gateRule6 p53 b431
  have c885 : b440 → ¬b386 → False := gateRule15 b386 b439
  have c888 : b441 → ¬b361 → False := gateRule15 b361 b440
  have c889 : b441 → ¬b440 → False := gateRule17 b361 b440
  have c892 : b442 → ¬b441 → False := gateRule17 b346 b441
  have c895 : b443 → ¬b442 → False := gateRule17 b285 b442
  have c898 : b444 → ¬b443 → False := gateRule17 b209 b443
  have c900 : ¬b445 → ¬b444 → False := gateRule3 b444 b192
  have c901 : ¬b445 → b192 → False := gateRule8 b444 b192
  have c903 : b445 → False := bad
  have c916 : p147 → False := ar31_6_916 k r0 r1 r2 r3 dom
  have c923 : ¬p1 → ¬p5 → p20 → False := ar31_6_923 k r0 r1 r2 r3 dom
  have c926 : p53 → p63 → False := ar31_6_926 k r0 r1 r2 r3 dom
  have c931 : p62 → False := ar31_6_931 k r0 r1 r2 r3 dom
  have c932 : p140 → p20 → False := ar31_6_932 k r0 r1 r2 r3 dom
  have c938 : p2 → p26 → False := ar31_6_938 k r0 r1 r2 r3 dom
  have c942 : ¬p1 → ¬p58 → p20 → False := ar31_6_942 k r0 r1 r2 r3 dom
  have c943 : p2 → ¬p116 → False := ar31_6_943 k r0 r1 r2 r3 dom
  have c944 : p2 → ¬p72 → False := ar31_6_944 k r0 r1 r2 r3 dom
  have c945 : p2 → ¬p114 → False := ar31_6_945 k r0 r1 r2 r3 dom
  have c948 : ¬p116 → p145 → False := ar31_6_948 k r0 r1 r2 r3 dom
  have c949 : ¬p2 → p145 → False := ar31_6_949 k r0 r1 r2 r3 dom
  have c950 : ¬b444 → False := by
    intro h0
    have w0 : ¬b445 := fun hh => c903 hh
    exact c900 w0 h0
  have c951 : b192 → False := by
    intro h0
    have w0 : ¬b445 := fun hh => c903 hh
    exact c901 w0 h0
  have c953 : ¬b443 → False := by
    intro h0
    have w0 : b444 := Classical.byContradiction (fun hh => c950 hh)
    exact c898 w0 h0
  have c955 : ¬b442 → False := by
    intro h0
    have w0 : b443 := Classical.byContradiction (fun hh => c953 hh)
    exact c895 w0 h0
  have c957 : ¬b441 → False := by
    intro h0
    have w0 : b442 := Classical.byContradiction (fun hh => c955 hh)
    exact c892 w0 h0
  have c958 : ¬b361 → False := by
    intro h0
    have w0 : b441 := Classical.byContradiction (fun hh => c957 hh)
    exact c888 w0 h0
  have c959 : ¬b440 → False := by
    intro h0
    have w0 : b441 := Classical.byContradiction (fun hh => c957 hh)
    exact c889 w0 h0
  have c960 : ¬b386 → False := by
    intro h0
    have w0 : b440 := Classical.byContradiction (fun hh => c959 hh)
    exact c885 w0 h0
  have c965 : b432 → False := by
    intro h0
    have w0 : ¬b192 := fun hh => c951 hh
    have w1 : ¬p62 := fun hh => c931 hh
    have w2 : b361 := Classical.byContradiction (fun hh => c958 hh)
    have w3 : p53 := Classical.byContradiction (fun hh => c861 h0 hh)
    have w4 : b431 := Classical.byContradiction (fun hh => c862 h0 hh)
    have w5 : ¬p63 := fun hh => c926 w3 hh
    have w6 : p1 := Classical.byContradiction (fun hh => c859 w4 hh)
    have w7 : ¬b246 := fun hh => c265 hh w5
    have w8 : p2 := Classical.byContradiction (fun hh => c99 w0 hh w6)
    have w9 : ¬b184 := fun hh => c69 hh w8
    have w10 : ¬b242 := fun hh => c253 hh w8
    have w11 : ¬b264 := fun hh => c326 hh w8
    have w12 : ¬p26 := fun hh => c938 w8 hh
    have w13 : p116 := Classical.byContradiction (fun hh => c943 w8 hh)
    have w14 : p114 := Classical.byContradiction (fun hh => c945 w8 hh)
    have w15 : ¬b243 := fun hh => c257 hh w10
    have w16 : ¬b319 := fun hh => c503 hh w11
    have w17 : b354 := Classical.byContradiction (fun hh => c615 hh w12 w1)
    have w18 : ¬b317 := fun hh => c496 hh w13
    have w19 : ¬b313 := fun hh => c484 hh w14
    have w20 : ¬b356 := fun hh => c622 hh w16 w9
    have w21 : ¬b318 := fun hh => c500 hh w18
    have w22 : ¬b314 := fun hh => c488 hh w19
    have w23 : ¬b357 := fun hh => c625 hh w7 w20
    have w24 : ¬b315 := fun hh => c491 hh w22
    have w25 : ¬b358 := fun hh => c628 hh w21 w23
    have w26 : ¬b359 := fun hh => c631 hh w24 w25
    have w27 : ¬b360 := fun hh => c634 hh w15 w26
    have w28 : p20 := Classical.byContradiction (fun hh => c638 hh w27 w2)
    have w29 : ¬b355 := fun hh => c636 w28 hh w2
    have w30 : ¬p140 := fun hh => c932 hh w28
    exact c618 w30 w17 w29
  have c966 : b431 → False := by
    intro h0
    have w0 : ¬b432 := fun hh => c965 hh
    have w1 : ¬b192 := fun hh => c951 hh
    have w2 : ¬p62 := fun hh => c931 hh
    have w3 : b361 := Classical.byContradiction (fun hh => c958 hh)
    have w4 : p1 := Classical.byContradiction (fun hh => c859 h0 hh)
    have w5 : ¬p53 := fun hh => c863 w0 hh h0
    have w6 : p2 := Classical.byContradiction (fun hh => c99 w1 hh w4)
    have w7 : ¬b243 := fun hh => c256 hh w5
    have w8 : ¬b184 := fun hh => c69 hh w6
    have w9 : ¬b264 := fun hh => c326 hh w6
    have w10 : ¬p26 := fun hh => c938 w6 hh
    have w11 : p116 := Classical.byContradiction (fun hh => c943 w6 hh)
    have w12 : p72 := Classical.byContradiction (fun hh => c944 w6 hh)
    have w13 : p114 := Classical.byContradiction (fun hh => c945 w6 hh)
    have w14 : ¬b319 := fun hh => c503 hh w9
    have w15 : b354 := Classical.byContradiction (fun hh => c615 hh w10 w2)
    have w16 : ¬b317 := fun hh => c496 hh w11
    have w17 : ¬b245 := fun hh => c262 hh w12
    have w18 : ¬b313 := fun hh => c484 hh w13
    have w19 : ¬b356 := fun hh => c622 hh w14 w8
    have w20 : ¬b318 := fun hh => c500 hh w16
    have w21 : ¬b246 := fun hh => c266 hh w17
    have w22 : ¬b314 := fun hh => c488 hh w18
    have w23 : ¬b357 := fun hh => c625 hh w21 w19
    have w24 : ¬b315 := fun hh => c491 hh w22
    have w25 : ¬b358 := fun hh => c628 hh w20 w23
    have w26 : ¬b359 := fun hh => c631 hh w24 w25
    have w27 : ¬b360 := fun hh => c634 hh w7 w26
    have w28 : p20 := Classical.byContradiction (fun hh => c638 hh w27 w3)
    have w29 : ¬b355 := fun hh => c636 w28 hh w3
    have w30 : ¬p140 := fun hh => c932 hh w28
    exact c618 w30 w15 w29
  have c967 : ¬p145 → False := by
    intro h0
    have w0 : ¬b431 := fun hh => c966 hh
    have w1 : b386 := Classical.byContradiction (fun hh => c960 hh)
    have w2 : ¬p147 := fun hh => c916 hh
    have w3 : ¬p1 := fun hh => c860 w0 h0 hh
    have w4 : ¬b167 := fun hh => c14 hh w3
    have w5 : ¬b183 := fun hh => c66 hh w3
    have w6 : ¬b364 := fun hh => c645 hh w3
    have w7 : ¬b367 := fun hh => c654 hh w3
    have w8 : ¬b382 := fun hh => c703 hh w3
    have w9 : ¬b168 := fun hh => c18 hh w4
    have w10 : ¬b377 := fun hh => c689 h0 w5 hh
    have w11 : b385 := Classical.byContradiction (fun hh => c717 w1 w6 hh)
    have w12 : b384 := Classical.byContradiction (fun hh => c714 w11 w7 hh)
    have w13 : b383 := Classical.byContradiction (fun hh => c711 w12 w9 hh)
    have w14 : b378 := Classical.byContradiction (fun hh => c708 w13 hh w8)
    have w15 : p20 := Classical.byContradiction (fun hh => c693 hh w10 w14)
    have w16 : p5 := Classical.byContradiction (fun hh => c923 w3 hh w15)
    have w17 : p58 := Classical.byContradiction (fun hh => c942 w3 hh w15)
    have w18 : b376 := Classical.byContradiction (fun hh => c691 w15 hh w14)
    have w19 : ¬b375 := fun hh => c680 hh w16
    have w20 : ¬b369 := fun hh => c660 hh w17
    have w21 : ¬b370 := fun hh => c663 hh w17
    have w22 : p21 := Classical.byContradiction (fun hh => c685 hh w19 w18)
    have w23 : ¬b371 := fun hh => c667 hh w21
    have w24 : b374 := Classical.byContradiction (fun hh => c683 w22 hh w18)
    have w25 : ¬b372 := fun hh => c670 hh w23
    have w26 : ¬p59 := fun hh => c676 hh w20 w24
    have w27 : ¬b373 := fun hh => c674 hh w2 w25
    exact c678 w26 w27 w24
  have c971 : ¬p116 → False := by
    intro h0
    have w0 : p145 := Classical.byContradiction (fun hh => c967 hh)
    exact c948 h0 w0
  have c972 : ¬p2 → False := by
    intro h0
    have w0 : p145 := Classical.byContradiction (fun hh => c967 hh)
    exact c949 h0 w0
  have c977 : b317 → False := by
    intro h0
    have w0 : p116 := Classical.byContradiction (fun hh => c971 hh)
    exact c496 h0 w0
  have c978 : b184 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c69 h0 w0
  have c979 : b242 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c253 h0 w0
  have c980 : b264 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c326 h0 w0
  have c983 : p26 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c938 w0 h0
  have c984 : ¬p72 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c944 w0 h0
  have c985 : ¬p114 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c972 hh)
    exact c945 w0 h0
  have c988 : b318 → False := by
    intro h0
    have w0 : ¬b317 := fun hh => c977 hh
    exact c500 h0 w0
  have c989 : b243 → False := by
    intro h0
    have w0 : ¬b242 := fun hh => c979 hh
    exact c257 h0 w0
  have c991 : b319 → False := by
    intro h0
    have w0 : ¬b264 := fun hh => c980 hh
    exact c503 h0 w0
  have c1000 : ¬b354 → False := by
    intro h0
    have w0 : ¬p26 := fun hh => c983 hh
    have w1 : ¬p62 := fun hh => c931 hh
    exact c615 h0 w0 w1
  have c1002 : b245 → False := by
    intro h0
    have w0 : p72 := Classical.byContradiction (fun hh => c984 hh)
    exact c262 h0 w0
  have c1004 : b313 → False := by
    intro h0
    have w0 : p114 := Classical.byContradiction (fun hh => c985 hh)
    exact c484 h0 w0
  have c1007 : b356 → False := by
    intro h0
    have w0 : ¬b319 := fun hh => c991 hh
    have w1 : ¬b184 := fun hh => c978 hh
    exact c622 h0 w0 w1
  have c1015 : b246 → False := by
    intro h0
    have w0 : ¬b245 := fun hh => c1002 hh
    exact c266 h0 w0
  have c1017 : b314 → False := by
    intro h0
    have w0 : ¬b313 := fun hh => c1004 hh
    exact c488 h0 w0
  have c1019 : b357 → False := by
    intro h0
    have w0 : ¬b356 := fun hh => c1007 hh
    have w1 : ¬b246 := fun hh => c1015 hh
    exact c625 h0 w1 w0
  have c1024 : b315 → False := by
    intro h0
    have w0 : ¬b314 := fun hh => c1017 hh
    exact c491 h0 w0
  have c1025 : b358 → False := by
    intro h0
    have w0 : ¬b357 := fun hh => c1019 hh
    have w1 : ¬b318 := fun hh => c988 hh
    exact c628 h0 w1 w0
  have c1028 : b359 → False := by
    intro h0
    have w0 : ¬b358 := fun hh => c1025 hh
    have w1 : ¬b315 := fun hh => c1024 hh
    exact c631 h0 w1 w0
  have c1029 : b360 → False := by
    intro h0
    have w0 : ¬b359 := fun hh => c1028 hh
    have w1 : ¬b243 := fun hh => c989 hh
    exact c634 h0 w1 w0
  have c1030 : ¬p20 → False := by
    intro h0
    have w0 : ¬b360 := fun hh => c1029 hh
    have w1 : b361 := Classical.byContradiction (fun hh => c958 hh)
    exact c638 h0 w0 w1
  have c1034 : b355 → False := by
    intro h0
    have w0 : p20 := Classical.byContradiction (fun hh => c1030 hh)
    have w1 : b361 := Classical.byContradiction (fun hh => c958 hh)
    exact c636 w0 h0 w1
  have c1035 : p140 → False := by
    intro h0
    have w0 : p20 := Classical.byContradiction (fun hh => c1030 hh)
    exact c932 h0 w0
  have c1038 : False := by
    have w0 : ¬p140 := fun hh => c1035 hh
    have w1 : ¬b355 := fun hh => c1034 hh
    have w2 : b354 := Classical.byContradiction (fun hh => c1000 hh)
    exact c618 w0 w2 w1
  exact c1038

end DirectQ4_31
#print axioms DirectQ4_31.u31_6
