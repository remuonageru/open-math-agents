import Mathlib.Data.Int.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.Tauto
namespace DirectQ4_30
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
private theorem gateRule0 (x y : Prop) : ((¬x) ∨ (¬y)) → x → y → False := by tauto

private theorem gateRule1 (x y : Prop) : ((¬x) ∧ (y)) → x → False := by tauto

private theorem gateRule2 (x y : Prop) : ((¬x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule3 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule4 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬x → False := by tauto

private theorem gateRule5 (x y : Prop) : ¬((¬x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule6 (x y : Prop) : ¬((¬x) ∧ (y)) → ¬x → y → False := by tauto

private theorem gateRule7 (x y : Prop) : ¬((x) ∨ (y)) → x → False := by tauto

private theorem gateRule8 (x y : Prop) : ¬((x) ∨ (y)) → y → False := by tauto

private theorem gateRule9 (x y z : Prop) : x → ¬y → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule10 (x y z : Prop) : ¬x → z → ¬((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule11 (x y : Prop) : ¬((¬x) ∨ (y)) → ¬x → False := by tauto

private theorem gateRule12 (x y : Prop) : ¬((¬x) ∨ (y)) → y → False := by tauto

private theorem gateRule13 (x y : Prop) : ¬((x) ∨ (¬y)) → ¬y → False := by tauto

private theorem gateRule14 (x y : Prop) : ((x) ∧ (¬y)) → ¬x → False := by tauto

private theorem gateRule15 (x y : Prop) : ((x) ∧ (y)) → ¬y → False := by tauto

private theorem gateRule16 (x y : Prop) : ((¬x) ∧ (¬y)) → x → False := by tauto

private theorem gateRule17 (x y : Prop) : ((x) ∨ (y)) → ¬x → ¬y → False := by tauto

private theorem gateRule18 (x y z : Prop) : x → ¬y → ((x) ∧ (y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule19 (x y : Prop) : ((¬x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule20 (x y z : Prop) : x → y → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule21 (x y z : Prop) : ¬x → ¬z → ((x) ∧ (¬y) ∨ ¬(x) ∧ (z)) → False := by tauto

private theorem gateRule22 (x y : Prop) : ((x) ∧ (y)) → ¬x → False := by tauto

private theorem gateRule23 (x y : Prop) : ((x) ∧ (¬y)) → y → False := by tauto

private theorem gateRule24 (x y : Prop) : ¬((x) ∨ (¬y)) → x → False := by tauto
private theorem ar30_0_129 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_0_131 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar30_0_132 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 0) → ¬(r0 ≤ 0) → False := by omega
private theorem ar30_0_133 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → (((r0 + r2 + r3 + k) % 2) = 0) → False := by omega
theorem u30_0 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ (if (r1 ≤ 0) then (¬(if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ 0) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))) ∨ ((¬(r0 ≤ 0)) ∧ (¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r1) + r2 + (-3 * r3)) ≤ -1)) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))))))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p3 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := (r1 ≤ 0)
  let p5 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p7 : Prop := (r0 ≤ 0)
  let p8 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ 0)
  let p9 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p10 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -2)
  let p11 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p12 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2)
  let p13 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p14 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p15 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p16 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p17 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p19 : Prop := ((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p20 : Prop := ((r1 + r0 + r3 + (-1 * r2)) ≤ -1)
  let p21 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p22 : Prop := (r1 ≤ 1)
  let p23 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p24 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p26 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p27 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p28 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p29 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p30 : Prop := (((2 * r1) + r2 + (-3 * r3)) ≤ -1)
  let b31 : Prop := ((¬p2) ∨ (¬p3))
  let b32 : Prop := ((¬p1) ∧ (b31))
  let b33 : Prop := ((¬p9) ∨ (¬p10))
  let b34 : Prop := ((p7) ∧ (p8) ∨ ¬(p7) ∧ (b33))
  let b35 : Prop := ((p6) ∧ (b34))
  let b36 : Prop := ((¬p11) ∧ (¬p12))
  let b37 : Prop := ((¬p7) ∧ (b36))
  let b38 : Prop := ((p5) ∧ (b35) ∨ ¬(p5) ∧ (b37))
  let b39 : Prop := ((p15) ∧ (¬p16))
  let b40 : Prop := ((¬p14) ∧ (b39))
  let b41 : Prop := ((p13) ∧ (b40))
  let b42 : Prop := ((¬p14) ∧ (p15))
  let b43 : Prop := ((p17) ∧ (b42))
  let b44 : Prop := ((p13) ∧ (b43))
  let b45 : Prop := ((p15) ∧ (¬p20))
  let b46 : Prop := ((¬p19) ∧ (b45))
  let b47 : Prop := ((p18) ∧ (b46))
  let b48 : Prop := ((p13) ∧ (b47))
  let b49 : Prop := ((¬p21) ∨ (¬p3))
  let b50 : Prop := ((¬p1) ∧ (b49))
  let b51 : Prop := ((¬p7) ∧ (b50))
  let b52 : Prop := ((¬p25) ∧ (¬p10))
  let b53 : Prop := ((¬p24) ∧ (b52))
  let b54 : Prop := ((¬p24) ∧ (¬p6))
  let b55 : Prop := ((p28) ∧ (b54))
  let b56 : Prop := ((p27) ∧ (b55))
  let b57 : Prop := ((p26) ∨ (b56))
  let b58 : Prop := ((p23) ∧ (b53) ∨ ¬(p23) ∧ (b57))
  let b59 : Prop := ((¬p28) ∧ (¬p7))
  let b60 : Prop := ((p5) ∧ (b58) ∨ ¬(p5) ∧ (b59))
  let b61 : Prop := ((p13) ∧ (¬p16))
  let b62 : Prop := ((p14) ∧ (¬p30) ∨ ¬(p14) ∧ (b61))
  let b63 : Prop := ((p29) ∧ (b62))
  let b64 : Prop := ((p22) ∧ (b60) ∨ ¬(p22) ∧ (b63))
  let b65 : Prop := ((b51) ∨ (b64))
  let b66 : Prop := ((b48) ∨ (b65))
  let b67 : Prop := ((b44) ∨ (b66))
  let b68 : Prop := ((b41) ∨ (b67))
  let b69 : Prop := ((p4) ∧ (¬b38) ∨ ¬(p4) ∧ (b68))
  let b70 : Prop := ((¬b32) ∨ (b69))
  simp only [ite_prop_iff_or]
  change b70
  apply Classical.byContradiction
  intro bad
  have c3 : b31 → p2 → p3 → False := gateRule0 p2 p3
  have c4 : b32 → p1 → False := gateRule1 p1 b31
  have c5 : b32 → ¬b31 → False := gateRule2 p1 b31
  have c20 : b37 → p7 → False := gateRule1 p7 b36
  have c26 : ¬p5 → ¬b37 → b38 → False := gateRule3 p5 b35 b37
  have c57 : ¬b49 → ¬p21 → False := gateRule4 p21 p3
  have c58 : ¬b49 → ¬p3 → False := gateRule5 p21 p3
  have c62 : ¬b50 → ¬p1 → b49 → False := gateRule6 p1 b49
  have c65 : ¬b51 → ¬p7 → b50 → False := gateRule6 p7 b50
  have c109 : ¬b65 → b51 → False := gateRule7 b51 b64
  have c113 : ¬b66 → b65 → False := gateRule8 b48 b65
  have c116 : ¬b67 → b66 → False := gateRule8 b44 b66
  have c119 : ¬b68 → b67 → False := gateRule8 b41 b67
  have c121 : p4 → ¬b38 → ¬b69 → False := gateRule9 p4 b38 b68
  have c123 : ¬p4 → b68 → ¬b69 → False := gateRule10 p4 b38 b68
  have c125 : ¬b70 → ¬b32 → False := gateRule11 b32 b69
  have c126 : ¬b70 → b69 → False := gateRule12 b32 b69
  have c128 : b70 → False := bad
  have c129 : p21 → ¬p2 → False := ar30_0_129 k r0 r1 r2 r3 dom
  have c131 : ¬p1 → p7 → ¬p4 → False := ar30_0_131 k r0 r1 r2 r3 dom
  have c132 : p4 → ¬p7 → False := ar30_0_132 k r0 r1 r2 r3 dom
  have c133 : ¬p1 → p7 → p5 → False := ar30_0_133 k r0 r1 r2 r3 dom
  have c134 : ¬b32 → False := by
    intro h0
    have w0 : ¬b70 := fun hh => c128 hh
    exact c125 w0 h0
  have c135 : b69 → False := by
    intro h0
    have w0 : ¬b70 := fun hh => c128 hh
    exact c126 w0 h0
  have c136 : p1 → False := by
    intro h0
    have w0 : b32 := Classical.byContradiction (fun hh => c134 hh)
    exact c4 w0 h0
  have c137 : ¬b31 → False := by
    intro h0
    have w0 : b32 := Classical.byContradiction (fun hh => c134 hh)
    exact c5 w0 h0
  have c138 : p7 → ¬p4 → False := by
    intro h0 h1
    have w0 : ¬p1 := fun hh => c136 hh
    exact c131 w0 h0 h1
  have c139 : p7 → p5 → False := by
    intro h0 h1
    have w0 : ¬p1 := fun hh => c136 hh
    exact c133 w0 h0 h1
  have c140 : p4 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c135 hh
    have w1 : b38 := Classical.byContradiction (fun hh => c121 h0 hh w0)
    have w2 : p7 := Classical.byContradiction (fun hh => c132 h0 hh)
    have w3 : ¬b37 := fun hh => c20 hh w2
    have w4 : ¬p5 := fun hh => c139 w2 hh
    exact c26 w4 w3 w1
  have c141 : b68 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c140 hh
    have w1 : ¬b69 := fun hh => c135 hh
    exact c123 w0 h0 w1
  have c142 : p7 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c140 hh
    exact c138 h0 w0
  have c144 : b67 → False := by
    intro h0
    have w0 : ¬b68 := fun hh => c141 hh
    exact c119 w0 h0
  have c146 : b66 → False := by
    intro h0
    have w0 : ¬b67 := fun hh => c144 hh
    exact c116 w0 h0
  have c148 : b65 → False := by
    intro h0
    have w0 : ¬b66 := fun hh => c146 hh
    exact c113 w0 h0
  have c149 : b51 → False := by
    intro h0
    have w0 : ¬b65 := fun hh => c148 hh
    exact c109 w0 h0
  have c151 : b50 → False := by
    intro h0
    have w0 : ¬b51 := fun hh => c149 hh
    have w1 : ¬p7 := fun hh => c142 hh
    exact c65 w0 w1 h0
  have c152 : b49 → False := by
    intro h0
    have w0 : ¬b50 := fun hh => c151 hh
    have w1 : ¬p1 := fun hh => c136 hh
    exact c62 w0 w1 h0
  have c153 : ¬p21 → False := by
    intro h0
    have w0 : ¬b49 := fun hh => c152 hh
    exact c57 w0 h0
  have c154 : ¬p3 → False := by
    intro h0
    have w0 : ¬b49 := fun hh => c152 hh
    exact c58 w0 h0
  have c155 : ¬p2 → False := by
    intro h0
    have w0 : p21 := Classical.byContradiction (fun hh => c153 hh)
    exact c129 w0 h0
  have c156 : False := by
    have w0 : p2 := Classical.byContradiction (fun hh => c155 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c154 hh)
    have w2 : b31 := Classical.byContradiction (fun hh => c137 hh)
    exact c3 w2 w0 w1
  exact c156

private theorem ar30_1_288 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_1_294 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
theorem u30_1 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ ((r2 ≤ 1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r1 ≤ 0) then ((((r0 + (-1 * r2)) ≤ -2) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ -1) else ((¬((r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (if (((1 + r2 + r0 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r2 ≥ 2) then ((¬((r2 + r0 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0))) else (((r0 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r2) + r0 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 2) ∧ ((r2 + r0 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r0)) ≤ 3)))) else ((¬((r2 + r0 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6) then (((2 * r0) + r1 + (-1 * r2)) ≤ 0) else (((k + (2 * r0) + (-1 * r3)) ≤ 2) ∧ (((2 * r0) + (-1 * r2)) ≤ -3))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r2)) ≤ -2) ∧ (¬((r1 + r2 + r0 + (-1 * r3)) ≤ -1))))) ∨ (if (r2 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3) then (((3 * r0) + r1 + (-1 * r3)) ≤ -3) else (((r0 + (-1 * r1) + r2) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1) then (((3 * r0) + r2 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r2) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)))))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))) ∨ (¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ ((r0 ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))) ∨ (if (r0 ≤ 0) then (((r2 + (-1 * r1)) ≤ 1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else (((r1 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 3)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p5 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p6 : Prop := ((k + (2 * r3) + (-1 * r1)) ≤ 3)
  let p7 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p8 : Prop := (r2 ≤ 1)
  let p9 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p10 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p11 : Prop := (r0 ≤ 0)
  let p12 : Prop := (r1 ≤ 0)
  let p13 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p14 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p15 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p16 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ -1)
  let p17 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p19 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p20 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p21 : Prop := (((1 + r2 + r0 + r3 + k) % 2) = 0)
  let p22 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p23 : Prop := (r2 ≥ 2)
  let p24 : Prop := ((r2 + r0 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p26 : Prop := ((r0 + (-1 * r3)) ≥ -2)
  let p27 : Prop := (((2 * r2) + r0 + (-1 * r3)) ≤ 2)
  let p28 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p29 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 2)
  let p30 : Prop := ((r2 + r0 + r3 + (-1 * k)) ≤ 0)
  let p31 : Prop := ((k + (-2 * r0)) ≤ 3)
  let p32 : Prop := ((r2 + r0 + r3 + (-1 * k)) ≤ 1)
  let p33 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6)
  let p34 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 0)
  let p35 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 2)
  let p36 : Prop := (((2 * r0) + (-1 * r2)) ≤ -3)
  let p37 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p38 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p39 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p40 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p41 : Prop := ((k + r1 + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p42 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p43 : Prop := ((r1 + r2 + r0 + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p45 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)
  let p46 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p47 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p48 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p49 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -3)
  let p50 : Prop := ((r0 + (-1 * r1) + r2) ≤ 3)
  let p51 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p52 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p53 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p54 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p55 : Prop := ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p56 : Prop := (((3 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p57 : Prop := ((r0 + (-1 * r2) + r1) ≤ -1)
  let p58 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1)
  let p59 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)
  let p60 : Prop := (r0 ≥ 1)
  let p61 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p62 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p63 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p64 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p65 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p66 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 1)
  let p67 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p68 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p69 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p70 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p71 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p72 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p73 : Prop := ((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p74 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p75 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p76 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p77 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let b78 : Prop := ((¬p3) ∨ (¬p4))
  let b79 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b78))
  let b80 : Prop := ((p5) ∧ (p6))
  let b81 : Prop := ((p7) ∧ (b80))
  let b82 : Prop := ((¬p10) ∧ (¬p11))
  let b83 : Prop := ((¬p9) ∧ (b82))
  let b84 : Prop := ((p8) ∧ (b83))
  let b85 : Prop := ((¬p17) ∨ (¬p18))
  let b86 : Prop := ((p11) ∧ (p16) ∨ ¬(p11) ∧ (b85))
  let b87 : Prop := ((p15) ∧ (b86))
  let b88 : Prop := ((¬p19) ∧ (¬p20))
  let b89 : Prop := ((¬p11) ∧ (b88))
  let b90 : Prop := ((p14) ∧ (b87) ∨ ¬(p14) ∧ (b89))
  let b91 : Prop := ((p13) ∧ (b90))
  let b92 : Prop := ((¬p24) ∧ (¬p25))
  let b93 : Prop := ((p26) ∧ (¬p27))
  let b94 : Prop := ((p23) ∧ (b92) ∨ ¬(p23) ∧ (b93))
  let b95 : Prop := ((p30) ∧ (¬p31))
  let b96 : Prop := ((p29) ∧ (b95))
  let b97 : Prop := ((p28) ∧ (b96))
  let b98 : Prop := ((p22) ∧ (b94) ∨ ¬(p22) ∧ (b97))
  let b99 : Prop := ((¬p32) ∧ (¬p8))
  let b100 : Prop := ((p21) ∧ (b98) ∨ ¬(p21) ∧ (b99))
  let b101 : Prop := ((p7) ∧ (b100))
  let b102 : Prop := ((b91) ∨ (b101))
  let b103 : Prop := ((p35) ∧ (p36))
  let b104 : Prop := ((p33) ∧ (p34) ∨ ¬(p33) ∧ (b103))
  let b105 : Prop := ((¬p4) ∨ (b104))
  let b106 : Prop := ((p1) ∧ (b105))
  let b107 : Prop := ((p39) ∧ (¬p40))
  let b108 : Prop := ((¬p38) ∧ (b107))
  let b109 : Prop := ((p13) ∧ (b108))
  let b110 : Prop := ((p37) ∧ (b109))
  let b111 : Prop := ((p42) ∧ (¬p43))
  let b112 : Prop := ((¬p41) ∧ (b111))
  let b113 : Prop := ((p7) ∧ (b112))
  let b114 : Prop := ((b110) ∨ (b113))
  let b115 : Prop := ((b106) ∨ (b114))
  let b116 : Prop := ((p12) ∧ (b102) ∨ ¬(p12) ∧ (b115))
  let b117 : Prop := ((¬p45) ∧ (¬p46))
  let b118 : Prop := ((¬p9) ∧ (b117))
  let b119 : Prop := ((p44) ∧ (b118))
  let b120 : Prop := ((p50) ∧ (p51))
  let b121 : Prop := ((p48) ∧ (p49) ∨ ¬(p48) ∧ (b120))
  let b122 : Prop := ((p47) ∧ (b121) ∨ ¬(p47) ∧ (¬p52))
  let b123 : Prop := ((p42) ∧ (b122))
  let b124 : Prop := ((p57) ∧ (p58))
  let b125 : Prop := ((p55) ∧ (p56) ∨ ¬(p55) ∧ (b124))
  let b126 : Prop := ((p54) ∧ (b125) ∨ ¬(p54) ∧ (¬p59))
  let b127 : Prop := ((p53) ∧ (b126))
  let b128 : Prop := ((p13) ∧ (b127))
  let b129 : Prop := ((b123) ∨ (b128))
  let b130 : Prop := ((p8) ∧ (b119) ∨ ¬(p8) ∧ (b129))
  let b131 : Prop := ((¬p18) ∧ (¬p61))
  let b132 : Prop := ((p62) ∧ (¬p63))
  let b133 : Prop := ((p60) ∧ (b131) ∨ ¬(p60) ∧ (b132))
  let b134 : Prop := ((p19) ∧ (¬p65))
  let b135 : Prop := ((p64) ∧ (b134))
  let b136 : Prop := ((p28) ∧ (b135))
  let b137 : Prop := ((p22) ∧ (b133) ∨ ¬(p22) ∧ (b136))
  let b138 : Prop := ((¬p66) ∧ (¬p11))
  let b139 : Prop := ((p14) ∧ (b137) ∨ ¬(p14) ∧ (b138))
  let b140 : Prop := ((p37) ∧ (b108))
  let b141 : Prop := ((p12) ∧ (b139) ∨ ¬(p12) ∧ (b140))
  let b142 : Prop := ((¬p67) ∨ (¬p68))
  let b143 : Prop := ((¬p1) ∧ (b142))
  let b144 : Prop := ((¬p70) ∧ (¬p12))
  let b145 : Prop := ((¬p69) ∧ (b144))
  let b146 : Prop := ((p11) ∧ (b145))
  let b147 : Prop := ((¬p73) ∧ (¬p74))
  let b148 : Prop := ((¬p72) ∧ (b147))
  let b149 : Prop := ((p71) ∧ (b148))
  let b150 : Prop := ((p53) ∧ (b149))
  let b151 : Prop := ((¬p76) ∨ (¬p77))
  let b152 : Prop := ((¬p75) ∧ (b151))
  let b153 : Prop := ((p42) ∧ (b152))
  let b154 : Prop := ((p11) ∧ (b150) ∨ ¬(p11) ∧ (b153))
  let b155 : Prop := ((b146) ∨ (b154))
  let b156 : Prop := ((¬b143) ∨ (b155))
  let b157 : Prop := ((b141) ∨ (b156))
  let b158 : Prop := ((b130) ∨ (b157))
  let b159 : Prop := ((b116) ∨ (b158))
  let b160 : Prop := ((b84) ∨ (b159))
  let b161 : Prop := ((b81) ∨ (b160))
  let b162 : Prop := ((b80) ∨ (b161))
  let b163 : Prop := ((b79) ∨ (b162))
  simp only [ite_prop_iff_or]
  change b163
  apply Classical.byContradiction
  intro bad
  have c1 : ¬b78 → ¬p3 → False := gateRule4 p3 p4
  have c2 : ¬b78 → ¬p4 → False := gateRule5 p3 p4
  have c6 : ¬p1 → b78 → ¬b79 → False := gateRule10 p1 p2 b78
  have c212 : b142 → p67 → p68 → False := gateRule0 p67 p68
  have c213 : b143 → p1 → False := gateRule1 p1 b142
  have c214 : b143 → ¬b142 → False := gateRule2 p1 b142
  have c253 : ¬b156 → ¬b143 → False := gateRule11 b143 b155
  have c257 : ¬b157 → b156 → False := gateRule8 b141 b156
  have c260 : ¬b158 → b157 → False := gateRule8 b130 b157
  have c263 : ¬b159 → b158 → False := gateRule8 b116 b158
  have c266 : ¬b160 → b159 → False := gateRule8 b84 b159
  have c269 : ¬b161 → b160 → False := gateRule8 b81 b160
  have c272 : ¬b162 → b161 → False := gateRule8 b80 b161
  have c274 : ¬b163 → b79 → False := gateRule7 b79 b162
  have c275 : ¬b163 → b162 → False := gateRule8 b79 b162
  have c277 : b163 → False := bad
  have c288 : ¬p67 → p4 → False := ar30_1_288 k r0 r1 r2 r3 dom
  have c294 : ¬p68 → p3 → False := ar30_1_294 k r0 r1 r2 r3 dom
  have c295 : b79 → False := by
    intro h0
    have w0 : ¬b163 := fun hh => c277 hh
    exact c274 w0 h0
  have c296 : b162 → False := by
    intro h0
    have w0 : ¬b163 := fun hh => c277 hh
    exact c275 w0 h0
  have c298 : b161 → False := by
    intro h0
    have w0 : ¬b162 := fun hh => c296 hh
    exact c272 w0 h0
  have c300 : b160 → False := by
    intro h0
    have w0 : ¬b161 := fun hh => c298 hh
    exact c269 w0 h0
  have c302 : b159 → False := by
    intro h0
    have w0 : ¬b160 := fun hh => c300 hh
    exact c266 w0 h0
  have c304 : b158 → False := by
    intro h0
    have w0 : ¬b159 := fun hh => c302 hh
    exact c263 w0 h0
  have c306 : b157 → False := by
    intro h0
    have w0 : ¬b158 := fun hh => c304 hh
    exact c260 w0 h0
  have c308 : b156 → False := by
    intro h0
    have w0 : ¬b157 := fun hh => c306 hh
    exact c257 w0 h0
  have c309 : ¬b143 → False := by
    intro h0
    have w0 : ¬b156 := fun hh => c308 hh
    exact c253 w0 h0
  have c311 : p1 → False := by
    intro h0
    have w0 : b143 := Classical.byContradiction (fun hh => c309 hh)
    exact c213 w0 h0
  have c312 : ¬b142 → False := by
    intro h0
    have w0 : b143 := Classical.byContradiction (fun hh => c309 hh)
    exact c214 w0 h0
  have c315 : b78 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c311 hh
    have w1 : ¬b79 := fun hh => c295 hh
    exact c6 w0 h0 w1
  have c317 : ¬p3 → False := by
    intro h0
    have w0 : ¬b78 := fun hh => c315 hh
    exact c1 w0 h0
  have c318 : ¬p4 → False := by
    intro h0
    have w0 : ¬b78 := fun hh => c315 hh
    exact c2 w0 h0
  have c325 : ¬p67 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c318 hh)
    exact c288 h0 w0
  have c326 : p68 → False := by
    intro h0
    have w0 : p67 := Classical.byContradiction (fun hh => c325 hh)
    have w1 : b142 := Classical.byContradiction (fun hh => c312 hh)
    exact c212 w1 w0 h0
  have c340 : False := by
    have w0 : ¬p68 := fun hh => c326 hh
    have w1 : p3 := Classical.byContradiction (fun hh => c317 hh)
    exact c294 w0 w1
  exact c340

private theorem ar30_2_440 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_2_442 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
theorem u30_2 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r1)) ≤ 3)) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 1) then (((r0 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r0 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r0 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r0) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r0 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r0 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))))) ∨ (if (r0 ≤ 0) then (((r3 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * r1) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r3 + r1 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∧ (¬((k + (2 * r3) + (-1 * r2)) ≤ 2))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 3)) ∨ (¬((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬((r1 + r3 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r3 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ -1) then (((3 * r0) + r3 + (-1 * r2)) ≤ -1) else (((r0 + (-1 * r3) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r3) + (-1 * r1) + r2) ≤ 2)))) ∨ (((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 3) then (((3 * r0) + r1 + (-1 * r2)) ≤ -3) else (((r0 + (-1 * r1) + r3) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))))) ∨ ((r3 ≤ 1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r1 ≤ 0) then ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r0 + r3 + r2 + k) % 2) = 0) then (((r0 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r3) + r2) ≤ -1) else ((¬((r3 + (-1 * r2)) ≤ -1)) ∨ (¬((r0 + r3 + (-1 * r2)) ≤ -1))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r3 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ 1) else ((¬((r2 + (-1 * r3)) ≤ -3)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -3))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if (((1 + r3 + r0 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r3 ≥ 2) then ((¬((r3 + r0 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0))) else (((r0 + (-1 * r2)) ≥ -2) ∧ (¬(((2 * r3) + r0 + (-1 * r2)) ≤ 2)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 2) ∧ ((r3 + r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r0)) ≤ 3)))) else ((¬((r3 + r0 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r3 ≤ 1)))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6) then (((2 * r0) + r1 + (-1 * r2)) ≤ 1) else (((k + (2 * r0) + (-1 * r3)) ≤ 1) ∧ (((2 * r0) + (-1 * r2)) ≤ -2))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r3) + (-1 * r2)) ≤ 6) then (((2 * r0) + r1 + (-1 * r3)) ≤ 0) else (((k + (2 * r0) + (-1 * r2)) ≤ 2) ∧ (((2 * r0) + (-1 * r3)) ≤ -3))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r3)) ≤ -2) ∧ (¬((r1 + r3 + r0 + (-1 * r2)) ≤ -1))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -3))))) ∨ (¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p5 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p6 : Prop := ((k + (2 * r3) + (-1 * r1)) ≤ 3)
  let p7 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p8 : Prop := ((k + (2 * r2) + (-1 * r1)) ≤ 3)
  let p9 : Prop := (r1 ≤ 0)
  let p10 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p11 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p12 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p13 : Prop := (r0 ≤ 0)
  let p14 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 1)
  let p15 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -2)
  let p16 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p17 : Prop := ((r0 + (-1 * r3) + k) ≤ 0)
  let p18 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p19 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p20 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p21 : Prop := (((2 * r2) + (-1 * k)) ≤ -3)
  let p22 : Prop := (r0 ≥ 1)
  let p23 : Prop := ((r0 + r3 + (-1 * r2)) ≤ -1)
  let p24 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p25 : Prop := ((r3 + (-1 * r2)) ≥ -1)
  let p26 : Prop := (((2 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p27 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p28 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p29 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ 0)
  let p30 : Prop := ((k + (-2 * r3)) ≤ 1)
  let p31 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ 1)
  let p32 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p33 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p34 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p35 : Prop := ((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p36 : Prop := ((r1 + r0 + r3 + (-1 * r2)) ≤ -1)
  let p37 : Prop := ((r3 + (-1 * r1) + (-1 * r2) + k) ≤ 0)
  let p38 : Prop := (((1 + r3 + r1 + r2 + k) % 2) = 0)
  let p39 : Prop := ((k + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p40 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 2)
  let p41 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p42 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p43 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p44 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p45 : Prop := ((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 3)
  let p46 : Prop := ((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p47 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p48 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p49 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p50 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ -1)
  let p51 : Prop := (r3 ≤ 1)
  let p52 : Prop := ((r0 + (-1 * r1) + (-1 * r2) + k) ≤ -1)
  let p53 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p54 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2)) ≤ 1)
  let p55 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p56 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p57 : Prop := ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p58 : Prop := ((k + (2 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ -1)
  let p59 : Prop := (((3 * r0) + r3 + (-1 * r2)) ≤ -1)
  let p60 : Prop := ((r0 + (-1 * r3) + r1) ≤ -1)
  let p61 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r2)) ≤ -1)
  let p62 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r1) + r2) ≤ 2)
  let p63 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p64 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p65 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p66 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p67 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 3)
  let p68 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ -3)
  let p69 : Prop := ((r0 + (-1 * r1) + r3) ≤ 3)
  let p70 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -3)
  let p71 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p72 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p73 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ -1)
  let p74 : Prop := (((2 * r0) + (-1 * r3) + r2) ≤ -1)
  let p75 : Prop := ((r3 + (-1 * r2)) ≤ -1)
  let p76 : Prop := (((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1)
  let p77 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ 1)
  let p78 : Prop := ((r2 + (-1 * r3)) ≤ -3)
  let p79 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -3)
  let p80 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p81 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2)
  let p82 : Prop := (((1 + r3 + r0 + r2 + k) % 2) = 0)
  let p83 : Prop := (r3 ≥ 2)
  let p84 : Prop := ((r3 + r0 + (-1 * r2)) ≤ -1)
  let p85 : Prop := ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p86 : Prop := ((r0 + (-1 * r2)) ≥ -2)
  let p87 : Prop := (((2 * r3) + r0 + (-1 * r2)) ≤ 2)
  let p88 : Prop := ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 2)
  let p89 : Prop := ((r3 + r0 + r2 + (-1 * k)) ≤ 0)
  let p90 : Prop := ((k + (-2 * r0)) ≤ 3)
  let p91 : Prop := ((r3 + r0 + r2 + (-1 * k)) ≤ 1)
  let p92 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p93 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6)
  let p94 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 1)
  let p95 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 1)
  let p96 : Prop := (((2 * r0) + (-1 * r2)) ≤ -2)
  let p97 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let p98 : Prop := (((2 * k) + (2 * r0) + (-1 * r3) + (-1 * r2)) ≤ 6)
  let p99 : Prop := (((2 * r0) + r1 + (-1 * r3)) ≤ 0)
  let p100 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 2)
  let p101 : Prop := (((2 * r0) + (-1 * r3)) ≤ -3)
  let p102 : Prop := ((k + r1 + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p103 : Prop := ((r1 + r3 + r0 + (-1 * r2)) ≤ -1)
  let p104 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -3)
  let p105 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let b106 : Prop := ((¬p3) ∨ (¬p4))
  let b107 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b106))
  let b108 : Prop := ((p5) ∧ (p6))
  let b109 : Prop := ((p7) ∧ (p8))
  let b110 : Prop := ((p12) ∧ (¬p13))
  let b111 : Prop := ((p15) ∧ (¬p13))
  let b112 : Prop := ((p16) ∧ (¬p17) ∨ ¬(p16) ∧ (¬p18))
  let b113 : Prop := ((¬p13) ∧ (b112))
  let b114 : Prop := ((p14) ∧ (b111) ∨ ¬(p14) ∧ (b113))
  let b115 : Prop := ((p11) ∧ (b110) ∨ ¬(p11) ∧ (b114))
  let b116 : Prop := ((p10) ∧ (b115))
  let b117 : Prop := ((¬p23) ∧ (¬p24))
  let b118 : Prop := ((p25) ∧ (¬p26))
  let b119 : Prop := ((p22) ∧ (b117) ∨ ¬(p22) ∧ (b118))
  let b120 : Prop := ((p29) ∧ (¬p30))
  let b121 : Prop := ((p28) ∧ (b120))
  let b122 : Prop := ((p27) ∧ (b121))
  let b123 : Prop := ((p21) ∧ (b119) ∨ ¬(p21) ∧ (b122))
  let b124 : Prop := ((¬p31) ∧ (¬p13))
  let b125 : Prop := ((p20) ∧ (b123) ∨ ¬(p20) ∧ (b124))
  let b126 : Prop := ((p19) ∧ (b125))
  let b127 : Prop := ((b116) ∨ (b126))
  let b128 : Prop := ((¬p33) ∧ (p34))
  let b129 : Prop := ((p10) ∧ (b128))
  let b130 : Prop := ((p32) ∧ (b129))
  let b131 : Prop := ((p34) ∧ (¬p36))
  let b132 : Prop := ((¬p35) ∧ (b131))
  let b133 : Prop := ((p19) ∧ (b132))
  let b134 : Prop := ((p32) ∧ (b133))
  let b135 : Prop := ((b130) ∨ (b134))
  let b136 : Prop := ((p9) ∧ (b127) ∨ ¬(p9) ∧ (b135))
  let b137 : Prop := ((¬p39) ∧ (¬p40))
  let b138 : Prop := ((¬p38) ∧ (b137))
  let b139 : Prop := ((p37) ∧ (b138))
  let b140 : Prop := ((p5) ∧ (b139))
  let b141 : Prop := ((¬p42) ∨ (¬p43))
  let b142 : Prop := ((¬p41) ∧ (b141))
  let b143 : Prop := ((p10) ∧ (b142))
  let b144 : Prop := ((¬p45) ∨ (¬p46))
  let b145 : Prop := ((¬p41) ∧ (b144))
  let b146 : Prop := ((p19) ∧ (b145))
  let b147 : Prop := ((p44) ∧ (b146))
  let b148 : Prop := ((b143) ∨ (b147))
  let b149 : Prop := ((p13) ∧ (b140) ∨ ¬(p13) ∧ (b148))
  let b150 : Prop := ((¬p9) ∧ (¬p16))
  let b151 : Prop := ((¬p48) ∧ (b150))
  let b152 : Prop := ((¬p47) ∧ (b151))
  let b153 : Prop := ((p10) ∧ (b152))
  let b154 : Prop := ((¬p50) ∧ (¬p9))
  let b155 : Prop := ((¬p49) ∧ (b154))
  let b156 : Prop := ((p19) ∧ (b155))
  let b157 : Prop := ((b153) ∨ (b156))
  let b158 : Prop := ((p13) ∧ (b157))
  let b159 : Prop := ((¬p54) ∧ (¬p55))
  let b160 : Prop := ((¬p53) ∧ (b159))
  let b161 : Prop := ((p52) ∧ (b160))
  let b162 : Prop := ((p60) ∧ (p61))
  let b163 : Prop := ((p58) ∧ (p59) ∨ ¬(p58) ∧ (b162))
  let b164 : Prop := ((p57) ∧ (b163) ∨ ¬(p57) ∧ (¬p62))
  let b165 : Prop := ((p5) ∧ (b164))
  let b166 : Prop := ((p56) ∧ (b165))
  let b167 : Prop := ((¬p64) ∧ (¬p4))
  let b168 : Prop := ((p63) ∧ (b167))
  let b169 : Prop := ((p69) ∧ (p70))
  let b170 : Prop := ((p67) ∧ (p68) ∨ ¬(p67) ∧ (b169))
  let b171 : Prop := ((p66) ∧ (b170) ∨ ¬(p66) ∧ (¬p71))
  let b172 : Prop := ((p65) ∧ (b171))
  let b173 : Prop := ((p44) ∧ (b172))
  let b174 : Prop := ((b168) ∨ (b173))
  let b175 : Prop := ((b166) ∨ (b174))
  let b176 : Prop := ((p51) ∧ (b161) ∨ ¬(p51) ∧ (b175))
  let b177 : Prop := ((¬p72) ∧ (¬p13))
  let b178 : Prop := ((¬p53) ∧ (b177))
  let b179 : Prop := ((p51) ∧ (b178))
  let b180 : Prop := ((¬p75) ∨ (¬p23))
  let b181 : Prop := ((p13) ∧ (p74) ∨ ¬(p13) ∧ (b180))
  let b182 : Prop := ((p73) ∧ (b181))
  let b183 : Prop := ((¬p29) ∧ (¬p76))
  let b184 : Prop := ((¬p13) ∧ (b183))
  let b185 : Prop := ((p20) ∧ (b182) ∨ ¬(p20) ∧ (b184))
  let b186 : Prop := ((p19) ∧ (b185))
  let b187 : Prop := ((p56) ∧ (b186))
  let b188 : Prop := ((¬p78) ∨ (¬p79))
  let b189 : Prop := ((p13) ∧ (p77) ∨ ¬(p13) ∧ (b188))
  let b190 : Prop := ((p12) ∧ (b189))
  let b191 : Prop := ((¬p80) ∧ (¬p81))
  let b192 : Prop := ((¬p13) ∧ (b191))
  let b193 : Prop := ((p11) ∧ (b190) ∨ ¬(p11) ∧ (b192))
  let b194 : Prop := ((p10) ∧ (b193))
  let b195 : Prop := ((¬p84) ∧ (¬p85))
  let b196 : Prop := ((p86) ∧ (¬p87))
  let b197 : Prop := ((p83) ∧ (b195) ∨ ¬(p83) ∧ (b196))
  let b198 : Prop := ((p89) ∧ (¬p90))
  let b199 : Prop := ((p88) ∧ (b198))
  let b200 : Prop := ((p27) ∧ (b199))
  let b201 : Prop := ((p21) ∧ (b197) ∨ ¬(p21) ∧ (b200))
  let b202 : Prop := ((¬p91) ∧ (¬p51))
  let b203 : Prop := ((p82) ∧ (b201) ∨ ¬(p82) ∧ (b202))
  let b204 : Prop := ((p7) ∧ (b203))
  let b205 : Prop := ((b194) ∨ (b204))
  let b206 : Prop := ((b187) ∨ (b205))
  let b207 : Prop := ((p56) ∧ (b133))
  let b208 : Prop := ((p32) ∧ (b207))
  let b209 : Prop := ((p95) ∧ (p96))
  let b210 : Prop := ((p93) ∧ (p94) ∨ ¬(p93) ∧ (b209))
  let b211 : Prop := ((¬p92) ∨ (b210))
  let b212 : Prop := ((p10) ∧ (b211))
  let b213 : Prop := ((p1) ∧ (b212))
  let b214 : Prop := ((p100) ∧ (p101))
  let b215 : Prop := ((p98) ∧ (p99) ∨ ¬(p98) ∧ (b214))
  let b216 : Prop := ((¬p97) ∨ (b215))
  let b217 : Prop := ((p19) ∧ (b216))
  let b218 : Prop := ((p1) ∧ (b217))
  let b219 : Prop := ((p44) ∧ (¬p103))
  let b220 : Prop := ((¬p102) ∧ (b219))
  let b221 : Prop := ((p7) ∧ (b220))
  let b222 : Prop := ((p34) ∧ (¬p104))
  let b223 : Prop := ((¬p33) ∧ (b222))
  let b224 : Prop := ((p10) ∧ (b223))
  let b225 : Prop := ((p32) ∧ (b224))
  let b226 : Prop := ((b221) ∨ (b225))
  let b227 : Prop := ((b218) ∨ (b226))
  let b228 : Prop := ((b213) ∨ (b227))
  let b229 : Prop := ((b208) ∨ (b228))
  let b230 : Prop := ((p9) ∧ (b206) ∨ ¬(p9) ∧ (b229))
  let b231 : Prop := ((¬p105) ∨ (¬p43))
  let b232 : Prop := ((¬p1) ∧ (b231))
  let b233 : Prop := ((b230) ∨ (¬b232))
  let b234 : Prop := ((b179) ∨ (b233))
  let b235 : Prop := ((b176) ∨ (b234))
  let b236 : Prop := ((b158) ∨ (b235))
  let b237 : Prop := ((b149) ∨ (b236))
  let b238 : Prop := ((b136) ∨ (b237))
  let b239 : Prop := ((b109) ∨ (b238))
  let b240 : Prop := ((b108) ∨ (b239))
  let b241 : Prop := ((b107) ∨ (b240))
  simp only [ite_prop_iff_or]
  change b241
  apply Classical.byContradiction
  intro bad
  have c1 : ¬b106 → ¬p3 → False := gateRule4 p3 p4
  have c2 : ¬b106 → ¬p4 → False := gateRule5 p3 p4
  have c6 : ¬p1 → b106 → ¬b107 → False := gateRule10 p1 p2 b106
  have c402 : b231 → p105 → p43 → False := gateRule0 p105 p43
  have c403 : b232 → p1 → False := gateRule1 p1 b231
  have c404 : b232 → ¬b231 → False := gateRule2 p1 b231
  have c407 : ¬b233 → ¬b232 → False := gateRule13 b230 b232
  have c410 : ¬b234 → b233 → False := gateRule8 b179 b233
  have c413 : ¬b235 → b234 → False := gateRule8 b176 b234
  have c416 : ¬b236 → b235 → False := gateRule8 b158 b235
  have c419 : ¬b237 → b236 → False := gateRule8 b149 b236
  have c422 : ¬b238 → b237 → False := gateRule8 b136 b237
  have c425 : ¬b239 → b238 → False := gateRule8 b109 b238
  have c428 : ¬b240 → b239 → False := gateRule8 b108 b239
  have c430 : ¬b241 → b107 → False := gateRule7 b107 b240
  have c431 : ¬b241 → b240 → False := gateRule8 b107 b240
  have c433 : b241 → False := bad
  have c440 : p4 → ¬p105 → False := ar30_2_440 k r0 r1 r2 r3 dom
  have c442 : ¬p43 → p3 → False := ar30_2_442 k r0 r1 r2 r3 dom
  have c443 : b107 → False := by
    intro h0
    have w0 : ¬b241 := fun hh => c433 hh
    exact c430 w0 h0
  have c444 : b240 → False := by
    intro h0
    have w0 : ¬b241 := fun hh => c433 hh
    exact c431 w0 h0
  have c446 : b239 → False := by
    intro h0
    have w0 : ¬b240 := fun hh => c444 hh
    exact c428 w0 h0
  have c448 : b238 → False := by
    intro h0
    have w0 : ¬b239 := fun hh => c446 hh
    exact c425 w0 h0
  have c450 : b237 → False := by
    intro h0
    have w0 : ¬b238 := fun hh => c448 hh
    exact c422 w0 h0
  have c452 : b236 → False := by
    intro h0
    have w0 : ¬b237 := fun hh => c450 hh
    exact c419 w0 h0
  have c454 : b235 → False := by
    intro h0
    have w0 : ¬b236 := fun hh => c452 hh
    exact c416 w0 h0
  have c456 : b234 → False := by
    intro h0
    have w0 : ¬b235 := fun hh => c454 hh
    exact c413 w0 h0
  have c458 : b233 → False := by
    intro h0
    have w0 : ¬b234 := fun hh => c456 hh
    exact c410 w0 h0
  have c460 : ¬b232 → False := by
    intro h0
    have w0 : ¬b233 := fun hh => c458 hh
    exact c407 w0 h0
  have c461 : p1 → False := by
    intro h0
    have w0 : b232 := Classical.byContradiction (fun hh => c460 hh)
    exact c403 w0 h0
  have c462 : ¬b231 → False := by
    intro h0
    have w0 : b232 := Classical.byContradiction (fun hh => c460 hh)
    exact c404 w0 h0
  have c463 : b106 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c461 hh
    have w1 : ¬b107 := fun hh => c443 hh
    exact c6 w0 h0 w1
  have c466 : ¬p3 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c463 hh
    exact c1 w0 h0
  have c467 : ¬p4 → False := by
    intro h0
    have w0 : ¬b106 := fun hh => c463 hh
    exact c2 w0 h0
  have c471 : ¬p105 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c467 hh)
    exact c440 w0 h0
  have c472 : p43 → False := by
    intro h0
    have w0 : p105 := Classical.byContradiction (fun hh => c471 hh)
    have w1 : b231 := Classical.byContradiction (fun hh => c462 hh)
    exact c402 w1 w0 h0
  have c475 : False := by
    have w0 : ¬p43 := fun hh => c472 hh
    have w1 : p3 := Classical.byContradiction (fun hh => c466 hh)
    exact c442 w0 w1
  exact c475

private theorem ar30_3_114 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0) → ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_3_115 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → (r0 ≤ 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar30_3_116 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((r1 + r2 + r3 + k) % 2) = 0) → (r0 ≤ 0) → False := by omega
theorem u30_3 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ 0) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -2))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2))))) else ((((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (if (r0 ≤ 1) then (if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -1)) else (((r0 + (-1 * r1)) ≤ 0) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p3 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := (r0 ≤ 0)
  let p5 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p7 : Prop := (r1 ≤ 0)
  let p8 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 0)
  let p9 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p10 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p11 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p12 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p13 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p14 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p15 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p16 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p17 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p19 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p20 : Prop := (r0 ≤ 1)
  let p21 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p22 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p23 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p24 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p25 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p26 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p27 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -1)
  let p28 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let b29 : Prop := ((¬p2) ∨ (¬p3))
  let b30 : Prop := ((¬p1) ∧ (b29))
  let b31 : Prop := ((¬p9) ∨ (¬p10))
  let b32 : Prop := ((p7) ∧ (p8) ∨ ¬(p7) ∧ (b31))
  let b33 : Prop := ((p6) ∧ (b32))
  let b34 : Prop := ((¬p11) ∧ (¬p12))
  let b35 : Prop := ((¬p7) ∧ (b34))
  let b36 : Prop := ((p5) ∧ (b33) ∨ ¬(p5) ∧ (b35))
  let b37 : Prop := ((p1) ∧ (¬p15))
  let b38 : Prop := ((¬p14) ∧ (b37))
  let b39 : Prop := ((p13) ∧ (b38))
  let b40 : Prop := ((p1) ∧ (¬p17))
  let b41 : Prop := ((¬p16) ∧ (b40))
  let b42 : Prop := ((¬p18) ∨ (¬p3))
  let b43 : Prop := ((¬p1) ∧ (b42))
  let b44 : Prop := ((¬p16) ∧ (p1))
  let b45 : Prop := ((p19) ∧ (b44))
  let b46 : Prop := ((¬p23) ∧ (¬p10))
  let b47 : Prop := ((¬p22) ∧ (b46))
  let b48 : Prop := ((¬p22) ∧ (¬p6))
  let b49 : Prop := ((p26) ∧ (b48))
  let b50 : Prop := ((p25) ∧ (b49))
  let b51 : Prop := ((p24) ∨ (b50))
  let b52 : Prop := ((p21) ∧ (b47) ∨ ¬(p21) ∧ (b51))
  let b53 : Prop := ((¬p26) ∧ (¬p7))
  let b54 : Prop := ((p5) ∧ (b52) ∨ ¬(p5) ∧ (b53))
  let b55 : Prop := ((p28) ∧ (¬p17))
  let b56 : Prop := ((p16) ∧ (¬p27) ∨ ¬(p16) ∧ (b55))
  let b57 : Prop := ((p20) ∧ (b54) ∨ ¬(p20) ∧ (b56))
  let b58 : Prop := ((b45) ∨ (b57))
  let b59 : Prop := ((b43) ∨ (b58))
  let b60 : Prop := ((b41) ∨ (b59))
  let b61 : Prop := ((b39) ∨ (b60))
  let b62 : Prop := ((p4) ∧ (¬b36) ∨ ¬(p4) ∧ (b61))
  let b63 : Prop := ((¬b30) ∨ (b62))
  simp only [ite_prop_iff_or]
  change b63
  apply Classical.byContradiction
  intro bad
  have c3 : b29 → p2 → p3 → False := gateRule0 p2 p3
  have c4 : b30 → p1 → False := gateRule1 p1 b29
  have c5 : b30 → ¬b29 → False := gateRule2 p1 b29
  have c20 : b35 → p7 → False := gateRule1 p7 b34
  have c26 : ¬p5 → ¬b35 → b36 → False := gateRule3 p5 b33 b35
  have c42 : ¬b42 → ¬p18 → False := gateRule4 p18 p3
  have c43 : ¬b42 → ¬p3 → False := gateRule5 p18 p3
  have c47 : ¬b43 → ¬p1 → b42 → False := gateRule6 p1 b42
  have c97 : ¬b59 → b43 → False := gateRule7 b43 b58
  have c101 : ¬b60 → b59 → False := gateRule8 b41 b59
  have c104 : ¬b61 → b60 → False := gateRule8 b39 b60
  have c106 : p4 → ¬b36 → ¬b62 → False := gateRule9 p4 b36 b61
  have c108 : ¬p4 → b61 → ¬b62 → False := gateRule10 p4 b36 b61
  have c110 : ¬b63 → ¬b30 → False := gateRule11 b30 b62
  have c111 : ¬b63 → b62 → False := gateRule12 b30 b62
  have c113 : b63 → False := bad
  have c114 : p18 → ¬p2 → False := ar30_3_114 k r0 r1 r2 r3 dom
  have c115 : ¬p1 → p4 → ¬p7 → False := ar30_3_115 k r0 r1 r2 r3 dom
  have c116 : p5 → p4 → False := ar30_3_116 k r0 r1 r2 r3 dom
  have c117 : ¬b30 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c113 hh
    exact c110 w0 h0
  have c118 : b62 → False := by
    intro h0
    have w0 : ¬b63 := fun hh => c113 hh
    exact c111 w0 h0
  have c119 : p1 → False := by
    intro h0
    have w0 : b30 := Classical.byContradiction (fun hh => c117 hh)
    exact c4 w0 h0
  have c120 : ¬b29 → False := by
    intro h0
    have w0 : b30 := Classical.byContradiction (fun hh => c117 hh)
    exact c5 w0 h0
  have c128 : p4 → ¬p7 → False := by
    intro h0 h1
    have w0 : ¬p1 := fun hh => c119 hh
    exact c115 w0 h0 h1
  have c129 : p4 → False := by
    intro h0
    have w0 : ¬b62 := fun hh => c118 hh
    have w1 : b36 := Classical.byContradiction (fun hh => c106 h0 hh w0)
    have w2 : p7 := Classical.byContradiction (fun hh => c128 h0 hh)
    have w3 : ¬p5 := fun hh => c116 hh h0
    have w4 : ¬b35 := fun hh => c20 hh w2
    exact c26 w3 w4 w1
  have c130 : b61 → False := by
    intro h0
    have w0 : ¬p4 := fun hh => c129 hh
    have w1 : ¬b62 := fun hh => c118 hh
    exact c108 w0 h0 w1
  have c131 : b60 → False := by
    intro h0
    have w0 : ¬b61 := fun hh => c130 hh
    exact c104 w0 h0
  have c132 : b59 → False := by
    intro h0
    have w0 : ¬b60 := fun hh => c131 hh
    exact c101 w0 h0
  have c133 : b43 → False := by
    intro h0
    have w0 : ¬b59 := fun hh => c132 hh
    exact c97 w0 h0
  have c135 : b42 → False := by
    intro h0
    have w0 : ¬b43 := fun hh => c133 hh
    have w1 : ¬p1 := fun hh => c119 hh
    exact c47 w0 w1 h0
  have c137 : ¬p18 → False := by
    intro h0
    have w0 : ¬b42 := fun hh => c135 hh
    exact c42 w0 h0
  have c138 : ¬p3 → False := by
    intro h0
    have w0 : ¬b42 := fun hh => c135 hh
    exact c43 w0 h0
  have c139 : ¬p2 → False := by
    intro h0
    have w0 : p18 := Classical.byContradiction (fun hh => c137 hh)
    exact c114 w0 h0
  have c140 : False := by
    have w0 : p2 := Classical.byContradiction (fun hh => c139 hh)
    have w1 : p3 := Classical.byContradiction (fun hh => c138 hh)
    have w2 : b29 := Classical.byContradiction (fun hh => c120 hh)
    exact c3 w2 w0 w1
  exact c140

private theorem ar30_4_262 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_4_265 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → False := by omega
theorem u30_4 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r1 ≤ 0) then (((r2 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r0) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r0 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ ((r2 ≤ 1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r2 ≤ 1) then (((r1 + (-1 * r0) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r0 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 3) then (((3 * r1) + r0 + (-1 * r3)) ≤ -3) else (((r1 + (-1 * r0) + r2) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -2) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ -1) else ((¬((r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r2 ≥ 2) then ((¬((r2 + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0))) else (((r1 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r2) + r1 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ ((r2 + r1 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))) ∨ ((r1 ≤ 0) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))) ∨ (¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3)) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p5 : Prop := (r1 ≤ 0)
  let p6 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p7 : Prop := ((r2 + (-1 * r0) + (-1 * r3) + k) ≤ 0)
  let p8 : Prop := (((1 + r2 + r0 + r3 + k) % 2) = 0)
  let p9 : Prop := ((k + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)
  let p10 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p11 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p12 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p13 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p14 : Prop := (r2 ≤ 1)
  let p15 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p16 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p17 : Prop := (r0 ≤ 0)
  let p18 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p19 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p20 : Prop := (r1 ≥ 1)
  let p21 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p22 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p23 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p24 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p25 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p26 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p27 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p28 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p29 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p30 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p31 : Prop := ((r1 + (-1 * r0) + (-1 * r3) + k) ≤ -1)
  let p32 : Prop := (((r1 + r0 + r3 + k) % 2) = 0)
  let p33 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3)) ≤ 1)
  let p34 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p35 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p36 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p37 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p38 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p39 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let p40 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p41 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p42 : Prop := ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 3)
  let p43 : Prop := (((3 * r1) + r0 + (-1 * r3)) ≤ -3)
  let p44 : Prop := ((r1 + (-1 * r0) + r2) ≤ 3)
  let p45 : Prop := (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p46 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)
  let p47 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p48 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p49 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ -1)
  let p50 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p51 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p52 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p53 : Prop := (r2 ≥ 2)
  let p54 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p55 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p56 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p57 : Prop := (((2 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p58 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p59 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p60 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p61 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 1)
  let p62 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p63 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p64 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p65 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p66 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p67 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p68 : Prop := ((k + (2 * r3) + (-1 * r0)) ≤ 3)
  let b69 : Prop := ((¬p3) ∨ (¬p4))
  let b70 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b69))
  let b71 : Prop := ((¬p9) ∧ (¬p10))
  let b72 : Prop := ((¬p8) ∧ (b71))
  let b73 : Prop := ((p7) ∧ (b72))
  let b74 : Prop := ((p6) ∧ (b73))
  let b75 : Prop := ((¬p12) ∨ (¬p13))
  let b76 : Prop := ((¬p11) ∧ (b75))
  let b77 : Prop := ((p1) ∧ (b76))
  let b78 : Prop := ((p5) ∧ (b74) ∨ ¬(p5) ∧ (b77))
  let b79 : Prop := ((¬p16) ∧ (¬p17))
  let b80 : Prop := ((¬p15) ∧ (b79))
  let b81 : Prop := ((p14) ∧ (b80))
  let b82 : Prop := ((¬p21) ∧ (¬p22))
  let b83 : Prop := ((p23) ∧ (¬p24))
  let b84 : Prop := ((p20) ∧ (b82) ∨ ¬(p20) ∧ (b83))
  let b85 : Prop := ((p27) ∧ (¬p28))
  let b86 : Prop := ((p26) ∧ (b85))
  let b87 : Prop := ((p25) ∧ (b86))
  let b88 : Prop := ((p19) ∧ (b84) ∨ ¬(p19) ∧ (b87))
  let b89 : Prop := ((¬p29) ∧ (¬p5))
  let b90 : Prop := ((p18) ∧ (b88) ∨ ¬(p18) ∧ (b89))
  let b91 : Prop := ((p1) ∧ (¬p30))
  let b92 : Prop := ((¬p2) ∧ (b91))
  let b93 : Prop := ((p17) ∧ (b90) ∨ ¬(p17) ∧ (b92))
  let b94 : Prop := ((¬p33) ∧ (¬p34))
  let b95 : Prop := ((¬p32) ∧ (b94))
  let b96 : Prop := ((p31) ∧ (b95))
  let b97 : Prop := ((¬p38) ∨ (¬p39))
  let b98 : Prop := ((¬p37) ∧ (b97))
  let b99 : Prop := ((p36) ∧ (b98))
  let b100 : Prop := ((p35) ∧ (b99))
  let b101 : Prop := ((p44) ∧ (p45))
  let b102 : Prop := ((p42) ∧ (p43) ∨ ¬(p42) ∧ (b101))
  let b103 : Prop := ((p41) ∧ (b102) ∨ ¬(p41) ∧ (¬p46))
  let b104 : Prop := ((p35) ∧ (b103))
  let b105 : Prop := ((p40) ∧ (b104))
  let b106 : Prop := ((b100) ∨ (b105))
  let b107 : Prop := ((p14) ∧ (b96) ∨ ¬(p14) ∧ (b106))
  let b108 : Prop := ((¬p50) ∨ (¬p21))
  let b109 : Prop := ((p5) ∧ (p49) ∨ ¬(p5) ∧ (b108))
  let b110 : Prop := ((p48) ∧ (b109))
  let b111 : Prop := ((¬p27) ∧ (¬p51))
  let b112 : Prop := ((¬p5) ∧ (b111))
  let b113 : Prop := ((p18) ∧ (b110) ∨ ¬(p18) ∧ (b112))
  let b114 : Prop := ((p47) ∧ (b113))
  let b115 : Prop := ((¬p54) ∧ (¬p55))
  let b116 : Prop := ((p56) ∧ (¬p57))
  let b117 : Prop := ((p53) ∧ (b115) ∨ ¬(p53) ∧ (b116))
  let b118 : Prop := ((p59) ∧ (¬p60))
  let b119 : Prop := ((p58) ∧ (b118))
  let b120 : Prop := ((p25) ∧ (b119))
  let b121 : Prop := ((p19) ∧ (b117) ∨ ¬(p19) ∧ (b120))
  let b122 : Prop := ((¬p61) ∧ (¬p14))
  let b123 : Prop := ((p52) ∧ (b121) ∨ ¬(p52) ∧ (b122))
  let b124 : Prop := ((p36) ∧ (b123))
  let b125 : Prop := ((b114) ∨ (b124))
  let b126 : Prop := ((p47) ∧ (b92))
  let b127 : Prop := ((p35) ∧ (¬p63))
  let b128 : Prop := ((¬p62) ∧ (b127))
  let b129 : Prop := ((p36) ∧ (b128))
  let b130 : Prop := ((b126) ∨ (b129))
  let b131 : Prop := ((p17) ∧ (b125) ∨ ¬(p17) ∧ (b130))
  let b132 : Prop := ((¬p65) ∧ (¬p17))
  let b133 : Prop := ((¬p64) ∧ (b132))
  let b134 : Prop := ((p5) ∧ (b133))
  let b135 : Prop := ((¬p66) ∨ (¬p13))
  let b136 : Prop := ((¬p1) ∧ (b135))
  let b137 : Prop := ((p67) ∧ (p68))
  let b138 : Prop := ((p36) ∧ (b137))
  let b139 : Prop := ((b138) ∨ (b137))
  let b140 : Prop := ((¬b136) ∨ (b139))
  let b141 : Prop := ((b134) ∨ (b140))
  let b142 : Prop := ((b131) ∨ (b141))
  let b143 : Prop := ((b107) ∨ (b142))
  let b144 : Prop := ((b93) ∨ (b143))
  let b145 : Prop := ((b81) ∨ (b144))
  let b146 : Prop := ((b78) ∨ (b145))
  let b147 : Prop := ((b70) ∨ (b146))
  simp only [ite_prop_iff_or]
  change b147
  apply Classical.byContradiction
  intro bad
  have c1 : ¬b69 → ¬p3 → False := gateRule4 p3 p4
  have c2 : ¬b69 → ¬p4 → False := gateRule5 p3 p4
  have c6 : ¬p1 → b69 → ¬b70 → False := gateRule10 p1 p2 b69
  have c216 : b135 → p66 → p13 → False := gateRule0 p66 p13
  have c217 : b136 → p1 → False := gateRule1 p1 b135
  have c218 : b136 → ¬b135 → False := gateRule2 p1 b135
  have c229 : ¬b140 → ¬b136 → False := gateRule11 b136 b139
  have c233 : ¬b141 → b140 → False := gateRule8 b134 b140
  have c236 : ¬b142 → b141 → False := gateRule8 b131 b141
  have c239 : ¬b143 → b142 → False := gateRule8 b107 b142
  have c242 : ¬b144 → b143 → False := gateRule8 b93 b143
  have c245 : ¬b145 → b144 → False := gateRule8 b81 b144
  have c248 : ¬b146 → b145 → False := gateRule8 b78 b145
  have c250 : ¬b147 → b70 → False := gateRule7 b70 b146
  have c251 : ¬b147 → b146 → False := gateRule8 b70 b146
  have c253 : b147 → False := bad
  have c262 : ¬p66 → p4 → False := ar30_4_262 k r0 r1 r2 r3 dom
  have c265 : p3 → ¬p13 → False := ar30_4_265 k r0 r1 r2 r3 dom
  have c266 : b70 → False := by
    intro h0
    have w0 : ¬b147 := fun hh => c253 hh
    exact c250 w0 h0
  have c267 : b146 → False := by
    intro h0
    have w0 : ¬b147 := fun hh => c253 hh
    exact c251 w0 h0
  have c269 : b145 → False := by
    intro h0
    have w0 : ¬b146 := fun hh => c267 hh
    exact c248 w0 h0
  have c271 : b144 → False := by
    intro h0
    have w0 : ¬b145 := fun hh => c269 hh
    exact c245 w0 h0
  have c273 : b143 → False := by
    intro h0
    have w0 : ¬b144 := fun hh => c271 hh
    exact c242 w0 h0
  have c275 : b142 → False := by
    intro h0
    have w0 : ¬b143 := fun hh => c273 hh
    exact c239 w0 h0
  have c277 : b141 → False := by
    intro h0
    have w0 : ¬b142 := fun hh => c275 hh
    exact c236 w0 h0
  have c279 : b140 → False := by
    intro h0
    have w0 : ¬b141 := fun hh => c277 hh
    exact c233 w0 h0
  have c280 : ¬b136 → False := by
    intro h0
    have w0 : ¬b140 := fun hh => c279 hh
    exact c229 w0 h0
  have c282 : p1 → False := by
    intro h0
    have w0 : b136 := Classical.byContradiction (fun hh => c280 hh)
    exact c217 w0 h0
  have c283 : ¬b135 → False := by
    intro h0
    have w0 : b136 := Classical.byContradiction (fun hh => c280 hh)
    exact c218 w0 h0
  have c286 : b69 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c282 hh
    have w1 : ¬b70 := fun hh => c266 hh
    exact c6 w0 h0 w1
  have c289 : ¬p3 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c286 hh
    exact c1 w0 h0
  have c290 : ¬p4 → False := by
    intro h0
    have w0 : ¬b69 := fun hh => c286 hh
    exact c2 w0 h0
  have c298 : ¬p66 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c290 hh)
    exact c262 h0 w0
  have c299 : p13 → False := by
    intro h0
    have w0 : p66 := Classical.byContradiction (fun hh => c298 hh)
    have w1 : b135 := Classical.byContradiction (fun hh => c283 hh)
    exact c216 w1 w0 h0
  have c302 : False := by
    have w0 : p3 := Classical.byContradiction (fun hh => c289 hh)
    have w1 : ¬p13 := fun hh => c299 hh
    exact c265 w0 w1
  exact c302

private theorem ar30_5_399 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_5_402 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → ¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → False := by omega
theorem u30_5 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (((r1 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r3) + r2) ≤ -1) else ((¬((r3 + (-1 * r2)) ≤ -1)) ∨ (¬((r1 + r3 + (-1 * r2)) ≤ -1))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r3 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ 1) else ((¬((r2 + (-1 * r3)) ≤ -3)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -3))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ (if (((1 + r3 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r3 ≥ 2) then ((¬((r3 + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0))) else (((r1 + (-1 * r2)) ≥ -2) ∧ (¬(((2 * r3) + r1 + (-1 * r2)) ≤ 2)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 2) ∧ ((r3 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r3 + r1 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r3 ≤ 1)))))) else ((((r3 + (-1 * r1)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))))) ∨ (if (r1 ≤ 0) then (((r3 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r0) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r3 + r0 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∧ (¬((k + (2 * r3) + (-1 * r2)) ≤ 2))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ -1)))))) ∨ ((r1 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r3 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))))) ∨ ((r3 ≤ 1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r3 ≤ 1) then (((r1 + (-1 * r0) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r0 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 3) then (((3 * r1) + r0 + (-1 * r2)) ≤ -3) else (((r1 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -3))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)))))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((r2 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r0)) ≤ 3)) ∨ (¬((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r1) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r1 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r1 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p3 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p4 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p5 : Prop := (r0 ≤ 0)
  let p6 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p7 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p8 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p9 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ -1)
  let p10 : Prop := (r1 ≤ 0)
  let p11 : Prop := (((2 * r1) + (-1 * r3) + r2) ≤ -1)
  let p12 : Prop := ((r3 + (-1 * r2)) ≤ -1)
  let p13 : Prop := ((r1 + r3 + (-1 * r2)) ≤ -1)
  let p14 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 0)
  let p15 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1)
  let p16 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p17 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p18 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p19 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 1)
  let p20 : Prop := ((r2 + (-1 * r3)) ≤ -3)
  let p21 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -3)
  let p22 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p23 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p24 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p25 : Prop := (((1 + r3 + r1 + r2 + k) % 2) = 0)
  let p26 : Prop := (((2 * r2) + (-1 * k)) ≤ -3)
  let p27 : Prop := (r3 ≥ 2)
  let p28 : Prop := ((r3 + r1 + (-1 * r2)) ≤ -1)
  let p29 : Prop := ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p30 : Prop := ((r1 + (-1 * r2)) ≥ -2)
  let p31 : Prop := (((2 * r3) + r1 + (-1 * r2)) ≤ 2)
  let p32 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p33 : Prop := ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p34 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 0)
  let p35 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p36 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 1)
  let p37 : Prop := (r3 ≤ 1)
  let p38 : Prop := ((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p39 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p40 : Prop := ((r0 + r3 + r1 + (-1 * r2)) ≤ -1)
  let p41 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p42 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p43 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p44 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p45 : Prop := ((r3 + (-1 * r0) + (-1 * r2) + k) ≤ 0)
  let p46 : Prop := (((1 + r3 + r0 + r2 + k) % 2) = 0)
  let p47 : Prop := ((k + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)
  let p48 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 2)
  let p49 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p50 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p51 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p52 : Prop := ((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p53 : Prop := ((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ -1)
  let p54 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p55 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p56 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p57 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p58 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ -1)
  let p59 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p60 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p61 : Prop := ((r1 + (-1 * r0) + (-1 * r2) + k) ≤ -1)
  let p62 : Prop := (((r1 + r0 + r2 + k) % 2) = 0)
  let p63 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2)) ≤ 1)
  let p64 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p65 : Prop := ((r0 + (-1 * r3)) ≤ -3)
  let p66 : Prop := ((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)
  let p67 : Prop := ((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)
  let p68 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p69 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p70 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p71 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)
  let p72 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p73 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p74 : Prop := ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 3)
  let p75 : Prop := (((3 * r1) + r0 + (-1 * r2)) ≤ -3)
  let p76 : Prop := ((r1 + (-1 * r0) + r3) ≤ 3)
  let p77 : Prop := (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -3)
  let p78 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)
  let p79 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p80 : Prop := ((k + (2 * r2) + (-1 * r0)) ≤ 3)
  let p81 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p82 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p83 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p84 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p85 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p86 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p87 : Prop := (r1 ≥ 1)
  let p88 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p89 : Prop := ((r3 + (-1 * r2)) ≥ -1)
  let p90 : Prop := (((2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p91 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p92 : Prop := ((k + (-2 * r3)) ≤ 1)
  let p93 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let p94 : Prop := ((k + (2 * r3) + (-1 * r0)) ≤ 3)
  let b95 : Prop := ((¬p3) ∨ (¬p4))
  let b96 : Prop := ((p1) ∧ (¬p2) ∨ ¬(p1) ∧ (b95))
  let b97 : Prop := ((¬p12) ∨ (¬p13))
  let b98 : Prop := ((p10) ∧ (p11) ∨ ¬(p10) ∧ (b97))
  let b99 : Prop := ((p9) ∧ (b98))
  let b100 : Prop := ((¬p14) ∧ (¬p15))
  let b101 : Prop := ((¬p10) ∧ (b100))
  let b102 : Prop := ((p8) ∧ (b99) ∨ ¬(p8) ∧ (b101))
  let b103 : Prop := ((p7) ∧ (b102))
  let b104 : Prop := ((p6) ∧ (b103))
  let b105 : Prop := ((¬p20) ∨ (¬p21))
  let b106 : Prop := ((p10) ∧ (p19) ∨ ¬(p10) ∧ (b105))
  let b107 : Prop := ((p18) ∧ (b106))
  let b108 : Prop := ((¬p22) ∧ (¬p23))
  let b109 : Prop := ((¬p10) ∧ (b108))
  let b110 : Prop := ((p17) ∧ (b107) ∨ ¬(p17) ∧ (b109))
  let b111 : Prop := ((p16) ∧ (b110))
  let b112 : Prop := ((¬p28) ∧ (¬p29))
  let b113 : Prop := ((p30) ∧ (¬p31))
  let b114 : Prop := ((p27) ∧ (b112) ∨ ¬(p27) ∧ (b113))
  let b115 : Prop := ((p34) ∧ (¬p35))
  let b116 : Prop := ((p33) ∧ (b115))
  let b117 : Prop := ((p32) ∧ (b116))
  let b118 : Prop := ((p26) ∧ (b114) ∨ ¬(p26) ∧ (b117))
  let b119 : Prop := ((¬p36) ∧ (¬p37))
  let b120 : Prop := ((p25) ∧ (b118) ∨ ¬(p25) ∧ (b119))
  let b121 : Prop := ((p24) ∧ (b120))
  let b122 : Prop := ((b111) ∨ (b121))
  let b123 : Prop := ((b104) ∨ (b122))
  let b124 : Prop := ((p39) ∧ (¬p40))
  let b125 : Prop := ((¬p38) ∧ (b124))
  let b126 : Prop := ((p24) ∧ (b125))
  let b127 : Prop := ((p1) ∧ (¬p41))
  let b128 : Prop := ((¬p2) ∧ (b127))
  let b129 : Prop := ((p16) ∧ (b128))
  let b130 : Prop := ((p1) ∧ (¬p43))
  let b131 : Prop := ((¬p42) ∧ (b130))
  let b132 : Prop := ((p7) ∧ (b131))
  let b133 : Prop := ((p6) ∧ (b132))
  let b134 : Prop := ((b129) ∨ (b133))
  let b135 : Prop := ((b126) ∨ (b134))
  let b136 : Prop := ((p5) ∧ (b123) ∨ ¬(p5) ∧ (b135))
  let b137 : Prop := ((¬p47) ∧ (¬p48))
  let b138 : Prop := ((¬p46) ∧ (b137))
  let b139 : Prop := ((p45) ∧ (b138))
  let b140 : Prop := ((p44) ∧ (b139))
  let b141 : Prop := ((¬p50) ∨ (¬p51))
  let b142 : Prop := ((¬p49) ∧ (b141))
  let b143 : Prop := ((p16) ∧ (b142))
  let b144 : Prop := ((p1) ∧ (b143))
  let b145 : Prop := ((¬p52) ∨ (¬p53))
  let b146 : Prop := ((¬p49) ∧ (b145))
  let b147 : Prop := ((p7) ∧ (b146))
  let b148 : Prop := ((p1) ∧ (b147))
  let b149 : Prop := ((b144) ∨ (b148))
  let b150 : Prop := ((p10) ∧ (b140) ∨ ¬(p10) ∧ (b149))
  let b151 : Prop := ((¬p5) ∧ (¬p56))
  let b152 : Prop := ((¬p55) ∧ (b151))
  let b153 : Prop := ((¬p54) ∧ (b152))
  let b154 : Prop := ((p16) ∧ (b153))
  let b155 : Prop := ((¬p58) ∧ (¬p5))
  let b156 : Prop := ((¬p57) ∧ (b155))
  let b157 : Prop := ((p7) ∧ (b156))
  let b158 : Prop := ((b154) ∨ (b157))
  let b159 : Prop := ((p10) ∧ (b158))
  let b160 : Prop := ((¬p60) ∧ (¬p5))
  let b161 : Prop := ((¬p59) ∧ (b160))
  let b162 : Prop := ((p37) ∧ (b161))
  let b163 : Prop := ((¬p63) ∧ (¬p64))
  let b164 : Prop := ((¬p62) ∧ (b163))
  let b165 : Prop := ((p61) ∧ (b164))
  let b166 : Prop := ((¬p66) ∨ (¬p67))
  let b167 : Prop := ((¬p65) ∧ (b166))
  let b168 : Prop := ((p24) ∧ (b167))
  let b169 : Prop := ((p39) ∧ (b168))
  let b170 : Prop := ((¬p70) ∧ (¬p71))
  let b171 : Prop := ((p69) ∧ (b170))
  let b172 : Prop := ((p68) ∧ (b171))
  let b173 : Prop := ((p76) ∧ (p77))
  let b174 : Prop := ((p74) ∧ (p75) ∨ ¬(p74) ∧ (b173))
  let b175 : Prop := ((p73) ∧ (b174) ∨ ¬(p73) ∧ (¬p78))
  let b176 : Prop := ((p72) ∧ (b175))
  let b177 : Prop := ((p39) ∧ (b176))
  let b178 : Prop := ((p68) ∧ (b177))
  let b179 : Prop := ((b172) ∨ (b178))
  let b180 : Prop := ((b169) ∨ (b179))
  let b181 : Prop := ((p37) ∧ (b165) ∨ ¬(p37) ∧ (b180))
  let b182 : Prop := ((p79) ∧ (p80))
  let b183 : Prop := ((p24) ∧ (b182))
  let b184 : Prop := ((¬p81) ∨ (¬p82))
  let b185 : Prop := ((¬p1) ∧ (b184))
  let b186 : Prop := ((p18) ∧ (¬p10))
  let b187 : Prop := ((p84) ∧ (¬p10))
  let b188 : Prop := ((p56) ∧ (¬p85) ∨ ¬(p56) ∧ (¬p86))
  let b189 : Prop := ((¬p10) ∧ (b188))
  let b190 : Prop := ((p83) ∧ (b187) ∨ ¬(p83) ∧ (b189))
  let b191 : Prop := ((p17) ∧ (b186) ∨ ¬(p17) ∧ (b190))
  let b192 : Prop := ((p16) ∧ (b191))
  let b193 : Prop := ((¬p13) ∧ (¬p88))
  let b194 : Prop := ((p89) ∧ (¬p90))
  let b195 : Prop := ((p87) ∧ (b193) ∨ ¬(p87) ∧ (b194))
  let b196 : Prop := ((p14) ∧ (¬p92))
  let b197 : Prop := ((p91) ∧ (b196))
  let b198 : Prop := ((p32) ∧ (b197))
  let b199 : Prop := ((p26) ∧ (b195) ∨ ¬(p26) ∧ (b198))
  let b200 : Prop := ((¬p93) ∧ (¬p10))
  let b201 : Prop := ((p8) ∧ (b199) ∨ ¬(p8) ∧ (b200))
  let b202 : Prop := ((p7) ∧ (b201))
  let b203 : Prop := ((b192) ∨ (b202))
  let b204 : Prop := ((¬p2) ∧ (p1))
  let b205 : Prop := ((p16) ∧ (b204))
  let b206 : Prop := ((b205) ∨ (b132))
  let b207 : Prop := ((p5) ∧ (b203) ∨ ¬(p5) ∧ (b206))
  let b208 : Prop := ((p44) ∧ (p94))
  let b209 : Prop := ((b207) ∨ (b208))
  let b210 : Prop := ((¬b185) ∨ (b209))
  let b211 : Prop := ((b183) ∨ (b210))
  let b212 : Prop := ((b181) ∨ (b211))
  let b213 : Prop := ((b162) ∨ (b212))
  let b214 : Prop := ((b159) ∨ (b213))
  let b215 : Prop := ((b150) ∨ (b214))
  let b216 : Prop := ((b136) ∨ (b215))
  let b217 : Prop := ((b96) ∨ (b216))
  simp only [ite_prop_iff_or]
  change b217
  apply Classical.byContradiction
  intro bad
  have c1 : ¬b95 → ¬p3 → False := gateRule4 p3 p4
  have c2 : ¬b95 → ¬p4 → False := gateRule5 p3 p4
  have c6 : ¬p1 → b95 → ¬b96 → False := gateRule10 p1 p2 b95
  have c283 : b184 → p81 → p82 → False := gateRule0 p81 p82
  have c284 : b185 → p1 → False := gateRule1 p1 b184
  have c285 : b185 → ¬b184 → False := gateRule2 p1 b184
  have c366 : ¬b210 → ¬b185 → False := gateRule11 b185 b209
  have c370 : ¬b211 → b210 → False := gateRule8 b183 b210
  have c373 : ¬b212 → b211 → False := gateRule8 b181 b211
  have c376 : ¬b213 → b212 → False := gateRule8 b162 b212
  have c379 : ¬b214 → b213 → False := gateRule8 b159 b213
  have c382 : ¬b215 → b214 → False := gateRule8 b150 b214
  have c385 : ¬b216 → b215 → False := gateRule8 b136 b215
  have c387 : ¬b217 → b96 → False := gateRule7 b96 b216
  have c388 : ¬b217 → b216 → False := gateRule8 b96 b216
  have c390 : b217 → False := bad
  have c399 : p4 → ¬p81 → False := ar30_5_399 k r0 r1 r2 r3 dom
  have c402 : p3 → ¬p82 → False := ar30_5_402 k r0 r1 r2 r3 dom
  have c403 : b96 → False := by
    intro h0
    have w0 : ¬b217 := fun hh => c390 hh
    exact c387 w0 h0
  have c404 : b216 → False := by
    intro h0
    have w0 : ¬b217 := fun hh => c390 hh
    exact c388 w0 h0
  have c406 : b215 → False := by
    intro h0
    have w0 : ¬b216 := fun hh => c404 hh
    exact c385 w0 h0
  have c408 : b214 → False := by
    intro h0
    have w0 : ¬b215 := fun hh => c406 hh
    exact c382 w0 h0
  have c410 : b213 → False := by
    intro h0
    have w0 : ¬b214 := fun hh => c408 hh
    exact c379 w0 h0
  have c412 : b212 → False := by
    intro h0
    have w0 : ¬b213 := fun hh => c410 hh
    exact c376 w0 h0
  have c414 : b211 → False := by
    intro h0
    have w0 : ¬b212 := fun hh => c412 hh
    exact c373 w0 h0
  have c416 : b210 → False := by
    intro h0
    have w0 : ¬b211 := fun hh => c414 hh
    exact c370 w0 h0
  have c417 : ¬b185 → False := by
    intro h0
    have w0 : ¬b210 := fun hh => c416 hh
    exact c366 w0 h0
  have c419 : p1 → False := by
    intro h0
    have w0 : b185 := Classical.byContradiction (fun hh => c417 hh)
    exact c284 w0 h0
  have c420 : ¬b184 → False := by
    intro h0
    have w0 : b185 := Classical.byContradiction (fun hh => c417 hh)
    exact c285 w0 h0
  have c423 : b95 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c419 hh
    have w1 : ¬b96 := fun hh => c403 hh
    exact c6 w0 h0 w1
  have c429 : ¬p3 → False := by
    intro h0
    have w0 : ¬b95 := fun hh => c423 hh
    exact c1 w0 h0
  have c430 : ¬p4 → False := by
    intro h0
    have w0 : ¬b95 := fun hh => c423 hh
    exact c2 w0 h0
  have c442 : ¬p81 → False := by
    intro h0
    have w0 : p4 := Classical.byContradiction (fun hh => c430 hh)
    exact c399 w0 h0
  have c443 : p82 → False := by
    intro h0
    have w0 : p81 := Classical.byContradiction (fun hh => c442 hh)
    have w1 : b184 := Classical.byContradiction (fun hh => c420 hh)
    exact c283 w1 w0 h0
  have c445 : False := by
    have w0 : p3 := Classical.byContradiction (fun hh => c429 hh)
    have w1 : ¬p82 := fun hh => c443 hh
    exact c402 w0 w1
  exact c445

private theorem ar30_6_1455 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r3) + (-1 * r1)) ≤ 3) → False := by omega
private theorem ar30_6_1457 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬(r1 ≤ 0) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar30_6_1459 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ -1) → False := by omega
private theorem ar30_6_1463 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(((2 * r1) + r2 + (-3 * r3)) ≤ -1) → False := by omega
private theorem ar30_6_1466 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → ¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2) → False := by omega
private theorem ar30_6_1467 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1468 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r1)) ≤ 3) → False := by omega
private theorem ar30_6_1469 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r3) + (-1 * r0)) ≤ 3) → False := by omega
private theorem ar30_6_1470 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((k + (2 * r2) + (-1 * r0)) ≤ 3) → False := by omega
private theorem ar30_6_1474 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r2 + (-1 * r0)) ≤ 1) → ((r0 + (-1 * r2)) ≤ -2) → False := by omega
private theorem ar30_6_1477 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r3) + (-1 * k)) ≤ -1) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1478 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + r2 + r3 + (-1 * k)) ≤ -1) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1479 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r3 + r0 + r2 + (-1 * k)) ≤ 1) → ((r1 + r2 + r3 + (-1 * k)) ≤ -1) → False := by omega
private theorem ar30_6_1480 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r0 ≤ 0) → ¬((k + (-1 * r3) + r0 + (-1 * r2)) ≤ 0) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1482 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r0 ≤ 0) → (r1 ≤ 0) → False := by omega
private theorem ar30_6_1486 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r1) + (-1 * r2) + r3) ≤ -1) → False := by omega
private theorem ar30_6_1490 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r3 + (-1 * r2)) ≤ 0) → (r1 ≤ 0) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1494 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((r0 + (-1 * r1)) ≤ -1) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → ¬((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1496 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2) → ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1497 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → ((r3 + (-1 * r1)) ≤ 1) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar30_6_1503 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1) → ((r3 + (-1 * r2)) ≤ 1) → ¬((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar30_6_1504 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r3 ≤ 1) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1505 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ 0) → ((r0 + (-1 * r1)) ≤ -1) → False := by omega
private theorem ar30_6_1510 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ((r0 + (-1 * r1)) ≤ -1) → ¬(r0 ≤ 0) → False := by omega
private theorem ar30_6_1511 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0) → False := by omega
private theorem ar30_6_1518 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((2 * r3) + (-1 * k)) ≤ -3) → ¬(((2 * r3) + (-1 * k)) ≤ -1) → False := by omega
private theorem ar30_6_1519 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (r1 ≤ 1) → ¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1) → (r0 ≤ 0) → ¬(r1 ≤ 0) → False := by omega
private theorem ar30_6_1520 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((1 + r3 + r0 + r2 + k) % 2) = 0) → ¬(((1 + r2 + r0 + r3 + k) % 2) = 0) → False := by omega
private theorem ar30_6_1521 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : (((1 + r1 + r2 + r3 + k) % 2) = 0) → ¬(((1 + r2 + r1 + r3 + k) % 2) = 0) → False := by omega
private theorem ar30_6_1522 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ¬(r2 ≤ 1) → (r1 ≤ 0) → ((r2 + (-1 * r1)) ≤ 1) → False := by omega
private theorem ar30_6_1523 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) → ¬((k + (-1 * r1) + r0 + (-1 * r3)) ≤ 1) → False := by omega
private theorem ar30_6_1524 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r1 + (-1 * r0)) ≤ 0) → ((r1 + (-1 * r2)) ≤ -2) → (r0 ≤ 0) → ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2) → False := by omega
private theorem ar30_6_1525 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) : ((r0 + (-1 * r1)) ≤ -1) → (r1 ≤ 0) → False := by omega
theorem u30_6 (k r0 r1 r2 r3 : ℤ) (dom : ((k ≥ 9) ∧ (r0 ≥ 0) ∧ ((r3 + (-1 * k)) ≤ 0) ∧ ((r0 + (-1 * r1)) ≤ 0) ∧ ((r1 + (-1 * r2)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ 0) ∧ ((k % 2) = 1) ∧ (((r0 + r1 + r2 + r3) % 2) = 0) ∧ (((3 * k) + (-1 * r0) + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≥ 3))) :
(((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (¬((if (r1 ≤ 0) then (¬(if (((r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ 0) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -2))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))) ∨ ((¬(r0 ≤ 0)) ∧ (¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r1 ≤ 1) then (if (((r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 1) ∧ (if ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r1) + r2 + (-3 * r3)) ≤ -1)) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))))))) ∧ ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ ((r2 ≤ 1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r1 ≤ 0) then ((((r0 + (-1 * r2)) ≤ -2) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ -1) else ((¬((r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (if (((1 + r2 + r0 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r2 ≥ 2) then ((¬((r2 + r0 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0))) else (((r0 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r2) + r0 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 2) ∧ ((r2 + r0 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r0)) ≤ 3)))) else ((¬((r2 + r0 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6) then (((2 * r0) + r1 + (-1 * r2)) ≤ 0) else (((k + (2 * r0) + (-1 * r3)) ≤ 2) ∧ (((2 * r0) + (-1 * r2)) ≤ -3))))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r2)) ≤ -2) ∧ (¬((r1 + r2 + r0 + (-1 * r3)) ≤ -1))))) ∨ (if (r2 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r3)) ≤ 0))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3) then (((3 * r0) + r1 + (-1 * r3)) ≤ -3) else (((r0 + (-1 * r1) + r2) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)))) ∨ (((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1) then (((3 * r0) + r2 + (-1 * r3)) ≤ -1) else (((r0 + (-1 * r2) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)))))) ∨ (if (r1 ≤ 0) then (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r0) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r0 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r0 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))) else (((r1 + (-1 * r0)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -1)))) ∨ ((r0 ≤ 0) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))) ∨ (if (r0 ≤ 0) then (((r2 + (-1 * r1)) ≤ 1) ∧ ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r1 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else (((r1 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 3)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)))))) ∧ ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r1)) ≤ 3)) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r1)) ≤ 3)) ∨ (if (r1 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r0 ≤ 0))) else (if ((r0 + r2 + r3 + (-1 * k)) ≤ 1) then (((r0 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r0 ≤ 0))) else ((¬(r0 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r0 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r0 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r0 ≥ 1) then ((¬((r0 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r0) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r0 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r0 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r0 ≤ 0)))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1)) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))))) ∨ (if (r0 ≤ 0) then (((r3 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * r1) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r3 + r1 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)) ∧ (¬((k + (2 * r3) + (-1 * r2)) ≤ 2))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((r0 + (-1 * r1)) ≤ 0)) ∧ ((¬((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 3)) ∨ (¬((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)))))) ∨ ((r0 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬(((1 + r1 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r1 + r3 + r2 + k) % 2) = 0)) ∧ (¬((r1 + r3 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(r1 ≤ 0))))) ∨ (if (r3 ≤ 1) then (((r0 + (-1 * r1) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2)) ≤ 1)) ∧ (¬((k + (2 * r0) + (-1 * r2)) ≤ 0))) else ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ (if ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 2) then (if ((k + (2 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ -1) then (((3 * r0) + r3 + (-1 * r2)) ≤ -1) else (((r0 + (-1 * r3) + r1) ≤ -1) ∧ (((2 * k) + r0 + (-1 * r1) + (-2 * r2)) ≤ -1))) else (¬((k + (-1 * r0) + (-1 * r3) + (-1 * r1) + r2) ≤ 2)))) ∨ (((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ (if ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 3) then (((3 * r0) + r1 + (-1 * r2)) ≤ -3) else (((r0 + (-1 * r1) + r3) ≤ 3) ∧ (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -3))) else (¬((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)))))) ∨ ((r3 ≤ 1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r1 ≤ 0) then ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r0 + r3 + r2 + k) % 2) = 0) then (((r0 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r3) + r2) ≤ -1) else ((¬((r3 + (-1 * r2)) ≤ -1)) ∨ (¬((r0 + r3 + (-1 * r2)) ≤ -1))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r3 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r0 + r2 + r3 + k) % 2) = 0) then (((r0 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r0 ≤ 0) then (((2 * r0) + (-1 * r2) + r3) ≤ 1) else ((¬((r2 + (-1 * r3)) ≤ -3)) ∨ (¬((r0 + r2 + (-1 * r3)) ≤ -3))))) else ((¬(r0 ≤ 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (if (((1 + r3 + r0 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r3 ≥ 2) then ((¬((r3 + r0 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0))) else (((r0 + (-1 * r2)) ≥ -2) ∧ (¬(((2 * r3) + r0 + (-1 * r2)) ≤ 2)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 2) ∧ ((r3 + r0 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r0)) ≤ 3)))) else ((¬((r3 + r0 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r3 ≤ 1)))))) else ((((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r3 + (-1 * r2)) ≤ -1))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6) then (((2 * r0) + r1 + (-1 * r2)) ≤ 1) else (((k + (2 * r0) + (-1 * r3)) ≤ 1) ∧ (((2 * r0) + (-1 * r2)) ≤ -2))))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ ((¬((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)) ∨ (if (((2 * k) + (2 * r0) + (-1 * r3) + (-1 * r2)) ≤ 6) then (((2 * r0) + r1 + (-1 * r3)) ≤ 0) else (((k + (2 * r0) + (-1 * r2)) ≤ 2) ∧ (((2 * r0) + (-1 * r3)) ≤ -3))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ (¬((k + r1 + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)) ∧ ((r1 + (-1 * r3)) ≤ -2) ∧ (¬((r1 + r3 + r0 + (-1 * r2)) ≤ -1))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r1 + (-1 * r0)) ≤ -1) ∧ (¬((r1 + r0 + r2 + (-1 * r3)) ≤ -3)))))) ∧ (if (r0 ≤ 0) then (¬(if (((r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -2) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ 0) else ((¬((r2 + (-1 * r3)) ≤ -2)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -2))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2))))) else ((((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))) ∨ ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ ((¬((r0 + (-1 * r1)) ≤ -1)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (if (r0 ≤ 1) then (if (((r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -1) then ((¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + (-1 * r3)) ≤ -2))) else ((((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0) ∨ ((((2 * r3) + (-1 * k)) ≤ 1) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ -2))))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(r1 ≤ 0)))) else (if ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0) then (¬(((2 * r0) + r2 + (-3 * r3)) ≤ -1)) else (((r0 + (-1 * r1)) ≤ 0) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))))))) ∧ ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r1 ≤ 0) then (((r2 + (-1 * r0)) ≤ 1) ∧ ((r2 + (-1 * r0) + (-1 * r3) + k) ≤ 0) ∧ (¬(((1 + r2 + r0 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)) ∧ (¬((k + (2 * r2) + (-1 * r3)) ≤ 2))) else (((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1))))) ∨ ((r2 ≤ 1) ∧ (¬(((r0 + r1 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r3 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r0 ≤ 0) then (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r2 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0))) else (((r2 + (-1 * r3)) ≥ -1) ∧ (¬(((2 * r1) + r2 + (-1 * r3)) ≤ 1)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2) ∧ ((r1 + r2 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r2)) ≤ 1)))) else ((¬((r1 + r2 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))) else ((¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1)))) ∨ (if (r2 ≤ 1) then (((r1 + (-1 * r0) + (-1 * r3) + k) ≤ -1) ∧ (¬(((r1 + r0 + r3 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r3)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r3)) ≤ 0))) else ((((r0 + (-1 * r2)) ≤ -2) ∧ ((r2 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r2)) ≤ -3)) ∧ ((¬((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)) ∨ (¬((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 3) then (((3 * r1) + r0 + (-1 * r3)) ≤ -3) else (((r1 + (-1 * r0) + r2) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -3))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)))))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r2)) ≤ -2) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ -1) else ((¬((r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -1))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (if (((1 + r2 + r1 + r3 + k) % 2) = 0) then (if (((2 * r3) + (-1 * k)) ≤ -3) then (if (r2 ≥ 2) then ((¬((r2 + r1 + (-1 * r3)) ≤ -1)) ∧ (¬((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0))) else (((r1 + (-1 * r3)) ≥ -2) ∧ (¬(((2 * r2) + r1 + (-1 * r3)) ≤ 2)))) else ((((2 * r3) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 2) ∧ ((r2 + r1 + r3 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r2 + r1 + r3 + (-1 * k)) ≤ 1)) ∧ (¬(r2 ≤ 1)))))) else ((((r1 + (-1 * r2)) ≤ -2) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -1))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ (¬((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r2)) ≤ -2) ∧ (¬((r0 + r2 + r1 + (-1 * r3)) ≤ -1))))) ∨ ((r1 ≤ 0) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))) ∨ (((r2 + (-1 * r1)) ≤ 1) ∧ ((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3)) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3))) ∧ ((if ((r0 + (-1 * r1)) ≤ -1) then (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) else ((¬((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)) ∨ (¬((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)))) ∨ (if (r0 ≤ 0) then ((((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (((r1 + r3 + r2 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r3) + r2) ≤ -1) else ((¬((r3 + (-1 * r2)) ≤ -1)) ∨ (¬((r1 + r3 + (-1 * r2)) ≤ -1))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r3 + r2 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1))))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (if (r1 ≤ 0) then (((2 * r1) + (-1 * r2) + r3) ≤ 1) else ((¬((r2 + (-1 * r3)) ≤ -3)) ∨ (¬((r1 + r2 + (-1 * r3)) ≤ -3))))) else ((¬(r1 ≤ 0)) ∧ (¬((r1 + r2 + r3 + (-1 * k)) ≤ 0)) ∧ (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2))))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ (if (((1 + r3 + r1 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r3 ≥ 2) then ((¬((r3 + r1 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0))) else (((r1 + (-1 * r2)) ≥ -2) ∧ (¬(((2 * r3) + r1 + (-1 * r2)) ≤ 2)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 2) ∧ ((r3 + r1 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r1)) ≤ 3)))) else ((¬((r3 + r1 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r3 ≤ 1)))))) else ((((r3 + (-1 * r1)) ≤ 1) ∧ (¬((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ (¬((r0 + r3 + r1 + (-1 * r2)) ≤ -1))) ∨ (((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r2 + (-1 * r3)) ≤ -3))) ∨ (((r1 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))))) ∨ (if (r1 ≤ 0) then (((r3 + (-1 * r0)) ≤ 1) ∧ ((r3 + (-1 * r0) + (-1 * r2) + k) ≤ 0) ∧ (¬(((1 + r3 + r0 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)) ∧ (¬((k + (2 * r3) + (-1 * r2)) ≤ 2))) else ((((r0 + (-1 * r1)) ≤ -1) ∧ ((r2 + (-1 * r3)) ≤ -1) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -1)) ∨ (¬((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)))) ∨ (((r0 + (-1 * r1)) ≤ -1) ∧ ((r3 + (-1 * r2)) ≤ 0) ∧ (¬((r0 + (-1 * r1)) ≤ -2)) ∧ ((¬((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 1)) ∨ (¬((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ -1)))))) ∨ ((r1 ≤ 0) ∧ ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬(((1 + r0 + r2 + r3 + k) % 2) = 0)) ∧ (¬((r0 + r2 + r3 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0)) ∧ (¬((k + r2 + (-1 * r3)) ≤ 1))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬(((1 + r0 + r3 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r3 + r2 + (-1 * k)) ≤ -1)) ∧ (¬(r0 ≤ 0))))) ∨ ((r3 ≤ 1) ∧ (¬(((r0 + r1 + r2 + k) % 2) = 0)) ∧ (¬((r0 + r1 + r2 + (-1 * k)) ≤ -2)) ∧ (¬(r0 ≤ 0))) ∨ (if (r3 ≤ 1) then (((r1 + (-1 * r0) + (-1 * r2) + k) ≤ -1) ∧ (¬(((r1 + r0 + r2 + k) % 2) = 0)) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2)) ≤ 1)) ∧ (¬((k + (2 * r1) + (-1 * r2)) ≤ 0))) else ((((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r1)) ≤ 1) ∧ (¬((r0 + (-1 * r3)) ≤ -3)) ∧ ((¬((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)) ∨ (¬((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r2 + (-1 * r3)) ≤ -2) ∧ (¬((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)) ∧ (¬((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2))) ∨ (((r1 + (-1 * r0)) ≤ 0) ∧ ((r0 + (-1 * r3)) ≤ -2) ∧ ((r3 + (-1 * r2)) ≤ 1) ∧ (if ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2) then (if ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 3) then (((3 * r1) + r0 + (-1 * r2)) ≤ -3) else (((r1 + (-1 * r0) + r3) ≤ 3) ∧ (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -3))) else (¬((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)))))) ∨ (((r3 + (-1 * r1)) ≤ 1) ∧ ((r2 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r2) + (-1 * r0)) ≤ 3)) ∨ (if (r0 ≤ 0) then ((((r2 + (-1 * r3)) ≤ -1) ∧ (if (((1 + r1 + r2 + r3 + k) % 2) = 0) then (((r1 + r2 + r3 + (-1 * k)) ≤ -1) ∧ (¬(r1 ≤ 0))) else (if ((r1 + r2 + r3 + (-1 * k)) ≤ 1) then (((r1 + r2 + (-1 * r3)) ≤ -2) ∧ (¬(r1 ≤ 0))) else ((¬(r1 ≤ 0)) ∧ (if ((k + r2 + (-1 * r3)) ≤ 1) then (¬((r1 + (-1 * r3) + k) ≤ 0)) else (¬(((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1))))))) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (if (((1 + r1 + r3 + r2 + k) % 2) = 0) then (if (((2 * r2) + (-1 * k)) ≤ -3) then (if (r1 ≥ 1) then ((¬((r1 + r3 + (-1 * r2)) ≤ -1)) ∧ (¬((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0))) else (((r3 + (-1 * r2)) ≥ -1) ∧ (¬(((2 * r1) + r3 + (-1 * r2)) ≤ 1)))) else ((((2 * r2) + (-1 * k)) ≤ -1) ∧ ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2) ∧ ((r1 + r3 + r2 + (-1 * k)) ≤ 0) ∧ (¬((k + (-2 * r3)) ≤ 1)))) else ((¬((r1 + r3 + r2 + (-1 * k)) ≤ 1)) ∧ (¬(r1 ≤ 0)))))) else ((((r2 + (-1 * r3)) ≤ -1) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1)) ∨ (((r3 + (-1 * r2)) ≤ 0) ∧ (¬((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)) ∧ ((r0 + (-1 * r1)) ≤ -1) ∧ (¬((r0 + r1 + r3 + (-1 * r2)) ≤ -1))))) ∨ (((r3 + (-1 * r0)) ≤ 1) ∧ ((k + (2 * r3) + (-1 * r0)) ≤ 3)))))) := by
  classical
  let p1 : Prop := ((r0 + (-1 * r1)) ≤ -1)
  let p2 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p3 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p4 : Prop := (r1 ≤ 0)
  let p5 : Prop := (((r0 + r2 + r3 + k) % 2) = 0)
  let p6 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -2)
  let p7 : Prop := (r0 ≤ 0)
  let p8 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ 0)
  let p9 : Prop := ((r2 + (-1 * r3)) ≤ -2)
  let p10 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -2)
  let p11 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ -1)
  let p12 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 2)
  let p13 : Prop := ((r1 + (-1 * r0)) ≤ 0)
  let p14 : Prop := ((k + r1 + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p15 : Prop := ((r1 + (-1 * r0)) ≤ -1)
  let p16 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -1)
  let p17 : Prop := ((r2 + (-1 * r3)) ≤ -1)
  let p18 : Prop := ((r3 + (-1 * r2)) ≤ 0)
  let p19 : Prop := ((k + r1 + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p20 : Prop := ((r1 + r0 + r3 + (-1 * r2)) ≤ -1)
  let p21 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p22 : Prop := (r1 ≤ 1)
  let p23 : Prop := (((2 * r3) + (-1 * k)) ≤ -1)
  let p24 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p25 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p26 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p27 : Prop := (((2 * r3) + (-1 * k)) ≤ 1)
  let p28 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 0)
  let p29 : Prop := ((r1 + (-1 * r0)) ≤ 1)
  let p30 : Prop := (((2 * r1) + r2 + (-3 * r3)) ≤ -1)
  let p31 : Prop := ((k + r0 + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p32 : Prop := ((r0 + (-1 * r1) + (2 * r2) + (-2 * r3)) ≤ -2)
  let p33 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 2)
  let p34 : Prop := ((r3 + (-1 * r1)) ≤ 1)
  let p35 : Prop := ((k + (2 * r3) + (-1 * r1)) ≤ 3)
  let p36 : Prop := ((r2 + (-1 * r0)) ≤ 1)
  let p37 : Prop := (r2 ≤ 1)
  let p38 : Prop := (((r0 + r1 + r3 + k) % 2) = 0)
  let p39 : Prop := ((r0 + r1 + r3 + (-1 * k)) ≤ -2)
  let p40 : Prop := ((r0 + (-1 * r2)) ≤ -2)
  let p41 : Prop := (((1 + r0 + r2 + r3 + k) % 2) = 0)
  let p42 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ -1)
  let p43 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -1)
  let p44 : Prop := (((2 * k) + (-1 * r0) + (-1 * r2)) ≤ 1)
  let p45 : Prop := (((1 + r2 + r0 + r3 + k) % 2) = 0)
  let p46 : Prop := (((2 * r3) + (-1 * k)) ≤ -3)
  let p47 : Prop := (r2 ≥ 2)
  let p48 : Prop := ((r2 + r0 + (-1 * r3)) ≤ -1)
  let p49 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p50 : Prop := ((r0 + (-1 * r3)) ≥ -2)
  let p51 : Prop := (((2 * r2) + r0 + (-1 * r3)) ≤ 2)
  let p52 : Prop := ((k + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 2)
  let p53 : Prop := ((r2 + r0 + r3 + (-1 * k)) ≤ 0)
  let p54 : Prop := ((k + (-2 * r0)) ≤ 3)
  let p55 : Prop := ((r2 + r0 + r3 + (-1 * k)) ≤ 1)
  let p56 : Prop := (((2 * k) + (2 * r0) + (-1 * r2) + (-1 * r3)) ≤ 6)
  let p57 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 0)
  let p58 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 2)
  let p59 : Prop := (((2 * r0) + (-1 * r2)) ≤ -3)
  let p60 : Prop := ((k + r1 + (-1 * r2) + (-1 * r0) + (-1 * r3)) ≤ 0)
  let p61 : Prop := ((r1 + (-1 * r2)) ≤ -2)
  let p62 : Prop := ((r1 + r2 + r0 + (-1 * r3)) ≤ -1)
  let p63 : Prop := ((r0 + (-1 * r1) + (-1 * r3) + k) ≤ -1)
  let p64 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3)) ≤ 1)
  let p65 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 0)
  let p66 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p67 : Prop := ((k + (2 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p68 : Prop := (((3 * r0) + r1 + (-1 * r3)) ≤ -3)
  let p69 : Prop := ((r0 + (-1 * r1) + r2) ≤ 3)
  let p70 : Prop := (((2 * k) + r0 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p71 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r2) + r3) ≤ 2)
  let p72 : Prop := ((r2 + (-1 * r1)) ≤ 1)
  let p73 : Prop := ((k + (-1 * r0) + r2 + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p74 : Prop := ((k + (2 * r0) + (-1 * r2) + r1 + (-1 * r3)) ≤ -1)
  let p75 : Prop := (((3 * r0) + r2 + (-1 * r3)) ≤ -1)
  let p76 : Prop := ((r0 + (-1 * r2) + r1) ≤ -1)
  let p77 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r3)) ≤ -1)
  let p78 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r1) + r3) ≤ 2)
  let p79 : Prop := (r0 ≥ 1)
  let p80 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p81 : Prop := ((r2 + (-1 * r3)) ≥ -1)
  let p82 : Prop := (((2 * r0) + r2 + (-1 * r3)) ≤ 1)
  let p83 : Prop := ((k + (-1 * r0) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p84 : Prop := ((k + (-2 * r2)) ≤ 1)
  let p85 : Prop := ((r0 + r2 + r3 + (-1 * k)) ≤ 1)
  let p86 : Prop := (((1 + r1 + r2 + r3 + k) % 2) = 0)
  let p87 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -1)
  let p88 : Prop := ((r2 + (-1 * r1) + (-1 * r3) + k) ≤ 0)
  let p89 : Prop := (((1 + r2 + r1 + r3 + k) % 2) = 0)
  let p90 : Prop := ((k + (-1 * r2) + r1 + (-1 * r3)) ≤ 0)
  let p91 : Prop := ((k + (2 * r2) + (-1 * r3)) ≤ 2)
  let p92 : Prop := ((r0 + (-1 * r1)) ≤ 0)
  let p93 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 3)
  let p94 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p95 : Prop := ((r3 + (-1 * r0)) ≤ 1)
  let p96 : Prop := ((k + (2 * r2) + (-1 * r1)) ≤ 3)
  let p97 : Prop := ((k + r2 + (-1 * r3)) ≤ 1)
  let p98 : Prop := ((r0 + (-1 * r3) + k) ≤ 0)
  let p99 : Prop := (((1 + r0 + r3 + r2 + k) % 2) = 0)
  let p100 : Prop := (((2 * r2) + (-1 * k)) ≤ -3)
  let p101 : Prop := ((r0 + r3 + (-1 * r2)) ≤ -1)
  let p102 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p103 : Prop := ((r3 + (-1 * r2)) ≥ -1)
  let p104 : Prop := (((2 * r0) + r3 + (-1 * r2)) ≤ 1)
  let p105 : Prop := (((2 * r2) + (-1 * k)) ≤ -1)
  let p106 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p107 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ 0)
  let p108 : Prop := ((k + (-2 * r3)) ≤ 1)
  let p109 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ 1)
  let p110 : Prop := ((r3 + (-1 * r1) + (-1 * r2) + k) ≤ 0)
  let p111 : Prop := (((1 + r3 + r1 + r2 + k) % 2) = 0)
  let p112 : Prop := ((k + (-1 * r3) + r1 + (-1 * r2)) ≤ 0)
  let p113 : Prop := ((k + (2 * r3) + (-1 * r2)) ≤ 2)
  let p114 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p115 : Prop := ((r1 + (-1 * r3)) ≤ -2)
  let p116 : Prop := ((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 3)
  let p117 : Prop := ((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p118 : Prop := (((1 + r1 + r3 + r2 + k) % 2) = 0)
  let p119 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ -1)
  let p120 : Prop := (r3 ≤ 1)
  let p121 : Prop := ((r0 + (-1 * r1) + (-1 * r2) + k) ≤ -1)
  let p122 : Prop := (((r0 + r1 + r2 + k) % 2) = 0)
  let p123 : Prop := ((k + (-1 * r0) + r1 + (-1 * r2)) ≤ 1)
  let p124 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 0)
  let p125 : Prop := ((r0 + (-1 * r3)) ≤ -2)
  let p126 : Prop := ((k + (-1 * r0) + r3 + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p127 : Prop := ((k + (2 * r0) + (-1 * r3) + r1 + (-1 * r2)) ≤ -1)
  let p128 : Prop := (((3 * r0) + r3 + (-1 * r2)) ≤ -1)
  let p129 : Prop := ((r0 + (-1 * r3) + r1) ≤ -1)
  let p130 : Prop := (((2 * k) + r0 + (-1 * r1) + (-2 * r2)) ≤ -1)
  let p131 : Prop := ((k + (-1 * r0) + (-1 * r3) + (-1 * r1) + r2) ≤ 2)
  let p132 : Prop := ((r3 + (-1 * r2)) ≤ 1)
  let p133 : Prop := ((k + (-1 * r0) + r1 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p134 : Prop := ((k + (2 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 3)
  let p135 : Prop := (((3 * r0) + r1 + (-1 * r2)) ≤ -3)
  let p136 : Prop := ((r0 + (-1 * r1) + r3) ≤ 3)
  let p137 : Prop := (((2 * k) + r0 + (-1 * r3) + (-2 * r2)) ≤ -3)
  let p138 : Prop := ((k + (-1 * r0) + (-1 * r1) + (-1 * r3) + r2) ≤ 2)
  let p139 : Prop := ((r0 + r1 + r2 + (-1 * k)) ≤ -2)
  let p140 : Prop := ((r0 + r3 + r2 + (-1 * k)) ≤ -1)
  let p141 : Prop := (((2 * r0) + (-1 * r3) + r2) ≤ -1)
  let p142 : Prop := ((r3 + (-1 * r2)) ≤ -1)
  let p143 : Prop := (((2 * k) + (-1 * r0) + (-1 * r3)) ≤ 1)
  let p144 : Prop := (((2 * r0) + (-1 * r2) + r3) ≤ 1)
  let p145 : Prop := ((r2 + (-1 * r3)) ≤ -3)
  let p146 : Prop := ((r0 + r2 + (-1 * r3)) ≤ -3)
  let p147 : Prop := (((1 + r3 + r0 + r2 + k) % 2) = 0)
  let p148 : Prop := (r3 ≥ 2)
  let p149 : Prop := ((r3 + r0 + (-1 * r2)) ≤ -1)
  let p150 : Prop := ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p151 : Prop := ((r0 + (-1 * r2)) ≥ -2)
  let p152 : Prop := (((2 * r3) + r0 + (-1 * r2)) ≤ 2)
  let p153 : Prop := ((k + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 2)
  let p154 : Prop := ((r3 + r0 + r2 + (-1 * k)) ≤ 0)
  let p155 : Prop := ((r3 + r0 + r2 + (-1 * k)) ≤ 1)
  let p156 : Prop := ((k + (-1 * r0) + (-1 * r1) + r2 + (-1 * r3)) ≤ 0)
  let p157 : Prop := (((2 * r0) + r1 + (-1 * r2)) ≤ 1)
  let p158 : Prop := ((k + (2 * r0) + (-1 * r3)) ≤ 1)
  let p159 : Prop := (((2 * r0) + (-1 * r2)) ≤ -2)
  let p160 : Prop := ((k + (-1 * r0) + (-1 * r1) + r3 + (-1 * r2)) ≤ 2)
  let p161 : Prop := (((2 * k) + (2 * r0) + (-1 * r3) + (-1 * r2)) ≤ 6)
  let p162 : Prop := (((2 * r0) + r1 + (-1 * r3)) ≤ 0)
  let p163 : Prop := ((k + (2 * r0) + (-1 * r2)) ≤ 2)
  let p164 : Prop := (((2 * r0) + (-1 * r3)) ≤ -3)
  let p165 : Prop := ((k + r1 + (-1 * r3) + (-1 * r0) + (-1 * r2)) ≤ 0)
  let p166 : Prop := ((r1 + r3 + r0 + (-1 * r2)) ≤ -1)
  let p167 : Prop := ((r1 + r0 + r2 + (-1 * r3)) ≤ -3)
  let p168 : Prop := (((r1 + r2 + r3 + k) % 2) = 0)
  let p169 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ -2)
  let p170 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 0)
  let p171 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -2)
  let p172 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p173 : Prop := ((k + r0 + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p174 : Prop := ((r0 + r1 + r3 + (-1 * r2)) ≤ -1)
  let p175 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -1)
  let p176 : Prop := (r0 ≤ 1)
  let p177 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p178 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ -1)
  let p179 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p180 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 0)
  let p181 : Prop := (((2 * r0) + r2 + (-3 * r3)) ≤ -1)
  let p182 : Prop := ((r2 + (-1 * r0) + (-1 * r3) + k) ≤ 0)
  let p183 : Prop := ((k + (-1 * r2) + r0 + (-1 * r3)) ≤ 0)
  let p184 : Prop := ((r0 + (-1 * r1)) ≤ -2)
  let p185 : Prop := (r1 ≥ 1)
  let p186 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -1)
  let p187 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 0)
  let p188 : Prop := (((2 * r1) + r2 + (-1 * r3)) ≤ 1)
  let p189 : Prop := ((k + (-1 * r1) + (-1 * r2) + (-1 * r3)) ≤ 2)
  let p190 : Prop := ((r1 + r2 + r3 + (-1 * k)) ≤ 1)
  let p191 : Prop := ((r1 + (-1 * r0) + (-1 * r3) + k) ≤ -1)
  let p192 : Prop := (((r1 + r0 + r3 + k) % 2) = 0)
  let p193 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3)) ≤ 1)
  let p194 : Prop := ((k + (2 * r1) + (-1 * r3)) ≤ 0)
  let p195 : Prop := ((r0 + (-1 * r2)) ≤ -3)
  let p196 : Prop := ((k + (-2 * r2) + r1 + (-1 * r3)) ≤ -2)
  let p197 : Prop := ((r0 + (-1 * r2) + r1 + (-1 * r3)) ≤ -3)
  let p198 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2) + (-1 * r3)) ≤ -2)
  let p199 : Prop := ((k + (2 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 3)
  let p200 : Prop := (((3 * r1) + r0 + (-1 * r3)) ≤ -3)
  let p201 : Prop := ((r1 + (-1 * r0) + r2) ≤ 3)
  let p202 : Prop := (((2 * k) + r1 + (-1 * r2) + (-2 * r3)) ≤ -3)
  let p203 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r2) + r3) ≤ 2)
  let p204 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ -1)
  let p205 : Prop := (((2 * k) + (-1 * r1) + (-1 * r2)) ≤ 1)
  let p206 : Prop := ((r2 + r1 + (-1 * r3)) ≤ -1)
  let p207 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p208 : Prop := ((r1 + (-1 * r3)) ≥ -2)
  let p209 : Prop := (((2 * r2) + r1 + (-1 * r3)) ≤ 2)
  let p210 : Prop := ((k + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 2)
  let p211 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 0)
  let p212 : Prop := ((k + (-2 * r1)) ≤ 3)
  let p213 : Prop := ((r2 + r1 + r3 + (-1 * k)) ≤ 1)
  let p214 : Prop := ((k + r0 + (-1 * r2) + (-1 * r1) + (-1 * r3)) ≤ 0)
  let p215 : Prop := ((r0 + r2 + r1 + (-1 * r3)) ≤ -1)
  let p216 : Prop := ((k + (2 * r3) + (-1 * r0)) ≤ 3)
  let p217 : Prop := (((2 * r1) + (-1 * r3) + r2) ≤ -1)
  let p218 : Prop := ((r1 + r3 + (-1 * r2)) ≤ -1)
  let p219 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 0)
  let p220 : Prop := (((2 * k) + (-1 * r1) + (-1 * r3)) ≤ 1)
  let p221 : Prop := (((2 * r1) + (-1 * r2) + r3) ≤ 1)
  let p222 : Prop := ((r1 + r2 + (-1 * r3)) ≤ -3)
  let p223 : Prop := ((r3 + r1 + (-1 * r2)) ≤ -1)
  let p224 : Prop := ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p225 : Prop := ((r1 + (-1 * r2)) ≥ -2)
  let p226 : Prop := (((2 * r3) + r1 + (-1 * r2)) ≤ 2)
  let p227 : Prop := ((k + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 2)
  let p228 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 0)
  let p229 : Prop := ((r3 + r1 + r2 + (-1 * k)) ≤ 1)
  let p230 : Prop := ((k + r0 + (-1 * r3) + (-1 * r1) + (-1 * r2)) ≤ 0)
  let p231 : Prop := ((r0 + r3 + r1 + (-1 * r2)) ≤ -1)
  let p232 : Prop := ((r0 + r1 + r2 + (-1 * r3)) ≤ -3)
  let p233 : Prop := ((r3 + (-1 * r0) + (-1 * r2) + k) ≤ 0)
  let p234 : Prop := ((k + (-1 * r3) + r0 + (-1 * r2)) ≤ 0)
  let p235 : Prop := ((k + (-2 * r1) + r2 + (-1 * r3)) ≤ -1)
  let p236 : Prop := ((r0 + (-1 * r1) + r2 + (-1 * r3)) ≤ -3)
  let p237 : Prop := ((k + (-2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p238 : Prop := ((r0 + (-1 * r1) + r3 + (-1 * r2)) ≤ -1)
  let p239 : Prop := ((r1 + (-1 * r0) + (-1 * r2) + k) ≤ -1)
  let p240 : Prop := (((r1 + r0 + r2 + k) % 2) = 0)
  let p241 : Prop := ((k + (-1 * r1) + r0 + (-1 * r2)) ≤ 1)
  let p242 : Prop := ((k + (2 * r1) + (-1 * r2)) ≤ 0)
  let p243 : Prop := ((r0 + (-1 * r3)) ≤ -3)
  let p244 : Prop := ((k + (-2 * r3) + r1 + (-1 * r2)) ≤ -2)
  let p245 : Prop := ((r0 + (-1 * r3) + r1 + (-1 * r2)) ≤ -3)
  let p246 : Prop := ((k + (-1 * r1) + (-1 * r0) + r2 + (-1 * r3)) ≤ 2)
  let p247 : Prop := ((k + (-1 * r1) + r0 + (-1 * r3) + (-1 * r2)) ≤ -2)
  let p248 : Prop := ((k + (2 * r1) + (-1 * r0) + r3 + (-1 * r2)) ≤ 3)
  let p249 : Prop := (((3 * r1) + r0 + (-1 * r2)) ≤ -3)
  let p250 : Prop := ((r1 + (-1 * r0) + r3) ≤ 3)
  let p251 : Prop := (((2 * k) + r1 + (-1 * r3) + (-2 * r2)) ≤ -3)
  let p252 : Prop := ((k + (-1 * r1) + (-1 * r0) + (-1 * r3) + r2) ≤ 2)
  let p253 : Prop := ((k + (2 * r2) + (-1 * r0)) ≤ 3)
  let p254 : Prop := ((r1 + (-1 * r3) + k) ≤ 0)
  let p255 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 0)
  let p256 : Prop := (((2 * r1) + r3 + (-1 * r2)) ≤ 1)
  let p257 : Prop := ((k + (-1 * r1) + (-1 * r3) + (-1 * r2)) ≤ 2)
  let p258 : Prop := ((r1 + r3 + r2 + (-1 * k)) ≤ 1)
  let b259 : Prop := ((¬p2) ∨ (¬p3))
  let b260 : Prop := ((¬p1) ∧ (b259))
  let b261 : Prop := ((¬p9) ∨ (¬p10))
  let b262 : Prop := ((p7) ∧ (p8) ∨ ¬(p7) ∧ (b261))
  let b263 : Prop := ((p6) ∧ (b262))
  let b264 : Prop := ((¬p11) ∧ (¬p12))
  let b265 : Prop := ((¬p7) ∧ (b264))
  let b266 : Prop := ((p5) ∧ (b263) ∨ ¬(p5) ∧ (b265))
  let b267 : Prop := ((p15) ∧ (¬p16))
  let b268 : Prop := ((¬p14) ∧ (b267))
  let b269 : Prop := ((p13) ∧ (b268))
  let b270 : Prop := ((¬p14) ∧ (p15))
  let b271 : Prop := ((p17) ∧ (b270))
  let b272 : Prop := ((p13) ∧ (b271))
  let b273 : Prop := ((p15) ∧ (¬p20))
  let b274 : Prop := ((¬p19) ∧ (b273))
  let b275 : Prop := ((p18) ∧ (b274))
  let b276 : Prop := ((p13) ∧ (b275))
  let b277 : Prop := ((¬p21) ∨ (¬p3))
  let b278 : Prop := ((¬p1) ∧ (b277))
  let b279 : Prop := ((¬p7) ∧ (b278))
  let b280 : Prop := ((¬p25) ∧ (¬p10))
  let b281 : Prop := ((¬p24) ∧ (b280))
  let b282 : Prop := ((¬p24) ∧ (¬p6))
  let b283 : Prop := ((p28) ∧ (b282))
  let b284 : Prop := ((p27) ∧ (b283))
  let b285 : Prop := ((p26) ∨ (b284))
  let b286 : Prop := ((p23) ∧ (b281) ∨ ¬(p23) ∧ (b285))
  let b287 : Prop := ((¬p28) ∧ (¬p7))
  let b288 : Prop := ((p5) ∧ (b286) ∨ ¬(p5) ∧ (b287))
  let b289 : Prop := ((p13) ∧ (¬p16))
  let b290 : Prop := ((p14) ∧ (¬p30) ∨ ¬(p14) ∧ (b289))
  let b291 : Prop := ((p29) ∧ (b290))
  let b292 : Prop := ((p22) ∧ (b288) ∨ ¬(p22) ∧ (b291))
  let b293 : Prop := ((b279) ∨ (b292))
  let b294 : Prop := ((b276) ∨ (b293))
  let b295 : Prop := ((b272) ∨ (b294))
  let b296 : Prop := ((b269) ∨ (b295))
  let b297 : Prop := ((p4) ∧ (¬b266) ∨ ¬(p4) ∧ (b296))
  let b298 : Prop := ((¬p32) ∨ (¬p33))
  let b299 : Prop := ((p1) ∧ (¬p31) ∨ ¬(p1) ∧ (b298))
  let b300 : Prop := ((p34) ∧ (p35))
  let b301 : Prop := ((p36) ∧ (b300))
  let b302 : Prop := ((¬p39) ∧ (¬p7))
  let b303 : Prop := ((¬p38) ∧ (b302))
  let b304 : Prop := ((p37) ∧ (b303))
  let b305 : Prop := ((¬p17) ∨ (¬p43))
  let b306 : Prop := ((p7) ∧ (p42) ∨ ¬(p7) ∧ (b305))
  let b307 : Prop := ((p11) ∧ (b306))
  let b308 : Prop := ((¬p28) ∧ (¬p44))
  let b309 : Prop := ((¬p7) ∧ (b308))
  let b310 : Prop := ((p41) ∧ (b307) ∨ ¬(p41) ∧ (b309))
  let b311 : Prop := ((p40) ∧ (b310))
  let b312 : Prop := ((¬p48) ∧ (¬p49))
  let b313 : Prop := ((p50) ∧ (¬p51))
  let b314 : Prop := ((p47) ∧ (b312) ∨ ¬(p47) ∧ (b313))
  let b315 : Prop := ((p53) ∧ (¬p54))
  let b316 : Prop := ((p52) ∧ (b315))
  let b317 : Prop := ((p23) ∧ (b316))
  let b318 : Prop := ((p46) ∧ (b314) ∨ ¬(p46) ∧ (b317))
  let b319 : Prop := ((¬p55) ∧ (¬p37))
  let b320 : Prop := ((p45) ∧ (b318) ∨ ¬(p45) ∧ (b319))
  let b321 : Prop := ((p36) ∧ (b320))
  let b322 : Prop := ((b311) ∨ (b321))
  let b323 : Prop := ((p58) ∧ (p59))
  let b324 : Prop := ((p56) ∧ (p57) ∨ ¬(p56) ∧ (b323))
  let b325 : Prop := ((¬p33) ∨ (b324))
  let b326 : Prop := ((p1) ∧ (b325))
  let b327 : Prop := ((p40) ∧ (b268))
  let b328 : Prop := ((p13) ∧ (b327))
  let b329 : Prop := ((p61) ∧ (¬p62))
  let b330 : Prop := ((¬p60) ∧ (b329))
  let b331 : Prop := ((p36) ∧ (b330))
  let b332 : Prop := ((b328) ∨ (b331))
  let b333 : Prop := ((b326) ∨ (b332))
  let b334 : Prop := ((p4) ∧ (b322) ∨ ¬(p4) ∧ (b333))
  let b335 : Prop := ((¬p64) ∧ (¬p65))
  let b336 : Prop := ((¬p38) ∧ (b335))
  let b337 : Prop := ((p63) ∧ (b336))
  let b338 : Prop := ((p69) ∧ (p70))
  let b339 : Prop := ((p67) ∧ (p68) ∨ ¬(p67) ∧ (b338))
  let b340 : Prop := ((p66) ∧ (b339) ∨ ¬(p66) ∧ (¬p71))
  let b341 : Prop := ((p61) ∧ (b340))
  let b342 : Prop := ((p76) ∧ (p77))
  let b343 : Prop := ((p74) ∧ (p75) ∨ ¬(p74) ∧ (b342))
  let b344 : Prop := ((p73) ∧ (b343) ∨ ¬(p73) ∧ (¬p78))
  let b345 : Prop := ((p72) ∧ (b344))
  let b346 : Prop := ((p40) ∧ (b345))
  let b347 : Prop := ((b341) ∨ (b346))
  let b348 : Prop := ((p37) ∧ (b337) ∨ ¬(p37) ∧ (b347))
  let b349 : Prop := ((¬p43) ∧ (¬p80))
  let b350 : Prop := ((p81) ∧ (¬p82))
  let b351 : Prop := ((p79) ∧ (b349) ∨ ¬(p79) ∧ (b350))
  let b352 : Prop := ((p28) ∧ (¬p84))
  let b353 : Prop := ((p83) ∧ (b352))
  let b354 : Prop := ((p23) ∧ (b353))
  let b355 : Prop := ((p46) ∧ (b351) ∨ ¬(p46) ∧ (b354))
  let b356 : Prop := ((¬p85) ∧ (¬p7))
  let b357 : Prop := ((p41) ∧ (b355) ∨ ¬(p41) ∧ (b356))
  let b358 : Prop := ((p4) ∧ (b357) ∨ ¬(p4) ∧ (b269))
  let b359 : Prop := ((¬p87) ∧ (¬p4))
  let b360 : Prop := ((¬p86) ∧ (b359))
  let b361 : Prop := ((p7) ∧ (b360))
  let b362 : Prop := ((¬p90) ∧ (¬p91))
  let b363 : Prop := ((¬p89) ∧ (b362))
  let b364 : Prop := ((p88) ∧ (b363))
  let b365 : Prop := ((p72) ∧ (b364))
  let b366 : Prop := ((¬p93) ∨ (¬p94))
  let b367 : Prop := ((¬p92) ∧ (b366))
  let b368 : Prop := ((p61) ∧ (b367))
  let b369 : Prop := ((p7) ∧ (b365) ∨ ¬(p7) ∧ (b368))
  let b370 : Prop := ((b361) ∨ (b369))
  let b371 : Prop := ((b358) ∨ (b370))
  let b372 : Prop := ((b348) ∨ (b371))
  let b373 : Prop := ((b334) ∨ (b372))
  let b374 : Prop := ((b304) ∨ (b373))
  let b375 : Prop := ((b301) ∨ (b374))
  let b376 : Prop := ((b300) ∨ (b375))
  let b377 : Prop := ((b299) ∨ (b376))
  let b378 : Prop := ((p95) ∧ (p96))
  let b379 : Prop := ((p11) ∧ (¬p7))
  let b380 : Prop := ((p10) ∧ (¬p7))
  let b381 : Prop := ((p97) ∧ (¬p98) ∨ ¬(p97) ∧ (¬p44))
  let b382 : Prop := ((¬p7) ∧ (b381))
  let b383 : Prop := ((p85) ∧ (b380) ∨ ¬(p85) ∧ (b382))
  let b384 : Prop := ((p41) ∧ (b379) ∨ ¬(p41) ∧ (b383))
  let b385 : Prop := ((p17) ∧ (b384))
  let b386 : Prop := ((¬p101) ∧ (¬p102))
  let b387 : Prop := ((p103) ∧ (¬p104))
  let b388 : Prop := ((p79) ∧ (b386) ∨ ¬(p79) ∧ (b387))
  let b389 : Prop := ((p107) ∧ (¬p108))
  let b390 : Prop := ((p106) ∧ (b389))
  let b391 : Prop := ((p105) ∧ (b390))
  let b392 : Prop := ((p100) ∧ (b388) ∨ ¬(p100) ∧ (b391))
  let b393 : Prop := ((¬p109) ∧ (¬p7))
  let b394 : Prop := ((p99) ∧ (b392) ∨ ¬(p99) ∧ (b393))
  let b395 : Prop := ((p18) ∧ (b394))
  let b396 : Prop := ((b385) ∨ (b395))
  let b397 : Prop := ((b272) ∨ (b276))
  let b398 : Prop := ((p4) ∧ (b396) ∨ ¬(p4) ∧ (b397))
  let b399 : Prop := ((¬p112) ∧ (¬p113))
  let b400 : Prop := ((¬p111) ∧ (b399))
  let b401 : Prop := ((p110) ∧ (b400))
  let b402 : Prop := ((p34) ∧ (b401))
  let b403 : Prop := ((¬p114) ∨ (¬p3))
  let b404 : Prop := ((¬p92) ∧ (b403))
  let b405 : Prop := ((p17) ∧ (b404))
  let b406 : Prop := ((¬p116) ∨ (¬p117))
  let b407 : Prop := ((¬p92) ∧ (b406))
  let b408 : Prop := ((p18) ∧ (b407))
  let b409 : Prop := ((p115) ∧ (b408))
  let b410 : Prop := ((b405) ∨ (b409))
  let b411 : Prop := ((p7) ∧ (b402) ∨ ¬(p7) ∧ (b410))
  let b412 : Prop := ((¬p4) ∧ (¬p97))
  let b413 : Prop := ((¬p87) ∧ (b412))
  let b414 : Prop := ((¬p86) ∧ (b413))
  let b415 : Prop := ((p17) ∧ (b414))
  let b416 : Prop := ((¬p119) ∧ (¬p4))
  let b417 : Prop := ((¬p118) ∧ (b416))
  let b418 : Prop := ((p18) ∧ (b417))
  let b419 : Prop := ((b415) ∨ (b418))
  let b420 : Prop := ((p7) ∧ (b419))
  let b421 : Prop := ((¬p123) ∧ (¬p124))
  let b422 : Prop := ((¬p122) ∧ (b421))
  let b423 : Prop := ((p121) ∧ (b422))
  let b424 : Prop := ((p129) ∧ (p130))
  let b425 : Prop := ((p127) ∧ (p128) ∨ ¬(p127) ∧ (b424))
  let b426 : Prop := ((p126) ∧ (b425) ∨ ¬(p126) ∧ (¬p131))
  let b427 : Prop := ((p34) ∧ (b426))
  let b428 : Prop := ((p125) ∧ (b427))
  let b429 : Prop := ((¬p66) ∧ (¬p33))
  let b430 : Prop := ((p9) ∧ (b429))
  let b431 : Prop := ((p136) ∧ (p137))
  let b432 : Prop := ((p134) ∧ (p135) ∨ ¬(p134) ∧ (b431))
  let b433 : Prop := ((p133) ∧ (b432) ∨ ¬(p133) ∧ (¬p138))
  let b434 : Prop := ((p132) ∧ (b433))
  let b435 : Prop := ((p115) ∧ (b434))
  let b436 : Prop := ((b430) ∨ (b435))
  let b437 : Prop := ((b428) ∨ (b436))
  let b438 : Prop := ((p120) ∧ (b423) ∨ ¬(p120) ∧ (b437))
  let b439 : Prop := ((¬p139) ∧ (¬p7))
  let b440 : Prop := ((¬p122) ∧ (b439))
  let b441 : Prop := ((p120) ∧ (b440))
  let b442 : Prop := ((¬p142) ∨ (¬p101))
  let b443 : Prop := ((p7) ∧ (p141) ∨ ¬(p7) ∧ (b442))
  let b444 : Prop := ((p140) ∧ (b443))
  let b445 : Prop := ((¬p107) ∧ (¬p143))
  let b446 : Prop := ((¬p7) ∧ (b445))
  let b447 : Prop := ((p99) ∧ (b444) ∨ ¬(p99) ∧ (b446))
  let b448 : Prop := ((p18) ∧ (b447))
  let b449 : Prop := ((p125) ∧ (b448))
  let b450 : Prop := ((¬p145) ∨ (¬p146))
  let b451 : Prop := ((p7) ∧ (p144) ∨ ¬(p7) ∧ (b450))
  let b452 : Prop := ((p11) ∧ (b451))
  let b453 : Prop := ((¬p28) ∧ (¬p12))
  let b454 : Prop := ((¬p7) ∧ (b453))
  let b455 : Prop := ((p41) ∧ (b452) ∨ ¬(p41) ∧ (b454))
  let b456 : Prop := ((p17) ∧ (b455))
  let b457 : Prop := ((¬p149) ∧ (¬p150))
  let b458 : Prop := ((p151) ∧ (¬p152))
  let b459 : Prop := ((p148) ∧ (b457) ∨ ¬(p148) ∧ (b458))
  let b460 : Prop := ((p154) ∧ (¬p54))
  let b461 : Prop := ((p153) ∧ (b460))
  let b462 : Prop := ((p105) ∧ (b461))
  let b463 : Prop := ((p100) ∧ (b459) ∨ ¬(p100) ∧ (b462))
  let b464 : Prop := ((¬p155) ∧ (¬p120))
  let b465 : Prop := ((p147) ∧ (b463) ∨ ¬(p147) ∧ (b464))
  let b466 : Prop := ((p95) ∧ (b465))
  let b467 : Prop := ((b456) ∨ (b466))
  let b468 : Prop := ((b449) ∨ (b467))
  let b469 : Prop := ((p125) ∧ (b275))
  let b470 : Prop := ((p13) ∧ (b469))
  let b471 : Prop := ((p158) ∧ (p159))
  let b472 : Prop := ((p56) ∧ (p157) ∨ ¬(p56) ∧ (b471))
  let b473 : Prop := ((¬p156) ∨ (b472))
  let b474 : Prop := ((p17) ∧ (b473))
  let b475 : Prop := ((p1) ∧ (b474))
  let b476 : Prop := ((p163) ∧ (p164))
  let b477 : Prop := ((p161) ∧ (p162) ∨ ¬(p161) ∧ (b476))
  let b478 : Prop := ((¬p160) ∨ (b477))
  let b479 : Prop := ((p18) ∧ (b478))
  let b480 : Prop := ((p1) ∧ (b479))
  let b481 : Prop := ((p115) ∧ (¬p166))
  let b482 : Prop := ((¬p165) ∧ (b481))
  let b483 : Prop := ((p95) ∧ (b482))
  let b484 : Prop := ((p15) ∧ (¬p167))
  let b485 : Prop := ((¬p14) ∧ (b484))
  let b486 : Prop := ((p17) ∧ (b485))
  let b487 : Prop := ((p13) ∧ (b486))
  let b488 : Prop := ((b483) ∨ (b487))
  let b489 : Prop := ((b480) ∨ (b488))
  let b490 : Prop := ((b475) ∨ (b489))
  let b491 : Prop := ((b470) ∨ (b490))
  let b492 : Prop := ((p4) ∧ (b468) ∨ ¬(p4) ∧ (b491))
  let b493 : Prop := ((b441) ∨ (b492))
  let b494 : Prop := ((b438) ∨ (b493))
  let b495 : Prop := ((b420) ∨ (b494))
  let b496 : Prop := ((b411) ∨ (b495))
  let b497 : Prop := ((b398) ∨ (b496))
  let b498 : Prop := ((b378) ∨ (b497))
  let b499 : Prop := ((b300) ∨ (b498))
  let b500 : Prop := ((b299) ∨ (b499))
  let b501 : Prop := ((¬p9) ∨ (¬p171))
  let b502 : Prop := ((p4) ∧ (p170) ∨ ¬(p4) ∧ (b501))
  let b503 : Prop := ((p169) ∧ (b502))
  let b504 : Prop := ((¬p87) ∧ (¬p172))
  let b505 : Prop := ((¬p4) ∧ (b504))
  let b506 : Prop := ((p168) ∧ (b503) ∨ ¬(p168) ∧ (b505))
  let b507 : Prop := ((p1) ∧ (¬p174))
  let b508 : Prop := ((¬p173) ∧ (b507))
  let b509 : Prop := ((p18) ∧ (b508))
  let b510 : Prop := ((p1) ∧ (¬p175))
  let b511 : Prop := ((¬p31) ∧ (b510))
  let b512 : Prop := ((¬p31) ∧ (p1))
  let b513 : Prop := ((p17) ∧ (b512))
  let b514 : Prop := ((¬p178) ∧ (¬p171))
  let b515 : Prop := ((¬p177) ∧ (b514))
  let b516 : Prop := ((¬p177) ∧ (¬p169))
  let b517 : Prop := ((p180) ∧ (b516))
  let b518 : Prop := ((p27) ∧ (b517))
  let b519 : Prop := ((p179) ∨ (b518))
  let b520 : Prop := ((p23) ∧ (b515) ∨ ¬(p23) ∧ (b519))
  let b521 : Prop := ((¬p180) ∧ (¬p4))
  let b522 : Prop := ((p168) ∧ (b520) ∨ ¬(p168) ∧ (b521))
  let b523 : Prop := ((p92) ∧ (¬p175))
  let b524 : Prop := ((p31) ∧ (¬p181) ∨ ¬(p31) ∧ (b523))
  let b525 : Prop := ((p176) ∧ (b522) ∨ ¬(p176) ∧ (b524))
  let b526 : Prop := ((b513) ∨ (b525))
  let b527 : Prop := ((b278) ∨ (b526))
  let b528 : Prop := ((b511) ∨ (b527))
  let b529 : Prop := ((b509) ∨ (b528))
  let b530 : Prop := ((p7) ∧ (¬b506) ∨ ¬(p7) ∧ (b529))
  let b531 : Prop := ((¬p183) ∧ (¬p91))
  let b532 : Prop := ((¬p45) ∧ (b531))
  let b533 : Prop := ((p182) ∧ (b532))
  let b534 : Prop := ((p36) ∧ (b533))
  let b535 : Prop := ((¬p184) ∧ (b403))
  let b536 : Prop := ((p1) ∧ (b535))
  let b537 : Prop := ((p4) ∧ (b534) ∨ ¬(p4) ∧ (b536))
  let b538 : Prop := ((¬p186) ∧ (¬p187))
  let b539 : Prop := ((p81) ∧ (¬p188))
  let b540 : Prop := ((p185) ∧ (b538) ∨ ¬(p185) ∧ (b539))
  let b541 : Prop := ((p180) ∧ (¬p84))
  let b542 : Prop := ((p189) ∧ (b541))
  let b543 : Prop := ((p23) ∧ (b542))
  let b544 : Prop := ((p46) ∧ (b540) ∨ ¬(p46) ∧ (b543))
  let b545 : Prop := ((¬p190) ∧ (¬p4))
  let b546 : Prop := ((p86) ∧ (b544) ∨ ¬(p86) ∧ (b545))
  let b547 : Prop := ((p7) ∧ (b546) ∨ ¬(p7) ∧ (b511))
  let b548 : Prop := ((¬p193) ∧ (¬p194))
  let b549 : Prop := ((¬p192) ∧ (b548))
  let b550 : Prop := ((p191) ∧ (b549))
  let b551 : Prop := ((¬p196) ∨ (¬p197))
  let b552 : Prop := ((¬p195) ∧ (b551))
  let b553 : Prop := ((p72) ∧ (b552))
  let b554 : Prop := ((p40) ∧ (b553))
  let b555 : Prop := ((p201) ∧ (p202))
  let b556 : Prop := ((p199) ∧ (p200) ∨ ¬(p199) ∧ (b555))
  let b557 : Prop := ((p198) ∧ (b556) ∨ ¬(p198) ∧ (¬p203))
  let b558 : Prop := ((p40) ∧ (b557))
  let b559 : Prop := ((p13) ∧ (b558))
  let b560 : Prop := ((b554) ∨ (b559))
  let b561 : Prop := ((p37) ∧ (b550) ∨ ¬(p37) ∧ (b560))
  let b562 : Prop := ((¬p17) ∨ (¬p186))
  let b563 : Prop := ((p4) ∧ (p204) ∨ ¬(p4) ∧ (b562))
  let b564 : Prop := ((p87) ∧ (b563))
  let b565 : Prop := ((¬p180) ∧ (¬p205))
  let b566 : Prop := ((¬p4) ∧ (b565))
  let b567 : Prop := ((p86) ∧ (b564) ∨ ¬(p86) ∧ (b566))
  let b568 : Prop := ((p61) ∧ (b567))
  let b569 : Prop := ((¬p206) ∧ (¬p207))
  let b570 : Prop := ((p208) ∧ (¬p209))
  let b571 : Prop := ((p47) ∧ (b569) ∨ ¬(p47) ∧ (b570))
  let b572 : Prop := ((p211) ∧ (¬p212))
  let b573 : Prop := ((p210) ∧ (b572))
  let b574 : Prop := ((p23) ∧ (b573))
  let b575 : Prop := ((p46) ∧ (b571) ∨ ¬(p46) ∧ (b574))
  let b576 : Prop := ((¬p213) ∧ (¬p37))
  let b577 : Prop := ((p89) ∧ (b575) ∨ ¬(p89) ∧ (b576))
  let b578 : Prop := ((p72) ∧ (b577))
  let b579 : Prop := ((b568) ∨ (b578))
  let b580 : Prop := ((p61) ∧ (b511))
  let b581 : Prop := ((p40) ∧ (¬p215))
  let b582 : Prop := ((¬p214) ∧ (b581))
  let b583 : Prop := ((p72) ∧ (b582))
  let b584 : Prop := ((b580) ∨ (b583))
  let b585 : Prop := ((p7) ∧ (b579) ∨ ¬(p7) ∧ (b584))
  let b586 : Prop := ((¬p11) ∧ (¬p7))
  let b587 : Prop := ((¬p41) ∧ (b586))
  let b588 : Prop := ((p4) ∧ (b587))
  let b589 : Prop := ((p95) ∧ (p216))
  let b590 : Prop := ((p72) ∧ (b589))
  let b591 : Prop := ((b590) ∨ (b589))
  let b592 : Prop := ((b588) ∨ (b591))
  let b593 : Prop := ((b585) ∨ (b592))
  let b594 : Prop := ((b561) ∨ (b593))
  let b595 : Prop := ((b547) ∨ (b594))
  let b596 : Prop := ((b304) ∨ (b595))
  let b597 : Prop := ((b537) ∨ (b596))
  let b598 : Prop := ((b299) ∨ (b597))
  let b599 : Prop := ((¬p142) ∨ (¬p218))
  let b600 : Prop := ((p4) ∧ (p217) ∨ ¬(p4) ∧ (b599))
  let b601 : Prop := ((p119) ∧ (b600))
  let b602 : Prop := ((¬p219) ∧ (¬p220))
  let b603 : Prop := ((¬p4) ∧ (b602))
  let b604 : Prop := ((p118) ∧ (b601) ∨ ¬(p118) ∧ (b603))
  let b605 : Prop := ((p18) ∧ (b604))
  let b606 : Prop := ((p115) ∧ (b605))
  let b607 : Prop := ((¬p145) ∨ (¬p222))
  let b608 : Prop := ((p4) ∧ (p221) ∨ ¬(p4) ∧ (b607))
  let b609 : Prop := ((p87) ∧ (b608))
  let b610 : Prop := ((¬p180) ∧ (¬p172))
  let b611 : Prop := ((¬p4) ∧ (b610))
  let b612 : Prop := ((p86) ∧ (b609) ∨ ¬(p86) ∧ (b611))
  let b613 : Prop := ((p17) ∧ (b612))
  let b614 : Prop := ((¬p223) ∧ (¬p224))
  let b615 : Prop := ((p225) ∧ (¬p226))
  let b616 : Prop := ((p148) ∧ (b614) ∨ ¬(p148) ∧ (b615))
  let b617 : Prop := ((p228) ∧ (¬p212))
  let b618 : Prop := ((p227) ∧ (b617))
  let b619 : Prop := ((p105) ∧ (b618))
  let b620 : Prop := ((p100) ∧ (b616) ∨ ¬(p100) ∧ (b619))
  let b621 : Prop := ((¬p229) ∧ (¬p120))
  let b622 : Prop := ((p111) ∧ (b620) ∨ ¬(p111) ∧ (b621))
  let b623 : Prop := ((p34) ∧ (b622))
  let b624 : Prop := ((b613) ∨ (b623))
  let b625 : Prop := ((b606) ∨ (b624))
  let b626 : Prop := ((p125) ∧ (¬p231))
  let b627 : Prop := ((¬p230) ∧ (b626))
  let b628 : Prop := ((p34) ∧ (b627))
  let b629 : Prop := ((p1) ∧ (¬p232))
  let b630 : Prop := ((¬p31) ∧ (b629))
  let b631 : Prop := ((p17) ∧ (b630))
  let b632 : Prop := ((p115) ∧ (b509))
  let b633 : Prop := ((b631) ∨ (b632))
  let b634 : Prop := ((b628) ∨ (b633))
  let b635 : Prop := ((p7) ∧ (b625) ∨ ¬(p7) ∧ (b634))
  let b636 : Prop := ((¬p234) ∧ (¬p113))
  let b637 : Prop := ((¬p147) ∧ (b636))
  let b638 : Prop := ((p233) ∧ (b637))
  let b639 : Prop := ((p95) ∧ (b638))
  let b640 : Prop := ((¬p235) ∨ (¬p236))
  let b641 : Prop := ((¬p184) ∧ (b640))
  let b642 : Prop := ((p17) ∧ (b641))
  let b643 : Prop := ((p1) ∧ (b642))
  let b644 : Prop := ((¬p237) ∨ (¬p238))
  let b645 : Prop := ((¬p184) ∧ (b644))
  let b646 : Prop := ((p18) ∧ (b645))
  let b647 : Prop := ((p1) ∧ (b646))
  let b648 : Prop := ((b643) ∨ (b647))
  let b649 : Prop := ((p4) ∧ (b639) ∨ ¬(p4) ∧ (b648))
  let b650 : Prop := ((¬p7) ∧ (¬p97))
  let b651 : Prop := ((¬p11) ∧ (b650))
  let b652 : Prop := ((¬p41) ∧ (b651))
  let b653 : Prop := ((p17) ∧ (b652))
  let b654 : Prop := ((¬p140) ∧ (¬p7))
  let b655 : Prop := ((¬p99) ∧ (b654))
  let b656 : Prop := ((p18) ∧ (b655))
  let b657 : Prop := ((b653) ∨ (b656))
  let b658 : Prop := ((p4) ∧ (b657))
  let b659 : Prop := ((¬p241) ∧ (¬p242))
  let b660 : Prop := ((¬p240) ∧ (b659))
  let b661 : Prop := ((p239) ∧ (b660))
  let b662 : Prop := ((¬p244) ∨ (¬p245))
  let b663 : Prop := ((¬p243) ∧ (b662))
  let b664 : Prop := ((p34) ∧ (b663))
  let b665 : Prop := ((p125) ∧ (b664))
  let b666 : Prop := ((¬p198) ∧ (¬p246))
  let b667 : Prop := ((p9) ∧ (b666))
  let b668 : Prop := ((p13) ∧ (b667))
  let b669 : Prop := ((p250) ∧ (p251))
  let b670 : Prop := ((p248) ∧ (p249) ∨ ¬(p248) ∧ (b669))
  let b671 : Prop := ((p247) ∧ (b670) ∨ ¬(p247) ∧ (¬p252))
  let b672 : Prop := ((p132) ∧ (b671))
  let b673 : Prop := ((p125) ∧ (b672))
  let b674 : Prop := ((p13) ∧ (b673))
  let b675 : Prop := ((b668) ∨ (b674))
  let b676 : Prop := ((b665) ∨ (b675))
  let b677 : Prop := ((p120) ∧ (b661) ∨ ¬(p120) ∧ (b676))
  let b678 : Prop := ((p36) ∧ (p253))
  let b679 : Prop := ((p34) ∧ (b678))
  let b680 : Prop := ((p87) ∧ (¬p4))
  let b681 : Prop := ((p171) ∧ (¬p4))
  let b682 : Prop := ((p97) ∧ (¬p254) ∨ ¬(p97) ∧ (¬p205))
  let b683 : Prop := ((¬p4) ∧ (b682))
  let b684 : Prop := ((p190) ∧ (b681) ∨ ¬(p190) ∧ (b683))
  let b685 : Prop := ((p86) ∧ (b680) ∨ ¬(p86) ∧ (b684))
  let b686 : Prop := ((p17) ∧ (b685))
  let b687 : Prop := ((¬p218) ∧ (¬p255))
  let b688 : Prop := ((p103) ∧ (¬p256))
  let b689 : Prop := ((p185) ∧ (b687) ∨ ¬(p185) ∧ (b688))
  let b690 : Prop := ((p219) ∧ (¬p108))
  let b691 : Prop := ((p257) ∧ (b690))
  let b692 : Prop := ((p105) ∧ (b691))
  let b693 : Prop := ((p100) ∧ (b689) ∨ ¬(p100) ∧ (b692))
  let b694 : Prop := ((¬p258) ∧ (¬p4))
  let b695 : Prop := ((p118) ∧ (b693) ∨ ¬(p118) ∧ (b694))
  let b696 : Prop := ((p18) ∧ (b695))
  let b697 : Prop := ((b686) ∨ (b696))
  let b698 : Prop := ((b513) ∨ (b509))
  let b699 : Prop := ((p7) ∧ (b697) ∨ ¬(p7) ∧ (b698))
  let b700 : Prop := ((b699) ∨ (b589))
  let b701 : Prop := ((b679) ∨ (b700))
  let b702 : Prop := ((b677) ∨ (b701))
  let b703 : Prop := ((b441) ∨ (b702))
  let b704 : Prop := ((b658) ∨ (b703))
  let b705 : Prop := ((b649) ∨ (b704))
  let b706 : Prop := ((b635) ∨ (b705))
  let b707 : Prop := ((b299) ∨ (b706))
  let b708 : Prop := ((b598) ∧ (b707))
  let b709 : Prop := ((b530) ∧ (b708))
  let b710 : Prop := ((b500) ∧ (b709))
  let b711 : Prop := ((b377) ∧ (b710))
  let b712 : Prop := ((b297) ∧ (b711))
  let b713 : Prop := ((b260) ∨ (¬b712))
  simp only [ite_prop_iff_or]
  change b713
  apply Classical.byContradiction
  intro bad
  have c1 : ¬b259 → ¬p2 → False := gateRule4 p2 p3
  have c2 : ¬b259 → ¬p3 → False := gateRule5 p2 p3
  have c6 : ¬b260 → ¬p1 → b259 → False := gateRule6 p1 b259
  have c27 : b267 → ¬p15 → False := gateRule14 p15 p16
  have c31 : b268 → ¬b267 → False := gateRule2 p14 b267
  have c34 : b269 → ¬b268 → False := gateRule15 p13 b268
  have c37 : b270 → ¬p15 → False := gateRule2 p14 p15
  have c40 : b271 → ¬b270 → False := gateRule15 p17 b270
  have c43 : b272 → ¬b271 → False := gateRule15 p13 b271
  have c45 : b273 → ¬p15 → False := gateRule14 p15 p20
  have c49 : b274 → ¬b273 → False := gateRule2 p19 b273
  have c52 : b275 → ¬b274 → False := gateRule15 p18 b274
  have c55 : b276 → ¬b275 → False := gateRule15 p13 b275
  have c60 : b278 → p1 → False := gateRule1 p1 b277
  have c64 : b279 → ¬b278 → False := gateRule2 p7 b278
  have c69 : b281 → p24 → False := gateRule1 p24 b280
  have c72 : b282 → p24 → False := gateRule16 p24 p6
  have c76 : b283 → ¬b282 → False := gateRule15 p28 b282
  have c79 : b284 → ¬b283 → False := gateRule15 p27 b283
  have c83 : b285 → ¬p26 → ¬b284 → False := gateRule17 p26 b284
  have c85 : p23 → ¬b281 → b286 → False := gateRule18 p23 b281 b285
  have c87 : ¬p23 → ¬b285 → b286 → False := gateRule3 p23 b281 b285
  have c89 : b287 → p7 → False := gateRule19 p28 p7
  have c92 : p5 → ¬b286 → b288 → False := gateRule18 p5 b286 b287
  have c94 : ¬p5 → ¬b287 → b288 → False := gateRule3 p5 b286 b287
  have c95 : b289 → ¬p13 → False := gateRule14 p13 p16
  have c99 : p14 → p30 → b290 → False := gateRule20 p14 p30 b289
  have c101 : ¬p14 → ¬b289 → b290 → False := gateRule21 p14 p30 b289
  have c103 : b291 → ¬b290 → False := gateRule15 p29 b290
  have c106 : p22 → ¬b288 → b292 → False := gateRule18 p22 b288 b291
  have c108 : ¬p22 → ¬b291 → b292 → False := gateRule3 p22 b288 b291
  have c111 : b293 → ¬b279 → ¬b292 → False := gateRule17 b279 b292
  have c114 : b294 → ¬b276 → ¬b293 → False := gateRule17 b276 b293
  have c117 : b295 → ¬b272 → ¬b294 → False := gateRule17 b272 b294
  have c120 : b296 → ¬b269 → ¬b295 → False := gateRule17 b269 b295
  have c124 : ¬p4 → ¬b296 → b297 → False := gateRule21 p4 b266 b296
  have c127 : b298 → p32 → p33 → False := gateRule0 p32 p33
  have c131 : ¬p1 → ¬b298 → b299 → False := gateRule21 p1 p31 b298
  have c133 : b300 → ¬p35 → False := gateRule15 p34 p35
  have c136 : b301 → ¬b300 → False := gateRule15 p36 b300
  have c139 : b302 → p7 → False := gateRule19 p39 p7
  have c142 : b303 → ¬b302 → False := gateRule2 p38 b302
  have c145 : b304 → ¬b303 → False := gateRule15 p37 b303
  have c154 : b307 → ¬p11 → False := gateRule22 p11 b306
  have c160 : b309 → p7 → False := gateRule1 p7 b308
  have c164 : p41 → ¬b307 → b310 → False := gateRule18 p41 b307 b309
  have c166 : ¬p41 → ¬b309 → b310 → False := gateRule3 p41 b307 b309
  have c168 : b311 → ¬b310 → False := gateRule15 p40 b310
  have c186 : b317 → ¬p23 → False := gateRule22 p23 b316
  have c192 : ¬p46 → ¬b317 → b318 → False := gateRule3 p46 b314 b317
  have c197 : p45 → ¬b318 → b320 → False := gateRule18 p45 b318 b319
  have c200 : b321 → ¬p36 → False := gateRule22 p36 b320
  have c201 : b321 → ¬b320 → False := gateRule15 p36 b320
  have c205 : b322 → ¬b311 → ¬b321 → False := gateRule17 b311 b321
  have c241 : p4 → ¬b322 → b334 → False := gateRule18 p4 b322 b333
  have c250 : b337 → ¬p63 → False := gateRule22 p63 b336
  have c264 : b341 → ¬p61 → False := gateRule22 p61 b340
  have c278 : b345 → ¬p72 → False := gateRule22 p72 b344
  have c282 : b346 → ¬b345 → False := gateRule15 p40 b345
  have c286 : b347 → ¬b341 → ¬b346 → False := gateRule17 b341 b346
  have c288 : p37 → ¬b337 → b348 → False := gateRule18 p37 b337 b347
  have c290 : ¬p37 → ¬b347 → b348 → False := gateRule3 p37 b337 b347
  have c307 : b354 → ¬p23 → False := gateRule22 p23 b353
  have c313 : ¬p46 → ¬b354 → b355 → False := gateRule3 p46 b351 b354
  have c315 : b356 → p7 → False := gateRule19 p85 p7
  have c318 : p41 → ¬b355 → b357 → False := gateRule18 p41 b355 b356
  have c320 : ¬p41 → ¬b356 → b357 → False := gateRule3 p41 b355 b356
  have c322 : p4 → ¬b357 → b358 → False := gateRule18 p4 b357 b269
  have c326 : b359 → p4 → False := gateRule19 p87 p4
  have c329 : b360 → ¬b359 → False := gateRule2 p86 b359
  have c332 : b361 → ¬b360 → False := gateRule15 p7 b360
  have c337 : b363 → p89 → False := gateRule1 p89 b362
  have c341 : b364 → ¬b363 → False := gateRule15 p88 b363
  have c344 : b365 → ¬b364 → False := gateRule15 p72 b364
  have c356 : p7 → ¬b365 → b369 → False := gateRule18 p7 b365 b368
  have c361 : b370 → ¬b361 → ¬b369 → False := gateRule17 b361 b369
  have c364 : b371 → ¬b358 → ¬b370 → False := gateRule17 b358 b370
  have c367 : b372 → ¬b348 → ¬b371 → False := gateRule17 b348 b371
  have c370 : b373 → ¬b334 → ¬b372 → False := gateRule17 b334 b372
  have c373 : b374 → ¬b304 → ¬b373 → False := gateRule17 b304 b373
  have c376 : b375 → ¬b301 → ¬b374 → False := gateRule17 b301 b374
  have c379 : b376 → ¬b300 → ¬b375 → False := gateRule17 b300 b375
  have c382 : b377 → ¬b299 → ¬b376 → False := gateRule17 b299 b376
  have c384 : b378 → ¬p96 → False := gateRule15 p95 p96
  have c386 : b379 → ¬p11 → False := gateRule14 p11 p7
  have c390 : b380 → p7 → False := gateRule23 p10 p7
  have c396 : b382 → p7 → False := gateRule1 p7 b381
  have c400 : p85 → ¬b380 → b383 → False := gateRule18 p85 b380 b382
  have c402 : ¬p85 → ¬b382 → b383 → False := gateRule3 p85 b380 b382
  have c404 : p41 → ¬b379 → b384 → False := gateRule18 p41 b379 b383
  have c406 : ¬p41 → ¬b383 → b384 → False := gateRule3 p41 b379 b383
  have c408 : b385 → ¬b384 → False := gateRule15 p17 b384
  have c440 : b395 → ¬p18 → False := gateRule22 p18 b394
  have c445 : b396 → ¬b385 → ¬b395 → False := gateRule17 b385 b395
  have c450 : p4 → ¬b396 → b398 → False := gateRule18 p4 b396 b397
  have c462 : b402 → ¬p34 → False := gateRule22 p34 b401
  have c490 : p7 → ¬b402 → b411 → False := gateRule18 p7 b402 b410
  have c493 : b412 → p4 → False := gateRule16 p4 p97
  have c497 : b413 → ¬b412 → False := gateRule2 p87 b412
  have c500 : b414 → ¬b413 → False := gateRule2 p86 b413
  have c503 : b415 → ¬b414 → False := gateRule15 p17 b414
  have c511 : b418 → ¬p18 → False := gateRule22 p18 b417
  have c516 : b419 → ¬b415 → ¬b418 → False := gateRule17 b415 b418
  have c518 : b420 → ¬b419 → False := gateRule15 p7 b419
  have c540 : b427 → ¬p34 → False := gateRule22 p34 b426
  have c544 : b428 → ¬b427 → False := gateRule15 p125 b427
  have c547 : b429 → p33 → False := gateRule19 p66 p33
  have c550 : b430 → ¬b429 → False := gateRule15 p9 b429
  have c563 : b434 → ¬p132 → False := gateRule22 p132 b433
  have c567 : b435 → ¬b434 → False := gateRule15 p115 b434
  have c571 : b436 → ¬b430 → ¬b435 → False := gateRule17 b430 b435
  have c574 : b437 → ¬b428 → ¬b436 → False := gateRule17 b428 b436
  have c578 : ¬p120 → ¬b437 → b438 → False := gateRule3 p120 b423 b437
  have c585 : b441 → ¬p120 → False := gateRule22 p120 b440
  have c608 : b448 → ¬p18 → False := gateRule22 p18 b447
  have c612 : b449 → ¬b448 → False := gateRule15 p125 b448
  have c621 : b452 → ¬p11 → False := gateRule22 p11 b451
  have c627 : b454 → p7 → False := gateRule1 p7 b453
  have c631 : p41 → ¬b452 → b455 → False := gateRule18 p41 b452 b454
  have c633 : ¬p41 → ¬b454 → b455 → False := gateRule3 p41 b452 b454
  have c635 : b456 → ¬b455 → False := gateRule15 p17 b455
  have c660 : b464 → p155 → False := gateRule16 p155 p120
  have c666 : ¬p147 → ¬b464 → b465 → False := gateRule3 p147 b463 b464
  have c668 : b466 → ¬b465 → False := gateRule15 p95 b465
  have c672 : b467 → ¬b456 → ¬b466 → False := gateRule17 b456 b466
  have c675 : b468 → ¬b449 → ¬b467 → False := gateRule17 b449 b467
  have c748 : p4 → ¬b468 → b492 → False := gateRule18 p4 b468 b491
  have c753 : b493 → ¬b441 → ¬b492 → False := gateRule17 b441 b492
  have c756 : b494 → ¬b438 → ¬b493 → False := gateRule17 b438 b493
  have c759 : b495 → ¬b420 → ¬b494 → False := gateRule17 b420 b494
  have c762 : b496 → ¬b411 → ¬b495 → False := gateRule17 b411 b495
  have c765 : b497 → ¬b398 → ¬b496 → False := gateRule17 b398 b496
  have c768 : b498 → ¬b378 → ¬b497 → False := gateRule17 b378 b497
  have c771 : b499 → ¬b300 → ¬b498 → False := gateRule17 b300 b498
  have c774 : b500 → ¬b299 → ¬b499 → False := gateRule17 b299 b499
  have c795 : b507 → ¬p1 → False := gateRule14 p1 p174
  have c799 : b508 → ¬b507 → False := gateRule2 p173 b507
  have c802 : b509 → ¬b508 → False := gateRule15 p18 b508
  have c811 : b512 → ¬p1 → False := gateRule2 p31 p1
  have c814 : b513 → ¬b512 → False := gateRule15 p17 b512
  have c875 : b532 → p45 → False := gateRule1 p45 b531
  have c879 : b533 → ¬b532 → False := gateRule15 p182 b532
  have c881 : b534 → ¬p36 → False := gateRule22 p36 b533
  have c882 : b534 → ¬b533 → False := gateRule15 p36 b533
  have c891 : p4 → ¬b534 → b537 → False := gateRule18 p4 b534 b536
  have c910 : b543 → ¬p23 → False := gateRule22 p23 b542
  have c916 : ¬p46 → ¬b543 → b544 → False := gateRule3 p46 b540 b543
  have c921 : p86 → ¬b544 → b546 → False := gateRule18 p86 b544 b545
  have c925 : p7 → ¬b546 → b547 → False := gateRule18 p7 b546 b511
  have c928 : b548 → p193 → False := gateRule16 p193 p194
  have c932 : b549 → ¬b548 → False := gateRule2 p192 b548
  have c935 : b550 → ¬b549 → False := gateRule15 p191 b549
  have c943 : b553 → ¬p72 → False := gateRule22 p72 b552
  have c947 : b554 → ¬b553 → False := gateRule15 p40 b553
  have c960 : b558 → ¬p40 → False := gateRule22 p40 b557
  have c963 : b559 → ¬p13 → False := gateRule22 p13 b558
  have c964 : b559 → ¬b558 → False := gateRule15 p13 b558
  have c968 : b560 → ¬b554 → ¬b559 → False := gateRule17 b554 b559
  have c970 : p37 → ¬b550 → b561 → False := gateRule18 p37 b550 b560
  have c972 : ¬p37 → ¬b560 → b561 → False := gateRule3 p37 b550 b560
  have c977 : p4 → ¬p204 → b563 → False := gateRule18 p4 p204 b562
  have c981 : b564 → ¬b563 → False := gateRule15 p87 b563
  have c990 : p86 → ¬b564 → b567 → False := gateRule18 p86 b564 b566
  have c994 : b568 → ¬b567 → False := gateRule15 p61 b567
  have c1012 : b574 → ¬p23 → False := gateRule22 p23 b573
  have c1018 : ¬p46 → ¬b574 → b575 → False := gateRule3 p46 b571 b574
  have c1023 : p89 → ¬b575 → b577 → False := gateRule18 p89 b575 b576
  have c1027 : b578 → ¬b577 → False := gateRule15 p72 b577
  have c1031 : b579 → ¬b568 → ¬b578 → False := gateRule17 b568 b578
  have c1048 : p7 → ¬b579 → b585 → False := gateRule18 p7 b579 b584
  have c1052 : b586 → p7 → False := gateRule19 p11 p7
  have c1055 : b587 → ¬b586 → False := gateRule2 p41 b586
  have c1058 : b588 → ¬b587 → False := gateRule15 p4 b587
  have c1061 : b589 → ¬p216 → False := gateRule15 p95 p216
  have c1064 : b590 → ¬b589 → False := gateRule15 p72 b589
  have c1068 : b591 → ¬b590 → ¬b589 → False := gateRule17 b590 b589
  have c1071 : b592 → ¬b588 → ¬b591 → False := gateRule17 b588 b591
  have c1074 : b593 → ¬b585 → ¬b592 → False := gateRule17 b585 b592
  have c1077 : b594 → ¬b561 → ¬b593 → False := gateRule17 b561 b593
  have c1080 : b595 → ¬b547 → ¬b594 → False := gateRule17 b547 b594
  have c1083 : b596 → ¬b304 → ¬b595 → False := gateRule17 b304 b595
  have c1086 : b597 → ¬b537 → ¬b596 → False := gateRule17 b537 b596
  have c1089 : b598 → ¬b299 → ¬b597 → False := gateRule17 b299 b597
  have c1110 : b605 → ¬p18 → False := gateRule22 p18 b604
  have c1114 : b606 → ¬b605 → False := gateRule15 p115 b605
  have c1123 : b609 → ¬p87 → False := gateRule22 p87 b608
  have c1129 : b611 → p4 → False := gateRule1 p4 b610
  have c1133 : p86 → ¬b609 → b612 → False := gateRule18 p86 b609 b611
  have c1135 : ¬p86 → ¬b611 → b612 → False := gateRule3 p86 b609 b611
  have c1137 : b613 → ¬b612 → False := gateRule15 p17 b612
  have c1169 : b623 → ¬p34 → False := gateRule22 p34 b622
  have c1174 : b624 → ¬b613 → ¬b623 → False := gateRule17 b613 b623
  have c1177 : b625 → ¬b606 → ¬b624 → False := gateRule17 b606 b624
  have c1184 : b628 → ¬p34 → False := gateRule22 p34 b627
  have c1187 : b629 → ¬p1 → False := gateRule14 p1 p232
  have c1191 : b630 → ¬b629 → False := gateRule2 p31 b629
  have c1194 : b631 → ¬b630 → False := gateRule15 p17 b630
  have c1197 : b632 → ¬b509 → False := gateRule15 p115 b509
  have c1201 : b633 → ¬b631 → ¬b632 → False := gateRule17 b631 b632
  have c1204 : b634 → ¬b628 → ¬b633 → False := gateRule17 b628 b633
  have c1206 : p7 → ¬b625 → b635 → False := gateRule18 p7 b625 b634
  have c1208 : ¬p7 → ¬b634 → b635 → False := gateRule3 p7 b625 b634
  have c1209 : b636 → p234 → False := gateRule16 p234 p113
  have c1213 : b637 → ¬b636 → False := gateRule2 p147 b636
  have c1216 : b638 → ¬b637 → False := gateRule15 p233 b637
  have c1219 : b639 → ¬b638 → False := gateRule15 p95 b638
  have c1230 : b643 → ¬p1 → False := gateRule22 p1 b642
  have c1242 : b647 → ¬p1 → False := gateRule22 p1 b646
  have c1247 : b648 → ¬b643 → ¬b647 → False := gateRule17 b643 b647
  have c1249 : p4 → ¬b639 → b649 → False := gateRule18 p4 b639 b648
  have c1251 : ¬p4 → ¬b648 → b649 → False := gateRule3 p4 b639 b648
  have c1252 : b650 → p7 → False := gateRule16 p7 p97
  have c1256 : b651 → ¬b650 → False := gateRule2 p11 b650
  have c1259 : b652 → ¬b651 → False := gateRule2 p41 b651
  have c1262 : b653 → ¬b652 → False := gateRule15 p17 b652
  have c1270 : b656 → ¬p18 → False := gateRule22 p18 b655
  have c1275 : b657 → ¬b653 → ¬b656 → False := gateRule17 b653 b656
  have c1276 : b658 → ¬p4 → False := gateRule22 p4 b657
  have c1277 : b658 → ¬b657 → False := gateRule15 p4 b657
  have c1294 : b664 → ¬p34 → False := gateRule22 p34 b663
  have c1298 : b665 → ¬b664 → False := gateRule15 p125 b664
  have c1301 : b666 → p246 → False := gateRule19 p198 p246
  have c1304 : b667 → ¬b666 → False := gateRule15 p9 b666
  have c1306 : b668 → ¬p13 → False := gateRule22 p13 b667
  have c1307 : b668 → ¬b667 → False := gateRule15 p13 b667
  have c1320 : b672 → ¬p132 → False := gateRule22 p132 b671
  have c1324 : b673 → ¬b672 → False := gateRule15 p125 b672
  have c1327 : b674 → ¬b673 → False := gateRule15 p13 b673
  have c1331 : b675 → ¬b668 → ¬b674 → False := gateRule17 b668 b674
  have c1334 : b676 → ¬b665 → ¬b675 → False := gateRule17 b665 b675
  have c1338 : ¬p120 → ¬b676 → b677 → False := gateRule3 p120 b661 b676
  have c1340 : b678 → ¬p253 → False := gateRule15 p36 p253
  have c1343 : b679 → ¬b678 → False := gateRule15 p34 b678
  have c1346 : b680 → p4 → False := gateRule23 p87 p4
  have c1349 : b681 → p4 → False := gateRule23 p171 p4
  have c1355 : b683 → p4 → False := gateRule1 p4 b682
  have c1359 : p190 → ¬b681 → b684 → False := gateRule18 p190 b681 b683
  have c1361 : ¬p190 → ¬b683 → b684 → False := gateRule3 p190 b681 b683
  have c1363 : p86 → ¬b680 → b685 → False := gateRule18 p86 b680 b684
  have c1365 : ¬p86 → ¬b684 → b685 → False := gateRule3 p86 b680 b684
  have c1367 : b686 → ¬b685 → False := gateRule15 p17 b685
  have c1399 : b696 → ¬p18 → False := gateRule22 p18 b695
  have c1404 : b697 → ¬b686 → ¬b696 → False := gateRule17 b686 b696
  have c1406 : ¬b698 → b509 → False := gateRule8 b513 b509
  have c1407 : b698 → ¬b513 → ¬b509 → False := gateRule17 b513 b509
  have c1409 : p7 → ¬b697 → b699 → False := gateRule18 p7 b697 b698
  have c1411 : ¬p7 → ¬b698 → b699 → False := gateRule3 p7 b697 b698
  have c1414 : b700 → ¬b699 → ¬b589 → False := gateRule17 b699 b589
  have c1417 : b701 → ¬b679 → ¬b700 → False := gateRule17 b679 b700
  have c1420 : b702 → ¬b677 → ¬b701 → False := gateRule17 b677 b701
  have c1423 : b703 → ¬b441 → ¬b702 → False := gateRule17 b441 b702
  have c1426 : b704 → ¬b658 → ¬b703 → False := gateRule17 b658 b703
  have c1429 : b705 → ¬b649 → ¬b704 → False := gateRule17 b649 b704
  have c1432 : b706 → ¬b635 → ¬b705 → False := gateRule17 b635 b705
  have c1435 : b707 → ¬b299 → ¬b706 → False := gateRule17 b299 b706
  have c1436 : b708 → ¬b598 → False := gateRule22 b598 b707
  have c1437 : b708 → ¬b707 → False := gateRule15 b598 b707
  have c1440 : b709 → ¬b708 → False := gateRule15 b530 b708
  have c1442 : b710 → ¬b500 → False := gateRule22 b500 b709
  have c1443 : b710 → ¬b709 → False := gateRule15 b500 b709
  have c1445 : b711 → ¬b377 → False := gateRule22 b377 b710
  have c1446 : b711 → ¬b710 → False := gateRule15 b377 b710
  have c1448 : b712 → ¬b297 → False := gateRule22 b297 b711
  have c1449 : b712 → ¬b711 → False := gateRule15 b297 b711
  have c1451 : ¬b713 → b260 → False := gateRule24 b260 b712
  have c1452 : ¬b713 → ¬b712 → False := gateRule13 b260 b712
  have c1454 : b713 → False := bad
  have c1455 : p35 → False := ar30_6_1455 k r0 r1 r2 r3 dom
  have c1457 : p7 → ¬p4 → ¬p1 → False := ar30_6_1457 k r0 r1 r2 r3 dom
  have c1459 : p15 → False := ar30_6_1459 k r0 r1 r2 r3 dom
  have c1463 : ¬p30 → False := ar30_6_1463 k r0 r1 r2 r3 dom
  have c1466 : p3 → ¬p32 → False := ar30_6_1466 k r0 r1 r2 r3 dom
  have c1467 : ¬p1 → ¬p33 → p2 → False := ar30_6_1467 k r0 r1 r2 r3 dom
  have c1468 : p96 → False := ar30_6_1468 k r0 r1 r2 r3 dom
  have c1469 : p216 → False := ar30_6_1469 k r0 r1 r2 r3 dom
  have c1470 : p253 → False := ar30_6_1470 k r0 r1 r2 r3 dom
  have c1474 : p36 → p40 → False := ar30_6_1474 k r0 r1 r2 r3 dom
  have c1477 : p23 → p2 → False := ar30_6_1477 k r0 r1 r2 r3 dom
  have c1478 : p11 → p2 → False := ar30_6_1478 k r0 r1 r2 r3 dom
  have c1479 : ¬p155 → p87 → False := ar30_6_1479 k r0 r1 r2 r3 dom
  have c1480 : p7 → ¬p234 → p2 → False := ar30_6_1480 k r0 r1 r2 r3 dom
  have c1482 : ¬p7 → p4 → False := ar30_6_1482 k r0 r1 r2 r3 dom
  have c1486 : p204 → False := ar30_6_1486 k r0 r1 r2 r3 dom
  have c1490 : p18 → p4 → p2 → False := ar30_6_1490 k r0 r1 r2 r3 dom
  have c1494 : ¬p1 → p2 → ¬p73 → False := ar30_6_1494 k r0 r1 r2 r3 dom
  have c1496 : ¬p246 → p73 → False := ar30_6_1496 k r0 r1 r2 r3 dom
  have c1497 : p3 → p34 → ¬p1 → False := ar30_6_1497 k r0 r1 r2 r3 dom
  have c1503 : p3 → p132 → ¬p1 → False := ar30_6_1503 k r0 r1 r2 r3 dom
  have c1504 : p120 → p2 → False := ar30_6_1504 k r0 r1 r2 r3 dom
  have c1505 : p13 → p1 → False := ar30_6_1505 k r0 r1 r2 r3 dom
  have c1510 : p22 → p1 → ¬p7 → False := ar30_6_1510 k r0 r1 r2 r3 dom
  have c1511 : p26 → False := ar30_6_1511 k r0 r1 r2 r3 dom
  have c1518 : p46 → ¬p23 → False := ar30_6_1518 k r0 r1 r2 r3 dom
  have c1519 : p22 → ¬p24 → p7 → ¬p4 → False := ar30_6_1519 k r0 r1 r2 r3 dom
  have c1520 : p147 → ¬p45 → False := ar30_6_1520 k r0 r1 r2 r3 dom
  have c1521 : p86 → ¬p89 → False := ar30_6_1521 k r0 r1 r2 r3 dom
  have c1522 : ¬p37 → p4 → p72 → False := ar30_6_1522 k r0 r1 r2 r3 dom
  have c1523 : p63 → ¬p193 → False := ar30_6_1523 k r0 r1 r2 r3 dom
  have c1524 : p13 → p61 → p7 → p2 → False := ar30_6_1524 k r0 r1 r2 r3 dom
  have c1525 : p1 → p4 → False := ar30_6_1525 k r0 r1 r2 r3 dom
  have c1526 : b260 → False := by
    intro h0
    have w0 : ¬b713 := fun hh => c1454 hh
    exact c1451 w0 h0
  have c1527 : ¬b712 → False := by
    intro h0
    have w0 : ¬b713 := fun hh => c1454 hh
    exact c1452 w0 h0
  have c1528 : ¬b297 → False := by
    intro h0
    have w0 : b712 := Classical.byContradiction (fun hh => c1527 hh)
    exact c1448 w0 h0
  have c1529 : ¬b711 → False := by
    intro h0
    have w0 : b712 := Classical.byContradiction (fun hh => c1527 hh)
    exact c1449 w0 h0
  have c1530 : ¬b377 → False := by
    intro h0
    have w0 : b711 := Classical.byContradiction (fun hh => c1529 hh)
    exact c1445 w0 h0
  have c1531 : ¬b710 → False := by
    intro h0
    have w0 : b711 := Classical.byContradiction (fun hh => c1529 hh)
    exact c1446 w0 h0
  have c1532 : ¬b500 → False := by
    intro h0
    have w0 : b710 := Classical.byContradiction (fun hh => c1531 hh)
    exact c1442 w0 h0
  have c1533 : ¬b709 → False := by
    intro h0
    have w0 : b710 := Classical.byContradiction (fun hh => c1531 hh)
    exact c1443 w0 h0
  have c1535 : ¬b708 → False := by
    intro h0
    have w0 : b709 := Classical.byContradiction (fun hh => c1533 hh)
    exact c1440 w0 h0
  have c1536 : ¬b598 → False := by
    intro h0
    have w0 : b708 := Classical.byContradiction (fun hh => c1535 hh)
    exact c1436 w0 h0
  have c1537 : ¬b707 → False := by
    intro h0
    have w0 : b708 := Classical.byContradiction (fun hh => c1535 hh)
    exact c1437 w0 h0
  have c1538 : b300 → False := by
    intro h0
    have w0 : ¬p35 := fun hh => c1455 hh
    exact c133 h0 w0
  have c1539 : b301 → False := by
    intro h0
    have w0 : ¬b300 := fun hh => c1538 hh
    exact c136 h0 w0
  have c1540 : b267 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c1459 hh
    exact c27 h0 w0
  have c1541 : b270 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c1459 hh
    exact c37 h0 w0
  have c1542 : b273 → False := by
    intro h0
    have w0 : ¬p15 := fun hh => c1459 hh
    exact c45 h0 w0
  have c1544 : b268 → False := by
    intro h0
    have w0 : ¬b267 := fun hh => c1540 hh
    exact c31 h0 w0
  have c1545 : b271 → False := by
    intro h0
    have w0 : ¬b270 := fun hh => c1541 hh
    exact c40 h0 w0
  have c1546 : b274 → False := by
    intro h0
    have w0 : ¬b273 := fun hh => c1542 hh
    exact c49 h0 w0
  have c1548 : b269 → False := by
    intro h0
    have w0 : ¬b268 := fun hh => c1544 hh
    exact c34 h0 w0
  have c1550 : b272 → False := by
    intro h0
    have w0 : ¬b271 := fun hh => c1545 hh
    exact c43 h0 w0
  have c1551 : b275 → False := by
    intro h0
    have w0 : ¬b274 := fun hh => c1546 hh
    exact c52 h0 w0
  have c1554 : b276 → False := by
    intro h0
    have w0 : ¬b275 := fun hh => c1551 hh
    exact c55 h0 w0
  have c1559 : b378 → False := by
    intro h0
    have w0 : ¬p96 := fun hh => c1468 hh
    exact c384 h0 w0
  have c1560 : b589 → False := by
    intro h0
    have w0 : ¬p216 := fun hh => c1469 hh
    exact c1061 h0 w0
  have c1561 : b590 → False := by
    intro h0
    have w0 : ¬b589 := fun hh => c1560 hh
    exact c1064 h0 w0
  have c1562 : b591 → False := by
    intro h0
    have w0 : ¬b590 := fun hh => c1561 hh
    have w1 : ¬b589 := fun hh => c1560 hh
    exact c1068 h0 w0 w1
  have c1563 : b678 → False := by
    intro h0
    have w0 : ¬p253 := fun hh => c1470 hh
    exact c1340 h0 w0
  have c1564 : b679 → False := by
    intro h0
    have w0 : ¬b678 := fun hh => c1563 hh
    exact c1343 h0 w0
  have c1574 : b668 → False := by
    intro h0
    have w0 : ¬b260 := fun hh => c1526 hh
    have w1 : p13 := Classical.byContradiction (fun hh => c1306 h0 hh)
    have w2 : b667 := Classical.byContradiction (fun hh => c1307 h0 hh)
    have w3 : ¬p1 := fun hh => c1505 w1 hh
    have w4 : b666 := Classical.byContradiction (fun hh => c1304 w2 hh)
    have w5 : ¬b259 := fun hh => c6 w0 w3 hh
    have w6 : ¬p246 := fun hh => c1301 w4 hh
    have w7 : p2 := Classical.byContradiction (fun hh => c1 w5 hh)
    have w8 : ¬p73 := fun hh => c1496 w6 hh
    exact c1494 w3 w7 w8
  have c1575 : ¬p1 → b698 → False := by
    intro h0 h1
    have w0 : ¬b507 := fun hh => c795 hh h0
    have w1 : ¬b512 := fun hh => c811 hh h0
    have w2 : ¬b508 := fun hh => c799 hh w0
    have w3 : ¬b513 := fun hh => c814 hh w1
    have w4 : ¬b509 := fun hh => c802 hh w2
    exact c1407 h1 w3 w4
  have c1576 : b290 → ¬b289 → False := by
    intro h0 h1
    have w0 : p30 := Classical.byContradiction (fun hh => c1463 hh)
    have w1 : ¬p14 := fun hh => c99 hh w0 h0
    exact c101 w1 h1 h0
  have c1577 : p1 → False := by
    intro h0
    have w0 : b297 := Classical.byContradiction (fun hh => c1528 hh)
    have w1 : ¬b269 := fun hh => c1548 hh
    have w2 : ¬b272 := fun hh => c1550 hh
    have w3 : ¬b276 := fun hh => c1554 hh
    have w4 : ¬p26 := fun hh => c1511 hh
    have w5 : ¬b278 := fun hh => c60 hh h0
    have w6 : ¬p13 := fun hh => c1505 hh h0
    have w7 : ¬b279 := fun hh => c64 hh w5
    have w8 : ¬b289 := fun hh => c95 hh w6
    have w9 : ¬b290 := fun hh => c1576 hh w8
    have w10 : ¬p4 := fun hh => c1525 h0 hh
    have w11 : ¬b291 := fun hh => c103 hh w9
    have w12 : b296 := Classical.byContradiction (fun hh => c124 w10 hh w0)
    have w13 : b295 := Classical.byContradiction (fun hh => c120 w12 w1 hh)
    have w14 : b294 := Classical.byContradiction (fun hh => c117 w13 w2 hh)
    have w15 : b293 := Classical.byContradiction (fun hh => c114 w14 w3 hh)
    have w16 : b292 := Classical.byContradiction (fun hh => c111 w15 w7 hh)
    have w17 : p22 := Classical.byContradiction (fun hh => c108 hh w11 w16)
    have w18 : p7 := Classical.byContradiction (fun hh => c1510 w17 h0 hh)
    have w19 : p24 := Classical.byContradiction (fun hh => c1519 w17 hh w18 w10)
    have w20 : b288 := Classical.byContradiction (fun hh => c106 w17 hh w16)
    have w21 : ¬b287 := fun hh => c89 hh w18
    have w22 : ¬b281 := fun hh => c69 hh w19
    have w23 : ¬b282 := fun hh => c72 hh w19
    have w24 : p5 := Classical.byContradiction (fun hh => c94 hh w21 w20)
    have w25 : ¬b283 := fun hh => c76 hh w23
    have w26 : b286 := Classical.byContradiction (fun hh => c92 w24 hh w20)
    have w27 : ¬b284 := fun hh => c79 hh w25
    have w28 : ¬p23 := fun hh => c85 hh w22 w26
    have w29 : ¬b285 := fun hh => c83 hh w4 w27
    exact c87 w28 w29 w26
  have c1578 : b259 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c1577 hh
    have w1 : ¬b260 := fun hh => c1526 hh
    exact c6 w1 w0 h0
  have c1586 : b629 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c1577 hh
    exact c1187 h0 w0
  have c1587 : b643 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c1577 hh
    exact c1230 h0 w0
  have c1588 : b647 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c1577 hh
    exact c1242 h0 w0
  have c1589 : b698 → False := by
    intro h0
    have w0 : ¬p1 := fun hh => c1577 hh
    exact c1575 w0 h0
  have c1590 : ¬p2 → False := by
    intro h0
    have w0 : ¬b259 := fun hh => c1578 hh
    exact c1 w0 h0
  have c1591 : ¬p3 → False := by
    intro h0
    have w0 : ¬b259 := fun hh => c1578 hh
    exact c2 w0 h0
  have c1595 : b630 → False := by
    intro h0
    have w0 : ¬b629 := fun hh => c1586 hh
    exact c1191 h0 w0
  have c1596 : b648 → False := by
    intro h0
    have w0 : ¬b643 := fun hh => c1587 hh
    have w1 : ¬b647 := fun hh => c1588 hh
    exact c1247 h0 w0 w1
  have c1597 : b509 → False := by
    intro h0
    have w0 : ¬b698 := fun hh => c1589 hh
    exact c1406 w0 h0
  have c1598 : p23 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    exact c1477 h0 w0
  have c1599 : p11 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    exact c1478 h0 w0
  have c1602 : p120 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    exact c1504 h0 w0
  have c1604 : ¬p33 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w1 : ¬p1 := fun hh => c1577 hh
    exact c1467 w1 h0 w0
  have c1605 : ¬p32 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1591 hh)
    exact c1466 w0 h0
  have c1606 : p34 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1591 hh)
    have w1 : ¬p1 := fun hh => c1577 hh
    exact c1497 w0 h0 w1
  have c1607 : p132 → False := by
    intro h0
    have w0 : p3 := Classical.byContradiction (fun hh => c1591 hh)
    have w1 : ¬p1 := fun hh => c1577 hh
    exact c1503 w0 h0 w1
  have c1609 : b631 → False := by
    intro h0
    have w0 : ¬b630 := fun hh => c1595 hh
    exact c1194 h0 w0
  have c1610 : b632 → False := by
    intro h0
    have w0 : ¬b509 := fun hh => c1597 hh
    exact c1197 h0 w0
  have c1611 : b317 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c1598 hh
    exact c186 h0 w0
  have c1612 : b354 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c1598 hh
    exact c307 h0 w0
  have c1613 : b543 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c1598 hh
    exact c910 h0 w0
  have c1614 : b574 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c1598 hh
    exact c1012 h0 w0
  have c1615 : p46 → False := by
    intro h0
    have w0 : ¬p23 := fun hh => c1598 hh
    exact c1518 h0 w0
  have c1616 : b307 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c1599 hh
    exact c154 h0 w0
  have c1617 : b452 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c1599 hh
    exact c621 h0 w0
  have c1623 : b441 → False := by
    intro h0
    have w0 : ¬p120 := fun hh => c1602 hh
    exact c585 h0 w0
  have c1625 : b429 → False := by
    intro h0
    have w0 : p33 := Classical.byContradiction (fun hh => c1604 hh)
    exact c547 h0 w0
  have c1626 : b298 → False := by
    intro h0
    have w0 : p33 := Classical.byContradiction (fun hh => c1604 hh)
    have w1 : p32 := Classical.byContradiction (fun hh => c1605 hh)
    exact c127 h0 w1 w0
  have c1627 : b402 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1606 hh
    exact c462 h0 w0
  have c1628 : b427 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1606 hh
    exact c540 h0 w0
  have c1629 : b623 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1606 hh
    exact c1169 h0 w0
  have c1630 : b628 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1606 hh
    exact c1184 h0 w0
  have c1631 : b664 → False := by
    intro h0
    have w0 : ¬p34 := fun hh => c1606 hh
    exact c1294 h0 w0
  have c1632 : b434 → False := by
    intro h0
    have w0 : ¬p132 := fun hh => c1607 hh
    exact c563 h0 w0
  have c1633 : b672 → False := by
    intro h0
    have w0 : ¬p132 := fun hh => c1607 hh
    exact c1320 h0 w0
  have c1634 : b633 → False := by
    intro h0
    have w0 : ¬b631 := fun hh => c1609 hh
    have w1 : ¬b632 := fun hh => c1610 hh
    exact c1201 h0 w0 w1
  have c1635 : b318 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c1615 hh
    have w1 : ¬b317 := fun hh => c1611 hh
    exact c192 w0 w1 h0
  have c1636 : b355 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c1615 hh
    have w1 : ¬b354 := fun hh => c1612 hh
    exact c313 w0 w1 h0
  have c1637 : b544 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c1615 hh
    have w1 : ¬b543 := fun hh => c1613 hh
    exact c916 w0 w1 h0
  have c1638 : b575 → False := by
    intro h0
    have w0 : ¬p46 := fun hh => c1615 hh
    have w1 : ¬b574 := fun hh => c1614 hh
    exact c1018 w0 w1 h0
  have c1642 : b430 → False := by
    intro h0
    have w0 : ¬b429 := fun hh => c1625 hh
    exact c550 h0 w0
  have c1643 : b299 → False := by
    intro h0
    have w0 : ¬b298 := fun hh => c1626 hh
    have w1 : ¬p1 := fun hh => c1577 hh
    exact c131 w1 w0 h0
  have c1644 : b428 → False := by
    intro h0
    have w0 : ¬b427 := fun hh => c1628 hh
    exact c544 h0 w0
  have c1645 : b634 → False := by
    intro h0
    have w0 : ¬b628 := fun hh => c1630 hh
    have w1 : ¬b633 := fun hh => c1634 hh
    exact c1204 h0 w0 w1
  have c1646 : b665 → False := by
    intro h0
    have w0 : ¬b664 := fun hh => c1631 hh
    exact c1298 h0 w0
  have c1647 : b435 → False := by
    intro h0
    have w0 : ¬b434 := fun hh => c1632 hh
    exact c567 h0 w0
  have c1648 : b673 → False := by
    intro h0
    have w0 : ¬b672 := fun hh => c1633 hh
    exact c1324 h0 w0
  have c1651 : b436 → False := by
    intro h0
    have w0 : ¬b430 := fun hh => c1642 hh
    have w1 : ¬b435 := fun hh => c1647 hh
    exact c571 h0 w0 w1
  have c1652 : ¬b376 → False := by
    intro h0
    have w0 : ¬b299 := fun hh => c1643 hh
    have w1 : b377 := Classical.byContradiction (fun hh => c1530 hh)
    exact c382 w1 w0 h0
  have c1653 : ¬b499 → False := by
    intro h0
    have w0 : ¬b299 := fun hh => c1643 hh
    have w1 : b500 := Classical.byContradiction (fun hh => c1532 hh)
    exact c774 w1 w0 h0
  have c1654 : ¬b597 → False := by
    intro h0
    have w0 : ¬b299 := fun hh => c1643 hh
    have w1 : b598 := Classical.byContradiction (fun hh => c1536 hh)
    exact c1089 w1 w0 h0
  have c1655 : b437 → False := by
    intro h0
    have w0 : ¬b428 := fun hh => c1644 hh
    have w1 : ¬b436 := fun hh => c1651 hh
    exact c574 h0 w0 w1
  have c1656 : b674 → False := by
    intro h0
    have w0 : ¬b673 := fun hh => c1648 hh
    exact c1327 h0 w0
  have c1657 : ¬b375 → False := by
    intro h0
    have w0 : b376 := Classical.byContradiction (fun hh => c1652 hh)
    have w1 : ¬b300 := fun hh => c1538 hh
    exact c379 w0 w1 h0
  have c1658 : ¬b498 → False := by
    intro h0
    have w0 : b499 := Classical.byContradiction (fun hh => c1653 hh)
    have w1 : ¬b300 := fun hh => c1538 hh
    exact c771 w0 w1 h0
  have c1659 : b438 → False := by
    intro h0
    have w0 : ¬b437 := fun hh => c1655 hh
    have w1 : ¬p120 := fun hh => c1602 hh
    exact c578 w1 w0 h0
  have c1660 : b675 → False := by
    intro h0
    have w0 : ¬b674 := fun hh => c1656 hh
    have w1 : ¬b668 := fun hh => c1574 hh
    exact c1331 h0 w1 w0
  have c1661 : ¬b374 → False := by
    intro h0
    have w0 : b375 := Classical.byContradiction (fun hh => c1657 hh)
    have w1 : ¬b301 := fun hh => c1539 hh
    exact c376 w0 w1 h0
  have c1662 : ¬b497 → False := by
    intro h0
    have w0 : b498 := Classical.byContradiction (fun hh => c1658 hh)
    have w1 : ¬b378 := fun hh => c1559 hh
    exact c768 w0 w1 h0
  have c1663 : b676 → False := by
    intro h0
    have w0 : ¬b675 := fun hh => c1660 hh
    have w1 : ¬b665 := fun hh => c1646 hh
    exact c1334 h0 w1 w0
  have c1664 : b677 → False := by
    intro h0
    have w0 : ¬b676 := fun hh => c1663 hh
    have w1 : ¬p120 := fun hh => c1602 hh
    exact c1338 w1 w0 h0
  have c1665 : p7 → b699 → False := by
    intro h0 h1
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w1 : ¬p1 := fun hh => c1577 hh
    have w2 : b697 := Classical.byContradiction (fun hh => c1409 h0 hh h1)
    have w3 : p4 := Classical.byContradiction (fun hh => c1457 h0 hh w1)
    have w4 : ¬b680 := fun hh => c1346 hh w3
    have w5 : ¬b681 := fun hh => c1349 hh w3
    have w6 : ¬b683 := fun hh => c1355 hh w3
    have w7 : ¬p18 := fun hh => c1490 hh w3 w0
    have w8 : ¬b696 := fun hh => c1399 hh w7
    have w9 : b686 := Classical.byContradiction (fun hh => c1404 w2 hh w8)
    have w10 : b685 := Classical.byContradiction (fun hh => c1367 w9 hh)
    have w11 : ¬p86 := fun hh => c1363 hh w4 w10
    have w12 : b684 := Classical.byContradiction (fun hh => c1365 w11 hh w10)
    have w13 : ¬p190 := fun hh => c1359 hh w5 w12
    exact c1361 w13 w6 w12
  have c1666 : b699 → False := by
    intro h0
    have w0 : ¬b698 := fun hh => c1589 hh
    have w1 : p7 := Classical.byContradiction (fun hh => c1411 hh w0 h0)
    exact c1665 w1 h0
  have c1667 : b379 → False := by
    intro h0
    have w0 : ¬p11 := fun hh => c1599 hh
    exact c386 h0 w0
  have c1668 : b700 → False := by
    intro h0
    have w0 : ¬b699 := fun hh => c1666 hh
    have w1 : ¬b589 := fun hh => c1560 hh
    exact c1414 h0 w0 w1
  have c1669 : b701 → False := by
    intro h0
    have w0 : ¬b700 := fun hh => c1668 hh
    have w1 : ¬b679 := fun hh => c1564 hh
    exact c1417 h0 w1 w0
  have c1670 : b702 → False := by
    intro h0
    have w0 : ¬b677 := fun hh => c1664 hh
    have w1 : ¬b701 := fun hh => c1669 hh
    exact c1420 h0 w0 w1
  have c1671 : b703 → False := by
    intro h0
    have w0 : ¬b702 := fun hh => c1670 hh
    have w1 : ¬b441 := fun hh => c1623 hh
    exact c1423 h0 w1 w0
  have c1672 : b658 → False := by
    intro h0
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w1 : p4 := Classical.byContradiction (fun hh => c1276 h0 hh)
    have w2 : b657 := Classical.byContradiction (fun hh => c1277 h0 hh)
    have w3 : p7 := Classical.byContradiction (fun hh => c1482 hh w1)
    have w4 : ¬p18 := fun hh => c1490 hh w1 w0
    have w5 : ¬b650 := fun hh => c1252 hh w3
    have w6 : ¬b656 := fun hh => c1270 hh w4
    have w7 : ¬b651 := fun hh => c1256 hh w5
    have w8 : b653 := Classical.byContradiction (fun hh => c1275 w2 hh w6)
    have w9 : ¬b652 := fun hh => c1259 hh w7
    exact c1262 w8 w9
  have c1673 : b704 → False := by
    intro h0
    have w0 : ¬b658 := fun hh => c1672 hh
    have w1 : ¬b703 := fun hh => c1671 hh
    exact c1426 h0 w0 w1
  have c1674 : b649 → p4 → False := by
    intro h0 h1
    have w0 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w1 : b639 := Classical.byContradiction (fun hh => c1249 h1 hh h0)
    have w2 : p7 := Classical.byContradiction (fun hh => c1482 hh h1)
    have w3 : b638 := Classical.byContradiction (fun hh => c1219 w1 hh)
    have w4 : p234 := Classical.byContradiction (fun hh => c1480 w2 hh w0)
    have w5 : b637 := Classical.byContradiction (fun hh => c1216 w3 hh)
    have w6 : ¬b636 := fun hh => c1209 hh w4
    exact c1213 w5 w6
  have c1675 : b649 → False := by
    intro h0
    have w0 : ¬b648 := fun hh => c1596 hh
    have w1 : p4 := Classical.byContradiction (fun hh => c1251 hh w0 h0)
    exact c1674 h0 w1
  have c1676 : b705 → False := by
    intro h0
    have w0 : ¬b649 := fun hh => c1675 hh
    have w1 : ¬b704 := fun hh => c1673 hh
    exact c1429 h0 w0 w1
  have c1678 : ¬p37 → b561 → ¬b559 → p4 → False := by
    intro h0 h1 h2 h3
    have w0 : ¬p72 := fun hh => c1522 h0 h3 hh
    have w1 : b560 := Classical.byContradiction (fun hh => c972 h0 hh h1)
    have w2 : ¬b553 := fun hh => c943 hh w0
    have w3 : b554 := Classical.byContradiction (fun hh => c968 w1 hh h2)
    exact c947 w3 w2
  have c1679 : b455 → ¬b454 → False := by
    intro h0 h1
    have w0 : ¬b452 := fun hh => c1617 hh
    have w1 : ¬p41 := fun hh => c631 hh w0 h0
    exact c633 w1 h1 h0
  have c1680 : b383 → p7 → False := by
    intro h0 h1
    have w0 : ¬b382 := fun hh => c396 hh h1
    have w1 : ¬b380 := fun hh => c390 hh h1
    have w2 : ¬p85 := fun hh => c400 hh w1 h0
    exact c402 w2 w0 h0
  have c1681 : ¬p41 → ¬b559 → b635 → False := by
    intro h0 h1 h2
    have w0 : ¬b402 := fun hh => c1627 hh
    have w1 : b374 := Classical.byContradiction (fun hh => c1661 hh)
    have w2 : ¬b544 := fun hh => c1637 hh
    have w3 : ¬b575 := fun hh => c1638 hh
    have w4 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w5 : ¬b623 := fun hh => c1629 hh
    have w6 : ¬p1 := fun hh => c1577 hh
    have w7 : ¬p204 := fun hh => c1486 hh
    have w8 : ¬b591 := fun hh => c1562 hh
    have w9 : ¬b634 := fun hh => c1645 hh
    have w10 : b497 := Classical.byContradiction (fun hh => c1662 hh)
    have w11 : ¬b438 := fun hh => c1659 hh
    have w12 : ¬b441 := fun hh => c1623 hh
    have w13 : ¬b318 := fun hh => c1635 hh
    have w14 : b597 := Classical.byContradiction (fun hh => c1654 hh)
    have w15 : p7 := Classical.byContradiction (fun hh => c1208 hh w9 h2)
    have w16 : ¬b383 := fun hh => c1680 hh w15
    have w17 : ¬b454 := fun hh => c627 hh w15
    have w18 : ¬b455 := fun hh => c1679 hh w17
    have w19 : ¬b456 := fun hh => c635 hh w18
    have w20 : ¬b586 := fun hh => c1052 hh w15
    have w21 : ¬b587 := fun hh => c1055 hh w20
    have w22 : ¬b588 := fun hh => c1058 hh w21
    have w23 : ¬b592 := fun hh => c1071 hh w22 w8
    have w24 : p4 := Classical.byContradiction (fun hh => c1457 w15 hh w6)
    have w25 : ¬b563 := fun hh => c977 w24 w7 hh
    have w26 : ¬b564 := fun hh => c981 hh w25
    have w27 : ¬b611 := fun hh => c1129 hh w24
    have w28 : b625 := Classical.byContradiction (fun hh => c1206 w15 hh h2)
    have w29 : ¬p18 := fun hh => c1490 hh w24 w4
    have w30 : ¬b605 := fun hh => c1110 hh w29
    have w31 : ¬b606 := fun hh => c1114 hh w30
    have w32 : b624 := Classical.byContradiction (fun hh => c1177 w28 w31 hh)
    have w33 : b613 := Classical.byContradiction (fun hh => c1174 w32 hh w5)
    have w34 : b612 := Classical.byContradiction (fun hh => c1137 w33 hh)
    have w35 : p86 := Classical.byContradiction (fun hh => c1135 hh w27 w34)
    have w36 : ¬b567 := fun hh => c990 w35 w26 hh
    have w37 : ¬b568 := fun hh => c994 hh w36
    have w38 : p89 := Classical.byContradiction (fun hh => c1521 w35 hh)
    have w39 : ¬b577 := fun hh => c1023 w38 w3 hh
    have w40 : ¬b578 := fun hh => c1027 hh w39
    have w41 : ¬b579 := fun hh => c1031 hh w37 w40
    have w42 : ¬b585 := fun hh => c1048 w15 w41 hh
    have w43 : ¬b593 := fun hh => c1074 hh w42 w23
    have w44 : ¬b359 := fun hh => c326 hh w24
    have w45 : ¬b360 := fun hh => c329 hh w44
    have w46 : ¬b361 := fun hh => c332 hh w45
    have w47 : ¬b363 := fun hh => c337 hh w38
    have w48 : ¬b364 := fun hh => c341 hh w47
    have w49 : ¬b365 := fun hh => c344 hh w48
    have w50 : ¬b369 := fun hh => c356 w15 w49 hh
    have w51 : ¬b370 := fun hh => c361 hh w46 w50
    have w52 : b609 := Classical.byContradiction (fun hh => c1133 w35 hh w34)
    have w53 : p87 := Classical.byContradiction (fun hh => c1123 w52 hh)
    have w54 : p155 := Classical.byContradiction (fun hh => c1479 hh w53)
    have w55 : ¬b464 := fun hh => c660 hh w54
    have w56 : ¬b546 := fun hh => c921 w35 w2 hh
    have w57 : ¬b547 := fun hh => c925 w15 w56 hh
    have w58 : ¬b418 := fun hh => c511 hh w29
    have w59 : ¬b412 := fun hh => c493 hh w24
    have w60 : ¬b413 := fun hh => c497 hh w59
    have w61 : ¬b414 := fun hh => c500 hh w60
    have w62 : ¬b415 := fun hh => c503 hh w61
    have w63 : ¬b419 := fun hh => c516 hh w62 w58
    have w64 : ¬b420 := fun hh => c518 hh w63
    have w65 : ¬b448 := fun hh => c608 hh w29
    have w66 : ¬b449 := fun hh => c612 hh w65
    have w67 : ¬b302 := fun hh => c139 hh w15
    have w68 : ¬b303 := fun hh => c142 hh w67
    have w69 : ¬b304 := fun hh => c145 hh w68
    have w70 : b373 := Classical.byContradiction (fun hh => c373 w1 w69 hh)
    have w71 : ¬b395 := fun hh => c440 hh w29
    have w72 : ¬b411 := fun hh => c490 w15 w0 hh
    have w73 : ¬b356 := fun hh => c315 hh w15
    have w74 : ¬b309 := fun hh => c160 hh w15
    have w75 : ¬b310 := fun hh => c166 h0 w74 hh
    have w76 : ¬b357 := fun hh => c320 h0 w73 hh
    have w77 : ¬b384 := fun hh => c406 h0 w16 hh
    have w78 : ¬b311 := fun hh => c168 hh w75
    have w79 : ¬b358 := fun hh => c322 w24 w76 hh
    have w80 : ¬b385 := fun hh => c408 hh w77
    have w81 : ¬b371 := fun hh => c364 hh w79 w51
    have w82 : ¬b396 := fun hh => c445 hh w80 w71
    have w83 : ¬b398 := fun hh => c450 w24 w82 hh
    have w84 : b496 := Classical.byContradiction (fun hh => c765 w10 w83 hh)
    have w85 : b495 := Classical.byContradiction (fun hh => c762 w84 w72 hh)
    have w86 : b494 := Classical.byContradiction (fun hh => c759 w85 w64 hh)
    have w87 : b493 := Classical.byContradiction (fun hh => c756 w86 w11 hh)
    have w88 : b492 := Classical.byContradiction (fun hh => c753 w87 w12 hh)
    have w89 : b468 := Classical.byContradiction (fun hh => c748 w24 hh w88)
    have w90 : b467 := Classical.byContradiction (fun hh => c675 w89 w66 hh)
    have w91 : b466 := Classical.byContradiction (fun hh => c672 w90 w19 hh)
    have w92 : b465 := Classical.byContradiction (fun hh => c668 w91 hh)
    have w93 : p147 := Classical.byContradiction (fun hh => c666 hh w55 w92)
    have w94 : p45 := Classical.byContradiction (fun hh => c1520 w93 hh)
    have w95 : ¬b320 := fun hh => c197 w94 w13 hh
    have w96 : ¬b532 := fun hh => c875 hh w94
    have w97 : ¬b321 := fun hh => c201 hh w95
    have w98 : ¬b533 := fun hh => c879 hh w96
    have w99 : ¬b322 := fun hh => c205 hh w78 w97
    have w100 : ¬b534 := fun hh => c882 hh w98
    have w101 : ¬b334 := fun hh => c241 w24 w99 hh
    have w102 : ¬b537 := fun hh => c891 w24 w100 hh
    have w103 : b372 := Classical.byContradiction (fun hh => c370 w70 w101 hh)
    have w104 : b596 := Classical.byContradiction (fun hh => c1086 w14 w102 hh)
    have w105 : b348 := Classical.byContradiction (fun hh => c367 w103 hh w81)
    have w106 : b595 := Classical.byContradiction (fun hh => c1083 w104 w69 hh)
    have w107 : b594 := Classical.byContradiction (fun hh => c1080 w106 w57 hh)
    have w108 : b561 := Classical.byContradiction (fun hh => c1077 w107 hh w43)
    have w109 : p37 := Classical.byContradiction (fun hh => c1678 hh w108 h1 w24)
    have w110 : b550 := Classical.byContradiction (fun hh => c970 w109 hh w108)
    have w111 : b337 := Classical.byContradiction (fun hh => c288 w109 hh w105)
    have w112 : b549 := Classical.byContradiction (fun hh => c935 w110 hh)
    have w113 : p63 := Classical.byContradiction (fun hh => c250 w111 hh)
    have w114 : b548 := Classical.byContradiction (fun hh => c932 w112 hh)
    have w115 : p193 := Classical.byContradiction (fun hh => c1523 w113 hh)
    exact c928 w114 w115
  have c1682 : ¬b559 → b635 → False := by
    intro h0 h1
    have w0 : ¬b402 := fun hh => c1627 hh
    have w1 : b374 := Classical.byContradiction (fun hh => c1661 hh)
    have w2 : ¬b544 := fun hh => c1637 hh
    have w3 : ¬b575 := fun hh => c1638 hh
    have w4 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w5 : ¬b623 := fun hh => c1629 hh
    have w6 : ¬p1 := fun hh => c1577 hh
    have w7 : ¬p204 := fun hh => c1486 hh
    have w8 : ¬b591 := fun hh => c1562 hh
    have w9 : ¬b634 := fun hh => c1645 hh
    have w10 : ¬b307 := fun hh => c1616 hh
    have w11 : ¬b355 := fun hh => c1636 hh
    have w12 : ¬b379 := fun hh => c1667 hh
    have w13 : b497 := Classical.byContradiction (fun hh => c1662 hh)
    have w14 : ¬b438 := fun hh => c1659 hh
    have w15 : ¬b441 := fun hh => c1623 hh
    have w16 : ¬b318 := fun hh => c1635 hh
    have w17 : b597 := Classical.byContradiction (fun hh => c1654 hh)
    have w18 : p7 := Classical.byContradiction (fun hh => c1208 hh w9 h1)
    have w19 : ¬b454 := fun hh => c627 hh w18
    have w20 : ¬b455 := fun hh => c1679 hh w19
    have w21 : ¬b456 := fun hh => c635 hh w20
    have w22 : ¬b586 := fun hh => c1052 hh w18
    have w23 : ¬b587 := fun hh => c1055 hh w22
    have w24 : ¬b588 := fun hh => c1058 hh w23
    have w25 : ¬b592 := fun hh => c1071 hh w24 w8
    have w26 : p4 := Classical.byContradiction (fun hh => c1457 w18 hh w6)
    have w27 : ¬b563 := fun hh => c977 w26 w7 hh
    have w28 : ¬b564 := fun hh => c981 hh w27
    have w29 : ¬b611 := fun hh => c1129 hh w26
    have w30 : b625 := Classical.byContradiction (fun hh => c1206 w18 hh h1)
    have w31 : ¬p18 := fun hh => c1490 hh w26 w4
    have w32 : ¬b605 := fun hh => c1110 hh w31
    have w33 : ¬b606 := fun hh => c1114 hh w32
    have w34 : b624 := Classical.byContradiction (fun hh => c1177 w30 w33 hh)
    have w35 : b613 := Classical.byContradiction (fun hh => c1174 w34 hh w5)
    have w36 : b612 := Classical.byContradiction (fun hh => c1137 w35 hh)
    have w37 : p86 := Classical.byContradiction (fun hh => c1135 hh w29 w36)
    have w38 : ¬b567 := fun hh => c990 w37 w28 hh
    have w39 : ¬b568 := fun hh => c994 hh w38
    have w40 : p89 := Classical.byContradiction (fun hh => c1521 w37 hh)
    have w41 : ¬b577 := fun hh => c1023 w40 w3 hh
    have w42 : ¬b578 := fun hh => c1027 hh w41
    have w43 : ¬b579 := fun hh => c1031 hh w39 w42
    have w44 : ¬b585 := fun hh => c1048 w18 w43 hh
    have w45 : ¬b593 := fun hh => c1074 hh w44 w25
    have w46 : ¬b359 := fun hh => c326 hh w26
    have w47 : ¬b360 := fun hh => c329 hh w46
    have w48 : ¬b361 := fun hh => c332 hh w47
    have w49 : ¬b363 := fun hh => c337 hh w40
    have w50 : ¬b364 := fun hh => c341 hh w49
    have w51 : ¬b365 := fun hh => c344 hh w50
    have w52 : ¬b369 := fun hh => c356 w18 w51 hh
    have w53 : ¬b370 := fun hh => c361 hh w48 w52
    have w54 : b609 := Classical.byContradiction (fun hh => c1133 w37 hh w36)
    have w55 : p87 := Classical.byContradiction (fun hh => c1123 w54 hh)
    have w56 : p155 := Classical.byContradiction (fun hh => c1479 hh w55)
    have w57 : ¬b464 := fun hh => c660 hh w56
    have w58 : ¬b546 := fun hh => c921 w37 w2 hh
    have w59 : ¬b547 := fun hh => c925 w18 w58 hh
    have w60 : ¬b418 := fun hh => c511 hh w31
    have w61 : ¬b412 := fun hh => c493 hh w26
    have w62 : ¬b413 := fun hh => c497 hh w61
    have w63 : ¬b414 := fun hh => c500 hh w62
    have w64 : ¬b415 := fun hh => c503 hh w63
    have w65 : ¬b419 := fun hh => c516 hh w64 w60
    have w66 : ¬b420 := fun hh => c518 hh w65
    have w67 : ¬b448 := fun hh => c608 hh w31
    have w68 : ¬b449 := fun hh => c612 hh w67
    have w69 : ¬b302 := fun hh => c139 hh w18
    have w70 : ¬b303 := fun hh => c142 hh w69
    have w71 : ¬b304 := fun hh => c145 hh w70
    have w72 : b373 := Classical.byContradiction (fun hh => c373 w1 w71 hh)
    have w73 : ¬b395 := fun hh => c440 hh w31
    have w74 : ¬b411 := fun hh => c490 w18 w0 hh
    have w75 : p41 := Classical.byContradiction (fun hh => c1681 hh h0 h1)
    have w76 : ¬b310 := fun hh => c164 w75 w10 hh
    have w77 : ¬b357 := fun hh => c318 w75 w11 hh
    have w78 : ¬b384 := fun hh => c404 w75 w12 hh
    have w79 : ¬b311 := fun hh => c168 hh w76
    have w80 : ¬b358 := fun hh => c322 w26 w77 hh
    have w81 : ¬b385 := fun hh => c408 hh w78
    have w82 : ¬b371 := fun hh => c364 hh w80 w53
    have w83 : ¬b396 := fun hh => c445 hh w81 w73
    have w84 : ¬b398 := fun hh => c450 w26 w83 hh
    have w85 : b496 := Classical.byContradiction (fun hh => c765 w13 w84 hh)
    have w86 : b495 := Classical.byContradiction (fun hh => c762 w85 w74 hh)
    have w87 : b494 := Classical.byContradiction (fun hh => c759 w86 w66 hh)
    have w88 : b493 := Classical.byContradiction (fun hh => c756 w87 w14 hh)
    have w89 : b492 := Classical.byContradiction (fun hh => c753 w88 w15 hh)
    have w90 : b468 := Classical.byContradiction (fun hh => c748 w26 hh w89)
    have w91 : b467 := Classical.byContradiction (fun hh => c675 w90 w68 hh)
    have w92 : b466 := Classical.byContradiction (fun hh => c672 w91 w21 hh)
    have w93 : b465 := Classical.byContradiction (fun hh => c668 w92 hh)
    have w94 : p147 := Classical.byContradiction (fun hh => c666 hh w57 w93)
    have w95 : p45 := Classical.byContradiction (fun hh => c1520 w94 hh)
    have w96 : ¬b320 := fun hh => c197 w95 w16 hh
    have w97 : ¬b532 := fun hh => c875 hh w95
    have w98 : ¬b321 := fun hh => c201 hh w96
    have w99 : ¬b533 := fun hh => c879 hh w97
    have w100 : ¬b322 := fun hh => c205 hh w79 w98
    have w101 : ¬b534 := fun hh => c882 hh w99
    have w102 : ¬b334 := fun hh => c241 w26 w100 hh
    have w103 : ¬b537 := fun hh => c891 w26 w101 hh
    have w104 : b372 := Classical.byContradiction (fun hh => c370 w72 w102 hh)
    have w105 : b596 := Classical.byContradiction (fun hh => c1086 w17 w103 hh)
    have w106 : b348 := Classical.byContradiction (fun hh => c367 w104 hh w82)
    have w107 : b595 := Classical.byContradiction (fun hh => c1083 w105 w71 hh)
    have w108 : b594 := Classical.byContradiction (fun hh => c1080 w107 w59 hh)
    have w109 : b561 := Classical.byContradiction (fun hh => c1077 w108 hh w45)
    have w110 : p37 := Classical.byContradiction (fun hh => c1678 hh w109 h0 w26)
    have w111 : b550 := Classical.byContradiction (fun hh => c970 w110 hh w109)
    have w112 : b337 := Classical.byContradiction (fun hh => c288 w110 hh w106)
    have w113 : b549 := Classical.byContradiction (fun hh => c935 w111 hh)
    have w114 : p63 := Classical.byContradiction (fun hh => c250 w112 hh)
    have w115 : b548 := Classical.byContradiction (fun hh => c932 w113 hh)
    have w116 : p193 := Classical.byContradiction (fun hh => c1523 w114 hh)
    exact c928 w115 w116
  have c1683 : p37 → b348 → b561 → False := by
    intro h0 h1 h2
    have w0 : b550 := Classical.byContradiction (fun hh => c970 h0 hh h2)
    have w1 : b337 := Classical.byContradiction (fun hh => c288 h0 hh h1)
    have w2 : b549 := Classical.byContradiction (fun hh => c935 w0 hh)
    have w3 : p63 := Classical.byContradiction (fun hh => c250 w1 hh)
    have w4 : b548 := Classical.byContradiction (fun hh => c932 w2 hh)
    have w5 : p193 := Classical.byContradiction (fun hh => c1523 w3 hh)
    exact c928 w4 w5
  have c1684 : b348 → b635 → False := by
    intro h0 h1
    have w0 : b597 := Classical.byContradiction (fun hh => c1654 hh)
    have w1 : ¬b544 := fun hh => c1637 hh
    have w2 : ¬b575 := fun hh => c1638 hh
    have w3 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w4 : ¬b623 := fun hh => c1629 hh
    have w5 : ¬p1 := fun hh => c1577 hh
    have w6 : ¬p204 := fun hh => c1486 hh
    have w7 : ¬b634 := fun hh => c1645 hh
    have w8 : ¬b591 := fun hh => c1562 hh
    have w9 : p7 := Classical.byContradiction (fun hh => c1208 hh w7 h1)
    have w10 : ¬b586 := fun hh => c1052 hh w9
    have w11 : ¬b587 := fun hh => c1055 hh w10
    have w12 : ¬b588 := fun hh => c1058 hh w11
    have w13 : ¬b592 := fun hh => c1071 hh w12 w8
    have w14 : p4 := Classical.byContradiction (fun hh => c1457 w9 hh w5)
    have w15 : ¬b563 := fun hh => c977 w14 w6 hh
    have w16 : ¬b564 := fun hh => c981 hh w15
    have w17 : ¬b611 := fun hh => c1129 hh w14
    have w18 : b625 := Classical.byContradiction (fun hh => c1206 w9 hh h1)
    have w19 : ¬p18 := fun hh => c1490 hh w14 w3
    have w20 : ¬b605 := fun hh => c1110 hh w19
    have w21 : ¬b606 := fun hh => c1114 hh w20
    have w22 : b624 := Classical.byContradiction (fun hh => c1177 w18 w21 hh)
    have w23 : b613 := Classical.byContradiction (fun hh => c1174 w22 hh w4)
    have w24 : b612 := Classical.byContradiction (fun hh => c1137 w23 hh)
    have w25 : p86 := Classical.byContradiction (fun hh => c1135 hh w17 w24)
    have w26 : ¬b567 := fun hh => c990 w25 w16 hh
    have w27 : ¬b568 := fun hh => c994 hh w26
    have w28 : p89 := Classical.byContradiction (fun hh => c1521 w25 hh)
    have w29 : ¬b577 := fun hh => c1023 w28 w2 hh
    have w30 : ¬b578 := fun hh => c1027 hh w29
    have w31 : ¬b579 := fun hh => c1031 hh w27 w30
    have w32 : ¬b585 := fun hh => c1048 w9 w31 hh
    have w33 : ¬b593 := fun hh => c1074 hh w32 w13
    have w34 : ¬b546 := fun hh => c921 w25 w1 hh
    have w35 : ¬b547 := fun hh => c925 w9 w34 hh
    have w36 : ¬b302 := fun hh => c139 hh w9
    have w37 : ¬b303 := fun hh => c142 hh w36
    have w38 : ¬b304 := fun hh => c145 hh w37
    have w39 : b559 := Classical.byContradiction (fun hh => c1682 hh h1)
    have w40 : b558 := Classical.byContradiction (fun hh => c964 w39 hh)
    have w41 : p40 := Classical.byContradiction (fun hh => c960 w40 hh)
    have w42 : ¬p36 := fun hh => c1474 hh w41
    have w43 : ¬b534 := fun hh => c881 hh w42
    have w44 : ¬b537 := fun hh => c891 w14 w43 hh
    have w45 : b596 := Classical.byContradiction (fun hh => c1086 w0 w44 hh)
    have w46 : b595 := Classical.byContradiction (fun hh => c1083 w45 w38 hh)
    have w47 : b594 := Classical.byContradiction (fun hh => c1080 w46 w35 hh)
    have w48 : b561 := Classical.byContradiction (fun hh => c1077 w47 hh w33)
    have w49 : p13 := Classical.byContradiction (fun hh => c963 w39 hh)
    have w50 : ¬p61 := fun hh => c1524 w49 hh w9 w3
    have w51 : ¬b341 := fun hh => c264 hh w50
    have w52 : ¬p37 := fun hh => c1683 hh h0 w48
    have w53 : ¬p72 := fun hh => c1522 w52 w14 hh
    have w54 : b347 := Classical.byContradiction (fun hh => c290 w52 hh h0)
    have w55 : ¬b345 := fun hh => c278 hh w53
    have w56 : b346 := Classical.byContradiction (fun hh => c286 w54 w51 hh)
    exact c282 w56 w55
  have c1685 : b357 → ¬b356 → False := by
    intro h0 h1
    have w0 : ¬b355 := fun hh => c1636 hh
    have w1 : ¬p41 := fun hh => c318 hh w0 h0
    exact c320 w1 h1 h0
  have c1686 : b635 → p7 → False := by
    intro h0 h1
    have w0 : ¬b307 := fun hh => c1616 hh
    have w1 : ¬b623 := fun hh => c1629 hh
    have w2 : b374 := Classical.byContradiction (fun hh => c1661 hh)
    have w3 : p2 := Classical.byContradiction (fun hh => c1590 hh)
    have w4 : ¬p1 := fun hh => c1577 hh
    have w5 : b625 := Classical.byContradiction (fun hh => c1206 h1 hh h0)
    have w6 : ¬b302 := fun hh => c139 hh h1
    have w7 : ¬b309 := fun hh => c160 hh h1
    have w8 : ¬b356 := fun hh => c315 hh h1
    have w9 : p4 := Classical.byContradiction (fun hh => c1457 h1 hh w4)
    have w10 : ¬b303 := fun hh => c142 hh w6
    have w11 : ¬b359 := fun hh => c326 hh w9
    have w12 : ¬b611 := fun hh => c1129 hh w9
    have w13 : ¬p18 := fun hh => c1490 hh w9 w3
    have w14 : ¬b304 := fun hh => c145 hh w10
    have w15 : ¬b360 := fun hh => c329 hh w11
    have w16 : ¬b605 := fun hh => c1110 hh w13
    have w17 : b373 := Classical.byContradiction (fun hh => c373 w2 w14 hh)
    have w18 : ¬b361 := fun hh => c332 hh w15
    have w19 : ¬b606 := fun hh => c1114 hh w16
    have w20 : b624 := Classical.byContradiction (fun hh => c1177 w5 w19 hh)
    have w21 : b613 := Classical.byContradiction (fun hh => c1174 w20 hh w1)
    have w22 : b612 := Classical.byContradiction (fun hh => c1137 w21 hh)
    have w23 : p86 := Classical.byContradiction (fun hh => c1135 hh w12 w22)
    have w24 : p89 := Classical.byContradiction (fun hh => c1521 w23 hh)
    have w25 : ¬b363 := fun hh => c337 hh w24
    have w26 : ¬b364 := fun hh => c341 hh w25
    have w27 : ¬b365 := fun hh => c344 hh w26
    have w28 : ¬b369 := fun hh => c356 h1 w27 hh
    have w29 : ¬b370 := fun hh => c361 hh w18 w28
    have w30 : b559 := Classical.byContradiction (fun hh => c1682 hh h0)
    have w31 : b558 := Classical.byContradiction (fun hh => c964 w30 hh)
    have w32 : p40 := Classical.byContradiction (fun hh => c960 w31 hh)
    have w33 : ¬p36 := fun hh => c1474 hh w32
    have w34 : ¬b321 := fun hh => c200 hh w33
    have w35 : ¬b348 := fun hh => c1684 hh h0
    have w36 : ¬b357 := fun hh => c1685 hh w8
    have w37 : ¬b358 := fun hh => c322 w9 w36 hh
    have w38 : ¬b371 := fun hh => c364 hh w37 w29
    have w39 : ¬b372 := fun hh => c367 hh w35 w38
    have w40 : b334 := Classical.byContradiction (fun hh => c370 w17 hh w39)
    have w41 : b322 := Classical.byContradiction (fun hh => c241 w9 hh w40)
    have w42 : b311 := Classical.byContradiction (fun hh => c205 w41 hh w34)
    have w43 : b310 := Classical.byContradiction (fun hh => c168 w42 hh)
    have w44 : ¬p41 := fun hh => c164 hh w0 w43
    exact c166 w44 w7 w43
  have c1687 : b635 → False := by
    intro h0
    have w0 : ¬b634 := fun hh => c1645 hh
    have w1 : p7 := Classical.byContradiction (fun hh => c1208 hh w0 h0)
    exact c1686 h0 w1
  have c1688 : ¬b706 → False := by
    intro h0
    have w0 : ¬b299 := fun hh => c1643 hh
    have w1 : b707 := Classical.byContradiction (fun hh => c1537 hh)
    exact c1435 w1 w0 h0
  have c1689 : False := by
    have w0 : ¬b635 := fun hh => c1687 hh
    have w1 : ¬b705 := fun hh => c1676 hh
    have w2 : b706 := Classical.byContradiction (fun hh => c1688 hh)
    exact c1432 w2 w0 w1
  exact c1689

end DirectQ4_30
#print axioms DirectQ4_30.u30_6
