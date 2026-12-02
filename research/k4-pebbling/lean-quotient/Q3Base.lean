import H4Core
import TwoRules

namespace PebbleThreeCert
open PebbleH4

def delta (q : Fin 28) : ℤ :=
  match q.val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | _ => 0

def rowRule (q : Fin 28) (k a b c : ℤ) : Prop :=
  match q.val with
  | 0 => True
  | 1 => (¬ (((-b) + c) ≤ 0))
  | 2 => True
  | 3 => (¬ (((-b) + c) ≤ 0))
  | 4 => ((((-k) + a) - b) ≤ (-2))
  | 5 => (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 6 => (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 7 => (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 8 => ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 9 => ((((-k) + a) - c) ≤ (-2))
  | 10 => ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2)))))
  | 11 => ((((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2))) ∨ ((¬ ((((-2) * b) - c) ≤ (-2))) ∧ (¬ (((-a) - (2 * b)) ≤ (-2)))))
  | 12 => (((((-2) * b) - c) ≤ (-2)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 13 => ((¬ (((-b) + c) ≤ 0)) ∧ ((((-k) + a) - b) ≤ (-2)))
  | 14 => (¬ (((-b) + c) ≤ 0))
  | 15 => (¬ (((-b) + c) ≤ 0))
  | 16 => ((¬ (((k - a) + c) ≤ 2)) ∨ ((((-k) + a) + c) ≤ (-1)))
  | 17 => ((((-k) - b) + c) ≤ (-2))
  | 18 => (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1))))
  | 19 => True
  | 20 => (((((-k) + a) - b) ≤ (-1)) ∧ ((((-k) + a) ≤ (-1)) ∨ (¬ (((-b) + c) ≤ 1))))
  | 21 => ((((-k) + a) - b) ≤ (-1))
  | 22 => (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2)))
  | 23 => (((((-k) + a) - b) ≤ (-1)) ∧ (((-k) + b) ≤ (-2)))
  | 24 => ((((-k) + a) - b) ≤ (-1))
  | 25 => ((((-k) + a) - b) ≤ (-1))
  | 26 => (((((-k) + a) - b) ≤ (-1)) ∧ (¬ (((k - a) + c) ≤ 2)))
  | _ => (((((-k) + a) - b) ≤ (-1)) ∧ ((¬ (((k - a) + c) ≤ 2)) ∧ (((-k) + b) ≤ (-2))))

def layout (q : Fin 28) (k a b c : ℤ) : Board ℤ :=
  match q.val with
  | 0 => ![a,(1 + a),b,(3 + (3 * k) + c)]
  | 1 => ![a,(1 + a),(1 + k + b),(2 + (2 * k) + c)]
  | 2 => ![a,(1 + a),(3 + (3 * k) + b),c]
  | 3 => ![a,(2 + k + a),b,(2 + (2 * k) + c)]
  | 4 => ![a,(2 + k + a),(1 + k + b),(1 + k + c)]
  | 5 => ![a,(3 + (2 * k) + a),b,(1 + k + c)]
  | 6 => ![a,(3 + (2 * k) + a),(1 + k + b),c]
  | 7 => ![a,(4 + (3 * k) + a),b,c]
  | 8 => ![(1 + k + a),(1 + a),b,(2 + (2 * k) + c)]
  | 9 => ![(1 + k + a),(1 + a),(1 + k + b),(1 + k + c)]
  | 10 => ![(1 + k + a),(2 + k + a),b,(1 + k + c)]
  | 11 => ![(1 + k + a),(2 + k + a),(1 + k + b),c]
  | 12 => ![(1 + k + a),(3 + (2 * k) + a),b,c]
  | 13 => ![(2 + (2 * k) + a),(1 + a),b,(1 + k + c)]
  | 14 => ![(2 + (2 * k) + a),(1 + a),(1 + k + b),c]
  | 15 => ![(2 + (2 * k) + a),(2 + k + a),b,c]
  | 16 => ![(3 + (3 * k) + a),(1 + a),b,c]
  | 17 => ![a,a,b,(3 + (3 * k) + c)]
  | 18 => ![a,a,(1 + k + b),(2 + (2 * k) + c)]
  | 19 => ![a,a,(3 + (3 * k) + b),c]
  | 20 => ![a,(1 + k + a),b,(2 + (2 * k) + c)]
  | 21 => ![a,(1 + k + a),(1 + k + b),(1 + k + c)]
  | 22 => ![a,(2 + (2 * k) + a),b,(1 + k + c)]
  | 23 => ![a,(2 + (2 * k) + a),(1 + k + b),c]
  | 24 => ![a,(3 + (3 * k) + a),b,c]
  | 25 => ![(1 + k + a),(1 + k + a),b,(1 + k + c)]
  | 26 => ![(1 + k + a),(1 + k + a),(1 + k + b),c]
  | _ => ![(1 + k + a),(2 + (2 * k) + a),b,c]

def Domain (row : Fin 28) (k a b c : ℤ) : Prop :=
  0≤b ∧ b≤c ∧ c≤a ∧ a+delta row≤k ∧ (delta row+b+c)%2=1 ∧ rowRule row k a b c

def Bounds (k x a b c : ℤ) : Prop :=
  0≤x ∧ x≤k ∧ 0≤a ∧ a≤k ∧ 0≤b ∧ b≤k ∧ 0≤c ∧ c≤k

inductive Landing (k : ℤ) (z : Board ℤ) : Prop where
  | row (q : Fin 28) (a b c : ℤ) (h : Domain q k a b c) (e : Reordered z (layout q k a b c))
  | one (x a b c : ℤ) (h : Bounds k x a b c ∧ x<a ∧ x<b ∧ x<c) (e : Reordered z ![k+1+x,a,b,c])
  | twoCol (x a b c : ℤ) (h : Bounds k x a b c ∧ a≤b ∧ b≤c ∧ ExactTwo.C x a b c)
      (e : Reordered z ![2*(k+1)+x,a,b,c])
  | twoSplit (x y a b : ℤ) (h : Bounds k x y a b ∧ x≤y ∧ a≤b ∧ ExactTwo.S x y a b)
      (e : Reordered z ![k+1+x,k+1+y,a,b])
  | threeMin (x a b c : ℤ) (h : Bounds k x a b c ∧ x<a ∧ x<b ∧ x<c) (e : Reordered z ![3*(k+1)+x,a,b,c])

def Reply (k : ℤ) (z : Board ℤ) (i j : Fin 4) : Prop :=
  ∃ u v : Fin 4, u≠v ∧ k+1 ≤ zmove k z i j u ∧ Landing k (zmove k (zmove k z i j) u v)

def RowClosed (q : Fin 28) : Prop :=
  ∀ (k a b c : ℤ), 5≤k → k%2=1 → Domain q k a b c →
  ∀ i j : Fin 4, i≠j → k+1≤layout q k a b c i → Reply k (layout q k a b c) i j

end PebbleThreeCert
