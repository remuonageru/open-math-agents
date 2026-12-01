import Mathlib

namespace PebbleH4

abbrev Board (R : Type*) := Fin 4 → R

def zmove (k : ℤ) (z : Board ℤ) (i j : Fin 4) : Board ℤ :=
  fun v => z v + (if v=i then -(k+1) else if v=j then k else 0)

def sortedCases (k a b c d : ℤ) : Prop :=
  (a=b ∧ c=d) ∨
  (a=b ∧ a=c ∧ d=a+4*k+2 ∧ a≤k) ∨
  (a+b+c+d=7*k+1 ∧ (
    (a=0 ∧ b=0 ∧ c=k-2 ∧ d=6*k+3) ∨
    (a=0 ∧ b=0 ∧ c=k ∧ d=6*k+1) ∨
    (a=1 ∧ b=k ∧ c=3*k ∧ d=3*k) ∨
    (a+b=k-1 ∧ c=3*k+1 ∧ d=3*k+1) ∨
    (a=k-1 ∧ b=k ∧ k≤c ∧ c≤k+2) ∨
    (a=k ∧ b=k ∧ k≤c ∧ 2*c≤3*k-1))) ∨
  (a+b+c+d=7*k+3 ∧ ((a=0 ∧ b=0 ∧ c=k-1 ∧ d=6*k+4) ∨ (a=k ∧ b=k ∧ k≤c ∧ c≤k+2))) ∨
  (a+b+c+d=7*k+5 ∧ a=0 ∧ b=0 ∧ c=k ∧ d=6*k+5) ∨
  (a=0 ∧ b=2*k+1 ∧ c=2*k+1 ∧ d=4*k+2)

def Reordered {R : Type*} (z w : Board R) : Prop := ∃ e : Equiv.Perm (Fin 4), z = w ∘ e

def Allowed (k : ℤ) (z : Board ℤ) : Prop :=
  ∃ a b c d : ℤ, a≤b ∧ b≤c ∧ c≤d ∧ Reordered z ![a,b,c,d] ∧ sortedCases k a b c d

def ZSafe (k : ℤ) (z : Board ℤ) : Prop :=
  ∃ i j : Fin 4, i≠j ∧ k+1 ≤ z i ∧ ∀ u v : Fin 4, u≠v →
    k+1 ≤ zmove k z i j u → ¬Allowed k (zmove k (zmove k z i j) u v)

/-- The 15 nonpaired sparse templates of the proposed upper bound. Parameters
`k`, `t` and `one` are available over any additive commutative group. -/
def shape {R : Type*} [AddCommGroup R] (q : Fin 15) (k t one : R) : Board R :=
  match q.val with
  | 0 => ![t,t,t,t+4 • k+2 • one]
  | 1 => ![0,0,k-2 • one,6 • k+3 • one]
  | 2 => ![0,0,k,6 • k+one]
  | 3 => ![one,k,3 • k,3 • k]
  | 4 => ![t,k-one-t,3 • k+one,3 • k+one]
  | 5 => ![k-one,k,k,4 • k+2 • one]
  | 6 => ![k-one,k,k+one,4 • k+one]
  | 7 => ![k-one,k,k+2 • one,4 • k]
  | 8 => ![k,k,k+t,4 • k+one-t]
  | 9 => ![0,0,k-one,6 • k+4 • one]
  | 10 => ![k,k,k,4 • k+3 • one]
  | 11 => ![k,k,k+one,4 • k+2 • one]
  | 12 => ![k,k,k+2 • one,4 • k+one]
  | 13 => ![0,0,k,6 • k+5 • one]
  | _ => ![0,2 • k+one,2 • k+one,4 • k+2 • one]

def guard {R : Type*} [AddCommGroup R] (q : Fin 15) (k t one : R) : R :=
  match q.val with
  | 0 => k-t
  | 4 => k-one-t
  | 8 => k-one-2 • t
  | _ => 0

end PebbleH4
