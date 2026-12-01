import Mathlib

namespace ExactTwo

/-- The passive residuals satisfy `a≤b≤d`. -/
def C (x a b d : ℤ) : Prop :=
  d≤x ∨ (x+2≤d ∧ b<d ∧ b-a≤x ∧ (a+b≤x ∨ (x+a+b)%2=0))

/-- The active residuals satisfy `x≤y` and the passive residuals `a≤b`. -/
def S (x y a b : ℤ) : Prop :=
  (a=b ∧ y<a) ∨ (x=y ∧ b≤x) ∨
    (y+2≤b ∧ y-x≤a ∧ ((a+x+y)%2=0 ∨ x+y+2≤a))

def SI (x y a b : ℤ) : Prop := S (min x y) (max x y) (min a b) (max a b)

/-- Insert the first argument `p` in an ordered pair `a≤b`. -/
def CI (x p a b : ℤ) : Prop :=
  if p≤a then C x p a b else if p≤b then C x a p b else C x a b p

def Solo (x a b d : ℤ) : Prop := x<a ∧ x<b ∧ x<d

def toPassive (k active landing p q : ℤ) : Prop :=
  if 0<landing then SI active (landing-1) p q else Solo active k p q

def toActive (x y a b : ℤ) : Prop := 0<y ∧ CI (y-1) x a b

def CW (k x a b d : ℤ) : Prop :=
  toPassive k x a b d ∨ toPassive k x b a d ∨ toPassive k x d a b

def SW (k x y a b : ℤ) : Prop :=
  toActive x y a b ∨ toPassive k y a x b ∨ toPassive k y b x a ∨
  toActive y x a b ∨ toPassive k x a y b ∨ toPassive k x b y a

end ExactTwo
