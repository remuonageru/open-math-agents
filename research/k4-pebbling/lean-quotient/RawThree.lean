import Mathlib
namespace QRTrees
def row0003 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if 2*c - d ≤ -1 then (if k - d ≤ 1 then (if 2*a + b - c ≤ -1 then False else (if k - a - b - c ≤ -1 then False else ¬(a + b - c ≤ -2))) else False) else (if 2*k - a - b ≤ 0 then True else (if 2*c - d ≤ 1 then (if k - d ≤ 1 then (if a + b + c - d ≤ 0 then (if 2*a + b - c ≤ -1 then False else ¬(a + b + c - d ≤ -2)) else False) else False) else False))) else (if a + b + c - d ≤ 0 then False else ¬(k + 2*a - d ≤ 0)))
def row0012 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if a + b + c - d ≤ -2 then (if k - d ≤ 1 then ¬(k + a - d ≤ 0) else False) else False) else (if a + b + c - d ≤ 0 then (if k - d ≤ 1 then (if a + b - c ≤ -1 then ¬(k + 2*a - d ≤ 0) else False) else False) else (if k + 2*a - d ≤ 0 then False else (if k + b - c ≤ 2 then ¬(a - c + d ≤ 1) else ¬(2*k - a - b ≤ 1)))))
def row0021 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then ¬((a + b + c + d)%2=0) else False)
def row0030 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ 0 then (if (a + b + c + d)%2=0 then (k + b - d ≤ 1) else True) else True)
def row0102 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if 2*c - d ≤ -3 then (if k - a - d ≤ -1 then (if k - d ≤ 1 then (if a + b - c ≤ -2 then False else ¬(k - a - b - c ≤ 1)) else False) else (if k - b + c - d ≤ 2 then ¬(2*a + b - c ≤ 0) else False)) else (if 2*c - d ≤ -1 then (if k - a - b - c ≤ 3 then (if a + b + c - d ≤ -1 then ¬(k - 2*b ≤ 3) else False) else False) else False)) else (if a + b + c - d ≤ 0 then False else ¬(k + 2*a - d ≤ 0)))
def row0111 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if k + b - c ≤ 1 then ¬(k + b - c ≤ 0) else False) else (if a + b + c - d ≤ -2 then False else ¬(k + 2*a - d ≤ 0)))
def row0120 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then (if (a + b + c + d)%2=0 then False else ¬(k + 2*a - d ≤ 0)) else False)
def row0201 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then (if (a + b + c + d)%2=0 then False else (if k - a + b - c ≤ 1 then False else ¬(k + 2*a - c ≤ 0))) else False)
def row0210 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then (if (a + b + c + d)%2=0 then False else ¬(k + a - d ≤ 0)) else False)
def row0300 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if a - b - c + d ≤ 0 then (if k - a + b - c ≤ 0 then True else (k + 2*a - c ≤ 0)) else True) else True)
def row1002 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (if a + b + c - d ≤ -2 then (if k + 2*a - d ≤ 1 then (2*a - b + c ≤ 0) else (if k + b - c - d ≤ -2 then (if k - d ≤ 1 then ¬(a + b - c ≤ -2) else True) else True)) else False) else (if k + 2*a - d ≤ 0 then False else (if a + b + c - d ≤ -1 then ¬(k - d ≤ 1) else ¬(2*k - a - b ≤ 2))))
def row1011 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then False else (if a + b + c - d ≤ -2 then False else (if k + 2*a - d ≤ 0 then False else ¬(k + b - c ≤ 2))))
def row1020 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then ¬((a + b + c + d)%2=0) else False)
def row1101 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then False else (if a + b + c - d ≤ -2 then False else ¬(k + a - d ≤ 0)))
def row1110 (k a b c d : ℤ) : Prop := (if (a + b + c + d)%2=0 then (a + b + c - d ≤ -4) else ¬(k + 2*b - c ≤ 1))
def row1200 (k a b c d : ℤ) : Prop := (if a - b - c + d ≤ -1 then (if (a + b + c + d)%2=0 then False else (if k - a + b - c ≤ 1 then False else ¬(k + 2*a - c ≤ 0))) else False)
def row2001 (k a b c d : ℤ) : Prop := False
def row2010 (k a b c d : ℤ) : Prop := False
def row2100 (k a b c d : ℤ) : Prop := False
def row3000 (k a b c d : ℤ) : Prop := True
def threeRaw (code : ℕ) (k a b c d : ℤ) : Prop :=
  match code with
  | 3 => row0003 k a b c d
  | 6 => row0012 k a b c d
  | 9 => row0021 k a b c d
  | 12 => row0030 k a b c d
  | 18 => row0102 k a b c d
  | 21 => row0111 k a b c d
  | 24 => row0120 k a b c d
  | 33 => row0201 k a b c d
  | 36 => row0210 k a b c d
  | 48 => row0300 k a b c d
  | 66 => row1002 k a b c d
  | 69 => row1011 k a b c d
  | 72 => row1020 k a b c d
  | 81 => row1101 k a b c d
  | 84 => row1110 k a b c d
  | 96 => row1200 k a b c d
  | 129 => row2001 k a b c d
  | 132 => row2010 k a b c d
  | 144 => row2100 k a b c d
  | 192 => row3000 k a b c d
  | _ => False
end QRTrees
