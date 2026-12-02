import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap20_0 (k a b c : ℤ) : Prop := (a=b ∧ c=k) ∨ (a=c ∧ b=k) ∨ (a=k ∧ b=c) ∨ (if a - b ≤ -1 then False else (if 2*b - c ≤ -2 then True else False))
theorem oneCap20_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap20_0 k a b c ↔ row20 k a b c k := by
  unfold oneCap20_0 row20
  grind (splits := 256) only
def oneCap20_1 (k a b c : ℤ) : Prop := (a=b ∧ c=(k-1)) ∨ (a=c ∧ b=(k-1)) ∨ (a=(k-1) ∧ b=c) ∨ (if a - b ≤ -1 then False else (if 2*b - c ≤ -2 then True else False))
theorem oneCap20_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap20_1 k a b c ↔ row20 k a b c (k-1) := by
  unfold oneCap20_1 row20
  grind (splits := 256) only
def twoCap20 (k a b : ℤ) : Prop := (a=b ∧ k=k) ∨ (a=k ∧ b=k)
theorem twoCap20_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap20 k a b ↔ row20 k a b k k := by
  unfold twoCap20 row20
  grind (splits := 256) only
def oneCap21_0 (k a b c : ℤ) : Prop := False
theorem oneCap21_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap21_0 k a b c ↔ row21 k a b c k := by
  unfold oneCap21_0 row21
  grind (splits := 256) only
def oneCap21_1 (k a b c : ℤ) : Prop := False
theorem oneCap21_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap21_1 k a b c ↔ row21 k a b c (k-1) := by
  unfold oneCap21_1 row21
  grind (splits := 256) only
def twoCap21 (k a b : ℤ) : Prop := False
theorem twoCap21_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap21 k a b ↔ row21 k a b k k := by
  unfold twoCap21 row21
  grind (splits := 256) only
def oneCap22_0 (k a b c : ℤ) : Prop := False
theorem oneCap22_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap22_0 k a b c ↔ row22 k a b c k := by
  unfold oneCap22_0 row22
  grind (splits := 256) only
def oneCap22_1 (k a b c : ℤ) : Prop := False
theorem oneCap22_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap22_1 k a b c ↔ row22 k a b c (k-1) := by
  unfold oneCap22_1 row22
  grind (splits := 256) only
def twoCap22 (k a b : ℤ) : Prop := False
theorem twoCap22_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap22 k a b ↔ row22 k a b k k := by
  unfold twoCap22 row22
  grind (splits := 256) only
def oneCap23_0 (k a b c : ℤ) : Prop := False
theorem oneCap23_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap23_0 k a b c ↔ row23 k a b c k := by
  unfold oneCap23_0 row23
  grind (splits := 256) only
def oneCap23_1 (k a b c : ℤ) : Prop := False
theorem oneCap23_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap23_1 k a b c ↔ row23 k a b c (k-1) := by
  unfold oneCap23_1 row23
  grind (splits := 256) only
def twoCap23 (k a b : ℤ) : Prop := False
theorem twoCap23_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap23 k a b ↔ row23 k a b k k := by
  unfold twoCap23 row23
  grind (splits := 256) only
def oneCap24_0 (k a b c : ℤ) : Prop := (if a + b - c ≤ -3 then True else (if 2*a - b + c ≤ 4 then (if 2*a - b - c ≤ -3 then True else False) else False))
theorem oneCap24_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap24_0 k a b c ↔ row24 k a b c k := by
  unfold oneCap24_0 row24
  grind (splits := 256) only
def oneCap24_1 (k a b c : ℤ) : Prop := (if a + b - c ≤ -2 then True else False)
theorem oneCap24_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap24_1 k a b c ↔ row24 k a b c (k-1) := by
  unfold oneCap24_1 row24
  grind (splits := 256) only
def twoCap24 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ a≤b) ∨ (k=k ∧ b=k ∧ k=0 ∧ a=0)
theorem twoCap24_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap24 k a b ↔ row24 k a b k k := by
  unfold twoCap24 row24
  grind (splits := 256) only
end PebbleEndpoint
