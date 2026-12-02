import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap5_0 (k a b c : ℤ) : Prop := (if k + a + b - c ≤ 0 then True else False)
theorem oneCap5_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap5_0 k a b c ↔ row5 k a b c k := by
  unfold oneCap5_0 row5
  grind (splits := 256) only
def oneCap5_1 (k a b c : ℤ) : Prop := False
theorem oneCap5_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap5_1 k a b c ↔ row5 k a b c (k-1) := by
  unfold oneCap5_1 row5
  grind (splits := 256) only
def twoCap5 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ a=0 ∧ b=0) ∨ (a=k ∧ k=k ∧ b≤k) ∨ (k=k ∧ a=k ∧ b≤k) ∨ (a=k ∧ k=k ∧ k=0 ∧ b=0)
theorem twoCap5_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap5 k a b ↔ row5 k a b k k := by
  unfold twoCap5 row5
  grind (splits := 256) only
def oneCap6_0 (k a b c : ℤ) : Prop := False
theorem oneCap6_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap6_0 k a b c ↔ row6 k a b c k := by
  unfold oneCap6_0 row6
  grind (splits := 256) only
def oneCap6_1 (k a b c : ℤ) : Prop := (if a - 2*b - 2*c ≤ -3 then False else True)
theorem oneCap6_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap6_1 k a b c ↔ row6 k a b c (k-1) := by
  unfold oneCap6_1 row6
  grind (splits := 256) only
def twoCap6 (k a b : ℤ) : Prop := False
theorem twoCap6_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap6 k a b ↔ row6 k a b k k := by
  unfold twoCap6 row6
  grind (splits := 256) only
def oneCap7_0 (k a b c : ℤ) : Prop := False
theorem oneCap7_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap7_0 k a b c ↔ row7 k a b c k := by
  unfold oneCap7_0 row7
  grind (splits := 256) only
def oneCap7_1 (k a b c : ℤ) : Prop := False
theorem oneCap7_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap7_1 k a b c ↔ row7 k a b c (k-1) := by
  unfold oneCap7_1 row7
  grind (splits := 256) only
def twoCap7 (k a b : ℤ) : Prop := False
theorem twoCap7_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap7 k a b ↔ row7 k a b k k := by
  unfold twoCap7 row7
  grind (splits := 256) only
def oneCap8_0 (k a b c : ℤ) : Prop := False
theorem oneCap8_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap8_0 k a b c ↔ row8 k a b c k := by
  unfold oneCap8_0 row8
  grind (splits := 256) only
def oneCap8_1 (k a b c : ℤ) : Prop := False
theorem oneCap8_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap8_1 k a b c ↔ row8 k a b c (k-1) := by
  unfold oneCap8_1 row8
  grind (splits := 256) only
def twoCap8 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ a=0 ∧ b=0) ∨ (a=k ∧ k=k ∧ b≤k) ∨ (k=k ∧ a=k ∧ b≤k) ∨ (a=k ∧ k=k ∧ k=0 ∧ b=0)
theorem twoCap8_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap8 k a b ↔ row8 k a b k k := by
  unfold twoCap8 row8
  grind (splits := 256) only
def oneCap9_0 (k a b c : ℤ) : Prop := (a=c ∧ b=k)
theorem oneCap9_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap9_0 k a b c ↔ row9 k a b c k := by
  unfold oneCap9_0 row9
  grind (splits := 256) only
def oneCap9_1 (k a b c : ℤ) : Prop := (a=c ∧ b=(k-1))
theorem oneCap9_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap9_1 k a b c ↔ row9 k a b c (k-1) := by
  unfold oneCap9_1 row9
  grind (splits := 256) only
def twoCap9 (k a b : ℤ) : Prop := (a=k ∧ b=k)
theorem twoCap9_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap9 k a b ↔ row9 k a b k k := by
  unfold twoCap9 row9
  grind (splits := 256) only
end PebbleEndpoint
