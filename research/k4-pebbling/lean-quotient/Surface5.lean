import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap25_0 (k a b c : ℤ) : Prop := (a=k ∧ b=c)
theorem oneCap25_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap25_0 k a b c ↔ row25 k a b c k := by
  unfold oneCap25_0 row25
  grind (splits := 256) only
def oneCap25_1 (k a b c : ℤ) : Prop := (a=(k-1) ∧ b=c)
theorem oneCap25_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap25_1 k a b c ↔ row25 k a b c (k-1) := by
  unfold oneCap25_1 row25
  grind (splits := 256) only
def twoCap25 (k a b : ℤ) : Prop := (a=k ∧ b=k)
theorem twoCap25_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap25 k a b ↔ row25 k a b k k := by
  unfold twoCap25 row25
  grind (splits := 256) only
def oneCap26_0 (k a b c : ℤ) : Prop := False
theorem oneCap26_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap26_0 k a b c ↔ row26 k a b c k := by
  unfold oneCap26_0 row26
  grind (splits := 256) only
def oneCap26_1 (k a b c : ℤ) : Prop := False
theorem oneCap26_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap26_1 k a b c ↔ row26 k a b c (k-1) := by
  unfold oneCap26_1 row26
  grind (splits := 256) only
def twoCap26 (k a b : ℤ) : Prop := False
theorem twoCap26_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap26 k a b ↔ row26 k a b k k := by
  unfold twoCap26 row26
  grind (splits := 256) only
def oneCap27_0 (k a b c : ℤ) : Prop := (a=c ∧ b=k)
theorem oneCap27_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap27_0 k a b c ↔ row27 k a b c k := by
  unfold oneCap27_0 row27
  grind (splits := 256) only
def oneCap27_1 (k a b c : ℤ) : Prop := (a=c ∧ b=(k-1))
theorem oneCap27_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap27_1 k a b c ↔ row27 k a b c (k-1) := by
  unfold oneCap27_1 row27
  grind (splits := 256) only
def twoCap27 (k a b : ℤ) : Prop := (a=k ∧ b=k)
theorem twoCap27_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap27 k a b ↔ row27 k a b k k := by
  unfold twoCap27 row27
  grind (splits := 256) only
def oneCap28_0 (k a b c : ℤ) : Prop := False
theorem oneCap28_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap28_0 k a b c ↔ row28 k a b c k := by
  unfold oneCap28_0 row28
  grind (splits := 256) only
def oneCap28_1 (k a b c : ℤ) : Prop := False
theorem oneCap28_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap28_1 k a b c ↔ row28 k a b c (k-1) := by
  unfold oneCap28_1 row28
  grind (splits := 256) only
def twoCap28 (k a b : ℤ) : Prop := False
theorem twoCap28_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap28 k a b ↔ row28 k a b k k := by
  unfold twoCap28 row28
  grind (splits := 256) only
def oneCap29_0 (k a b c : ℤ) : Prop := False
theorem oneCap29_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap29_0 k a b c ↔ row29 k a b c k := by
  unfold oneCap29_0 row29
  grind (splits := 256) only
def oneCap29_1 (k a b c : ℤ) : Prop := False
theorem oneCap29_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap29_1 k a b c ↔ row29 k a b c (k-1) := by
  unfold oneCap29_1 row29
  grind (splits := 256) only
def twoCap29 (k a b : ℤ) : Prop := False
theorem twoCap29_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap29 k a b ↔ row29 k a b k k := by
  unfold twoCap29 row29
  grind (splits := 256) only
end PebbleEndpoint
