import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap15_0 (k a b c : ℤ) : Prop := False
theorem oneCap15_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap15_0 k a b c ↔ row15 k a b c k := by
  unfold oneCap15_0 row15
  grind (splits := 256) only
def oneCap15_1 (k a b c : ℤ) : Prop := (if a + 2*b + c ≤ 3 then True else False)
theorem oneCap15_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap15_1 k a b c ↔ row15 k a b c (k-1) := by
  unfold oneCap15_1 row15
  grind (splits := 256) only
def twoCap15 (k a b : ℤ) : Prop := (b=k ∧ k=k ∧ a≤k) ∨ (k=k ∧ b=k ∧ a≤k) ∨ (k=k ∧ k=k ∧ b=0 ∧ a=0) ∨ (b=k ∧ k=k ∧ k=0 ∧ a=0)
theorem twoCap15_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap15 k a b ↔ row15 k a b k k := by
  unfold twoCap15 row15
  grind (splits := 256) only
def oneCap16_0 (k a b c : ℤ) : Prop := False
theorem oneCap16_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap16_0 k a b c ↔ row16 k a b c k := by
  unfold oneCap16_0 row16
  grind (splits := 256) only
def oneCap16_1 (k a b c : ℤ) : Prop := False
theorem oneCap16_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap16_1 k a b c ↔ row16 k a b c (k-1) := by
  unfold oneCap16_1 row16
  grind (splits := 256) only
def twoCap16 (k a b : ℤ) : Prop := False
theorem twoCap16_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap16 k a b ↔ row16 k a b k k := by
  unfold twoCap16 row16
  grind (splits := 256) only
def oneCap17_0 (k a b c : ℤ) : Prop := False
theorem oneCap17_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap17_0 k a b c ↔ row17 k a b c k := by
  unfold oneCap17_0 row17
  grind (splits := 256) only
def oneCap17_1 (k a b c : ℤ) : Prop := False
theorem oneCap17_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap17_1 k a b c ↔ row17 k a b c (k-1) := by
  unfold oneCap17_1 row17
  grind (splits := 256) only
def twoCap17 (k a b : ℤ) : Prop := False
theorem twoCap17_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap17 k a b ↔ row17 k a b k k := by
  unfold twoCap17 row17
  grind (splits := 256) only
def oneCap18_0 (k a b c : ℤ) : Prop := (if a - 2*b - c ≤ -5 then False else True)
theorem oneCap18_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap18_0 k a b c ↔ row18 k a b c k := by
  unfold oneCap18_0 row18
  grind (splits := 256) only
def oneCap18_1 (k a b c : ℤ) : Prop := False
theorem oneCap18_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap18_1 k a b c ↔ row18 k a b c (k-1) := by
  unfold oneCap18_1 row18
  grind (splits := 256) only
def twoCap18 (k a b : ℤ) : Prop := (b=k ∧ k=k ∧ a≤k) ∨ (k=k ∧ b=k ∧ a≤k) ∨ (k=k ∧ k=k ∧ b=0 ∧ a=0) ∨ (b=k ∧ k=k ∧ k=0 ∧ a=0)
theorem twoCap18_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap18 k a b ↔ row18 k a b k k := by
  unfold twoCap18 row18
  grind (splits := 256) only
def oneCap19_0 (k a b c : ℤ) : Prop := False
theorem oneCap19_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap19_0 k a b c ↔ row19 k a b c k := by
  unfold oneCap19_0 row19
  grind (splits := 256) only
def oneCap19_1 (k a b c : ℤ) : Prop := False
theorem oneCap19_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap19_1 k a b c ↔ row19 k a b c (k-1) := by
  unfold oneCap19_1 row19
  grind (splits := 256) only
def twoCap19 (k a b : ℤ) : Prop := False
theorem twoCap19_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap19 k a b ↔ row19 k a b k k := by
  unfold twoCap19 row19
  grind (splits := 256) only
end PebbleEndpoint
