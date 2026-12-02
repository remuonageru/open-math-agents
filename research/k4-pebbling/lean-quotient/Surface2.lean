import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap10_0 (k a b c : ℤ) : Prop := False
theorem oneCap10_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap10_0 k a b c ↔ row10 k a b c k := by
  unfold oneCap10_0 row10
  grind (splits := 256) only
def oneCap10_1 (k a b c : ℤ) : Prop := False
theorem oneCap10_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap10_1 k a b c ↔ row10 k a b c (k-1) := by
  unfold oneCap10_1 row10
  grind (splits := 256) only
def twoCap10 (k a b : ℤ) : Prop := False
theorem twoCap10_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap10 k a b ↔ row10 k a b k k := by
  unfold twoCap10 row10
  grind (splits := 256) only
def oneCap11_0 (k a b c : ℤ) : Prop := (a=k ∧ b=c) ∨ (if a - b + c ≤ 2 then (if 2*a - b - 2*c ≤ -2 then True else False) else False)
theorem oneCap11_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap11_0 k a b c ↔ row11 k a b c k := by
  unfold oneCap11_0 row11
  grind (splits := 256) only
def oneCap11_1 (k a b c : ℤ) : Prop := (a=(k-1) ∧ b=c) ∨ (if a - 2*b + 2*c ≤ 1 then (if 2*k - a - b - c ≤ 4 then False else True) else False)
theorem oneCap11_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap11_1 k a b c ↔ row11 k a b c (k-1) := by
  unfold oneCap11_1 row11
  grind (splits := 256) only
def twoCap11 (k a b : ℤ) : Prop := (a=k ∧ b=k)
theorem twoCap11_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap11 k a b ↔ row11 k a b k k := by
  unfold twoCap11 row11
  grind (splits := 256) only
def oneCap12_0 (k a b c : ℤ) : Prop := False
theorem oneCap12_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap12_0 k a b c ↔ row12 k a b c k := by
  unfold oneCap12_0 row12
  grind (splits := 256) only
def oneCap12_1 (k a b c : ℤ) : Prop := False
theorem oneCap12_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap12_1 k a b c ↔ row12 k a b c (k-1) := by
  unfold oneCap12_1 row12
  grind (splits := 256) only
def twoCap12 (k a b : ℤ) : Prop := (k=k ∧ b=k ∧ a=0 ∧ k=0) ∨ (a=k ∧ b=k ∧ k=0 ∧ k=0) ∨ (a=k ∧ k=k ∧ k≤b) ∨ (k=k ∧ a=k ∧ k≤b)
theorem twoCap12_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap12 k a b ↔ row12 k a b k k := by
  unfold twoCap12 row12
  grind (splits := 256) only
def oneCap13_0 (k a b c : ℤ) : Prop := False
theorem oneCap13_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap13_0 k a b c ↔ row13 k a b c k := by
  unfold oneCap13_0 row13
  grind (splits := 256) only
def oneCap13_1 (k a b c : ℤ) : Prop := False
theorem oneCap13_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap13_1 k a b c ↔ row13 k a b c (k-1) := by
  unfold oneCap13_1 row13
  grind (splits := 256) only
def twoCap13 (k a b : ℤ) : Prop := (k=k ∧ b=k ∧ a=0 ∧ k=0) ∨ (a=k ∧ k=k ∧ k≤b) ∨ (k=k ∧ a=k ∧ k≤b) ∨ (a=k ∧ b=k ∧ k=0 ∧ k=0)
theorem twoCap13_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap13 k a b ↔ row13 k a b k k := by
  unfold twoCap13 row13
  grind (splits := 256) only
def oneCap14_0 (k a b c : ℤ) : Prop := False
theorem oneCap14_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap14_0 k a b c ↔ row14 k a b c k := by
  unfold oneCap14_0 row14
  grind (splits := 256) only
def oneCap14_1 (k a b c : ℤ) : Prop := False
theorem oneCap14_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap14_1 k a b c ↔ row14 k a b c (k-1) := by
  unfold oneCap14_1 row14
  grind (splits := 256) only
def twoCap14 (k a b : ℤ) : Prop := (k=k ∧ b=k ∧ a=k ∧ (a=0 ∨ a=1)) ∨ (k=k ∧ b=k ∧ k=a ∧ (k=0 ∨ k=1)) ∨ (a=k ∧ b=k ∧ k=k ∧ (k=0 ∨ k=1))
theorem twoCap14_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap14 k a b ↔ row14 k a b k k := by
  unfold twoCap14 row14
  grind (splits := 256) only
end PebbleEndpoint
