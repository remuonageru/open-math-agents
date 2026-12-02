import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap0_0 (k a b c : ℤ) : Prop := (if a + 2*b ≤ 1 then (if a + b + 2*c ≤ 2 then False else True) else (if k + b - c ≤ 1 then True else False))
theorem oneCap0_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap0_0 k a b c ↔ row0 k a b c k := by
  unfold oneCap0_0 row0
  grind (splits := 256) only
def oneCap0_1 (k a b c : ℤ) : Prop := False
theorem oneCap0_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap0_1 k a b c ↔ row0 k a b c (k-1) := by
  unfold oneCap0_1 row0
  grind (splits := 256) only
def twoCap0 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ a=b ∧ (a=0 ∨ a=1)) ∨ (b=k ∧ k=k ∧ a=k ∧ (a=0 ∨ a=1)) ∨ (k=k ∧ k=k ∧ b=a ∧ (b=0 ∨ b=1)) ∨ (a=k ∧ k=k ∧ b=k ∧ (b=0 ∨ b=1)) ∨ (b=k ∧ k=k ∧ k=a ∧ (k=0 ∨ k=1)) ∨ (a=k ∧ k=k ∧ k=b ∧ (k=0 ∨ k=1))
theorem twoCap0_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap0 k a b ↔ row0 k a b k k := by
  unfold twoCap0 row0
  grind (splits := 256) only
def oneCap1_0 (k a b c : ℤ) : Prop := False
theorem oneCap1_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap1_0 k a b c ↔ row1 k a b c k := by
  unfold oneCap1_0 row1
  grind (splits := 256) only
def oneCap1_1 (k a b c : ℤ) : Prop := False
theorem oneCap1_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap1_1 k a b c ↔ row1 k a b c (k-1) := by
  unfold oneCap1_1 row1
  grind (splits := 256) only
def twoCap1 (k a b : ℤ) : Prop := (b=k ∧ k=k ∧ a=0 ∧ k=0) ∨ (a=k ∧ k=k ∧ b=0 ∧ k=0) ∨ (a=k ∧ b=k ∧ k≤k) ∨ (b=k ∧ a=k ∧ k≤k)
theorem twoCap1_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap1 k a b ↔ row1 k a b k k := by
  unfold twoCap1 row1
  grind (splits := 256) only
def oneCap2_0 (k a b c : ℤ) : Prop := (a=b ∧ c=k) ∨ (if a - b ≤ -1 then False else (if 2*a - c ≤ -1 then True else False))
theorem oneCap2_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap2_0 k a b c ↔ row2 k a b c k := by
  unfold oneCap2_0 row2
  grind (splits := 256) only
def oneCap2_1 (k a b c : ℤ) : Prop := (a=b ∧ c=(k-1)) ∨ (if a - b ≤ -1 then (if a + b - c ≤ -2 then False else (if a + b - c ≤ 0 then True else False)) else (if 2*a - c ≤ 1 then True else False))
theorem oneCap2_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap2_1 k a b c ↔ row2 k a b c (k-1) := by
  unfold oneCap2_1 row2
  grind (splits := 256) only
def twoCap2 (k a b : ℤ) : Prop := (a=b ∧ k=k)
theorem twoCap2_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap2 k a b ↔ row2 k a b k k := by
  unfold twoCap2 row2
  grind (splits := 256) only
def oneCap3_0 (k a b c : ℤ) : Prop := False
theorem oneCap3_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap3_0 k a b c ↔ row3 k a b c k := by
  unfold oneCap3_0 row3
  grind (splits := 256) only
def oneCap3_1 (k a b c : ℤ) : Prop := False
theorem oneCap3_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap3_1 k a b c ↔ row3 k a b c (k-1) := by
  unfold oneCap3_1 row3
  grind (splits := 256) only
def twoCap3 (k a b : ℤ) : Prop := (b=k ∧ k=k ∧ a=0 ∧ k=0) ∨ (a=k ∧ k=k ∧ b=0 ∧ k=0) ∨ (a=k ∧ b=k ∧ k≤k) ∨ (b=k ∧ a=k ∧ k≤k)
theorem twoCap3_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap3 k a b ↔ row3 k a b k k := by
  unfold twoCap3 row3
  grind (splits := 256) only
def oneCap4_0 (k a b c : ℤ) : Prop := False
theorem oneCap4_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap4_0 k a b c ↔ row4 k a b c k := by
  unfold oneCap4_0 row4
  grind (splits := 256) only
def oneCap4_1 (k a b c : ℤ) : Prop := False
theorem oneCap4_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap4_1 k a b c ↔ row4 k a b c (k-1) := by
  unfold oneCap4_1 row4
  grind (splits := 256) only
def twoCap4 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ a=b ∧ (a=0 ∨ a=1)) ∨ (b=k ∧ k=k ∧ a=k ∧ (a=0 ∨ a=1)) ∨ (k=k ∧ k=k ∧ b=a ∧ (b=0 ∨ b=1)) ∨ (a=k ∧ k=k ∧ b=k ∧ (b=0 ∨ b=1)) ∨ (b=k ∧ k=k ∧ k=a ∧ (k=0 ∨ k=1)) ∨ (a=k ∧ k=k ∧ k=b ∧ (k=0 ∨ k=1))
theorem twoCap4_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap4 k a b ↔ row4 k a b k k := by
  unfold twoCap4 row4
  grind (splits := 256) only
end PebbleEndpoint
