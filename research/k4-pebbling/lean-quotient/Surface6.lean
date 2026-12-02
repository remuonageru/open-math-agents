import Four
namespace PebbleEndpoint
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def oneCap30_0 (k a b c : ℤ) : Prop := (a=b ∧ c=k) ∨ (if a - b ≤ -1 then False else (if 2*a - c ≤ -2 then True else False))
theorem oneCap30_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap30_0 k a b c ↔ row30 k a b c k := by
  unfold oneCap30_0 row30
  grind (splits := 256) only
def oneCap30_1 (k a b c : ℤ) : Prop := (a=b ∧ c=(k-1)) ∨ (if a - b ≤ -1 then False else (if a + b - c ≤ -1 then True else False))
theorem oneCap30_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap30_1 k a b c ↔ row30 k a b c (k-1) := by
  unfold oneCap30_1 row30
  grind (splits := 256) only
def twoCap30 (k a b : ℤ) : Prop := (a=b ∧ k=k)
theorem twoCap30_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a ≤ b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap30 k a b ↔ row30 k a b k k := by
  unfold twoCap30 row30
  grind (splits := 256) only
def oneCap31_0 (k a b c : ℤ) : Prop := False
theorem oneCap31_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap31_0 k a b c ↔ row31 k a b c k := by
  unfold oneCap31_0 row31
  grind (splits := 256) only
def oneCap31_1 (k a b c : ℤ) : Prop := False
theorem oneCap31_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap31_1 k a b c ↔ row31 k a b c (k-1) := by
  unfold oneCap31_1 row31
  grind (splits := 256) only
def twoCap31 (k a b : ℤ) : Prop := (k=k ∧ a=k ∧ b=0 ∧ k=0) ∨ (b=k ∧ a=k ∧ k=0 ∧ k=0) ∨ (b=k ∧ k=k ∧ k≤a) ∨ (k=k ∧ b=k ∧ k≤a)
theorem twoCap31_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap31 k a b ↔ row31 k a b k k := by
  unfold twoCap31 row31
  grind (splits := 256) only
def oneCap32_0 (k a b c : ℤ) : Prop := False
theorem oneCap32_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap32_0 k a b c ↔ row32 k a b c k := by
  unfold oneCap32_0 row32
  grind (splits := 256) only
def oneCap32_1 (k a b c : ℤ) : Prop := False
theorem oneCap32_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c < (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap32_1 k a b c ↔ row32 k a b c (k-1) := by
  unfold oneCap32_1 row32
  grind (splits := 256) only
def twoCap32 (k a b : ℤ) : Prop := (k=k ∧ a=k ∧ b=0 ∧ k=0) ∨ (b=k ∧ k=k ∧ k≤a) ∨ (k=k ∧ b=k ∧ k≤a) ∨ (b=k ∧ a=k ∧ k=0 ∧ k=0)
theorem twoCap32_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k < k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap32 k a b ↔ row32 k a b k k := by
  unfold twoCap32 row32
  grind (splits := 256) only
def oneCap33_0 (k a b c : ℤ) : Prop := False
theorem oneCap33_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap33_0 k a b c ↔ row33 k a b c k := by
  unfold oneCap33_0 row33
  grind (splits := 256) only
def oneCap33_1 (k a b c : ℤ) : Prop := False
theorem oneCap33_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap33_1 k a b c ↔ row33 k a b c (k-1) := by
  unfold oneCap33_1 row33
  grind (splits := 256) only
def twoCap33 (k a b : ℤ) : Prop := (k=k ∧ k=k ∧ b≤a) ∨ (k=k ∧ a=k ∧ k=0 ∧ b=0)
theorem twoCap33_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b < k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap33 k a b ↔ row33 k a b k k := by
  unfold twoCap33 row33
  grind (splits := 256) only
def oneCap34_0 (k a b c : ℤ) : Prop := False
theorem oneCap34_0_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ k) (parity : (a+b+c+k)%2=0) (total : a+b+c+k ≤ 3*k-5) :
    oneCap34_0 k a b c ↔ row34 k a b c k := by
  unfold oneCap34_0 row34
  grind (splits := 256) only
def oneCap34_1 (k a b c : ℤ) : Prop := False
theorem oneCap34_1_iff (k a b c : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ c) (ord2 : c ≤ (k-1)) (parity : (a+b+c+(k-1))%2=0) (total : a+b+c+(k-1) ≤ 3*k-5) :
    oneCap34_1 k a b c ↔ row34 k a b c (k-1) := by
  unfold oneCap34_1 row34
  grind (splits := 256) only
def twoCap34 (k a b : ℤ) : Prop := (k=k ∧ a=k ∧ b=k ∧ (b=0 ∨ b=1)) ∨ (k=k ∧ a=k ∧ k=b ∧ (k=0 ∨ k=1)) ∨ (b=k ∧ a=k ∧ k=k ∧ (k=0 ∨ k=1))
theorem twoCap34_iff (k a b : ℤ) (hk : 9 ≤ k) (odd : k%2=1) (lo : 0 ≤ a) (ord0 : a < b) (ord1 : b ≤ k) (ord2 : k ≤ k) (parity : (a+b)%2=0) (total : a+b ≤ k-5) :
    twoCap34 k a b ↔ row34 k a b k k := by
  unfold twoCap34 row34
  grind (splits := 256) only
end PebbleEndpoint
