import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert11_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 2,
.leaf 1,
.leaf 2,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 2]
theorem valid11_0 : ∀ n : Ix, checkTree 11 0 n kval tval (cert11_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 2,
.leaf 12]
theorem valid11_1 : ∀ n : Ix, checkTree 11 1 n kval tval (cert11_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0]
theorem valid11_2 : ∀ n : Ix, checkTree 11 2 n kval tval (cert11_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_3 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 5]
theorem valid11_3 : ∀ n : Ix, checkTree 11 3 n kval tval (cert11_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 5,
.leaf 3,
.leaf 12]
theorem valid11_4 : ∀ n : Ix, checkTree 11 4 n kval tval (cert11_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_5 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3]
theorem valid11_5 : ∀ n : Ix, checkTree 11 5 n kval tval (cert11_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_6 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 7]
theorem valid11_6 : ∀ n : Ix, checkTree 11 6 n kval tval (cert11_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 6]
theorem valid11_7 : ∀ n : Ix, checkTree 11 7 n kval tval (cert11_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 6]
theorem valid11_8 : ∀ n : Ix, checkTree 11 8 n kval tval (cert11_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_9 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 10]
theorem valid11_9 : ∀ n : Ix, checkTree 11 9 n kval tval (cert11_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9]
theorem valid11_10 : ∀ n : Ix, checkTree 11 10 n kval tval (cert11_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert11_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 7,
.leaf 6,
.leaf 6,
.leaf 10,
.leaf 9,
.leaf 12]
theorem valid11_11 : ∀ n : Ix, checkTree 11 11 n kval tval (cert11_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases11 (m n : Ix) (u v : ℕ) : Case 11 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 11 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 0 n kval tval _ (valid11_0 n) u v)
  · change Case 11 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 1 n kval tval _ (valid11_1 n) u v)
  · change Case 11 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 2 n kval tval _ (valid11_2 n) u v)
  · change Case 11 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 3 n kval tval _ (valid11_3 n) u v)
  · change Case 11 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 4 n kval tval _ (valid11_4 n) u v)
  · change Case 11 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 5 n kval tval _ (valid11_5 n) u v)
  · change Case 11 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 6 n kval tval _ (valid11_6 n) u v)
  · change Case 11 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 7 n kval tval _ (valid11_7 n) u v)
  · change Case 11 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 8 n kval tval _ (valid11_8 n) u v)
  · change Case 11 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 9 n kval tval _ (valid11_9 n) u v)
  · change Case 11 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 10 n kval tval _ (valid11_10 n) u v)
  · change Case 11 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 11 11 n kval tval _ (valid11_11 n) u v)
end PebbleH4
