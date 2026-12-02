import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert10_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 2,
.leaf 12,
.leaf 2]
theorem valid10_0 : ∀ n : Ix, checkTree 10 0 n kval tval (cert10_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 2,
.leaf 2,
.leaf 12]
theorem valid10_1 : ∀ n : Ix, checkTree 10 1 n kval tval (cert10_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 0,
.leaf 0]
theorem valid10_2 : ∀ n : Ix, checkTree 10 2 n kval tval (cert10_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_3 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 4,
.leaf 12,
.leaf 5,
.leaf 5]
theorem valid10_3 : ∀ n : Ix, checkTree 10 3 n kval tval (cert10_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_4 : Ix → Tree := ![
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
.leaf 5,
.leaf 12]
theorem valid10_4 : ∀ n : Ix, checkTree 10 4 n kval tval (cert10_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3,
.leaf 3]
theorem valid10_5 : ∀ n : Ix, checkTree 10 5 n kval tval (cert10_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_6 : Ix → Tree := ![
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
.leaf 8]
theorem valid10_6 : ∀ n : Ix, checkTree 10 6 n kval tval (cert10_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_7 : Ix → Tree := ![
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
.leaf 8]
theorem valid10_7 : ∀ n : Ix, checkTree 10 7 n kval tval (cert10_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_8 : Ix → Tree := ![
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
theorem valid10_8 : ∀ n : Ix, checkTree 10 8 n kval tval (cert10_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_9 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 13,
.leaf 13]
theorem valid10_9 : ∀ n : Ix, checkTree 10 9 n kval tval (cert10_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 5,
.leaf 5,
.leaf 3,
.leaf 8,
.leaf 12,
.leaf 6,
.leaf 13,
.leaf 12,
.leaf 13]
theorem valid10_10 : ∀ n : Ix, checkTree 10 10 n kval tval (cert10_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert10_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 8,
.leaf 8,
.leaf 6,
.leaf 13,
.leaf 13,
.leaf 12]
theorem valid10_11 : ∀ n : Ix, checkTree 10 11 n kval tval (cert10_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases10 (m n : Ix) (u v : ℕ) : Case 10 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 10 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 0 n kval tval _ (valid10_0 n) u v)
  · change Case 10 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 1 n kval tval _ (valid10_1 n) u v)
  · change Case 10 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 2 n kval tval _ (valid10_2 n) u v)
  · change Case 10 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 3 n kval tval _ (valid10_3 n) u v)
  · change Case 10 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 4 n kval tval _ (valid10_4 n) u v)
  · change Case 10 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 5 n kval tval _ (valid10_5 n) u v)
  · change Case 10 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 6 n kval tval _ (valid10_6 n) u v)
  · change Case 10 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 7 n kval tval _ (valid10_7 n) u v)
  · change Case 10 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 8 n kval tval _ (valid10_8 n) u v)
  · change Case 10 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 9 n kval tval _ (valid10_9 n) u v)
  · change Case 10 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 10 n kval tval _ (valid10_10 n) u v)
  · change Case 10 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 10 11 n kval tval _ (valid10_11 n) u v)
end PebbleH4
