import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert5_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 13,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 10,
.leaf 12,
.leaf 2]
theorem valid5_0 : ∀ n : Ix, checkTree 5 0 n kval tval (cert5_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0,
.leaf 11,
.leaf 2,
.leaf 12]
theorem valid5_1 : ∀ n : Ix, checkTree 5 1 n kval tval (cert5_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 5,
.leaf 0,
.leaf 1,
.leaf 8,
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0]
theorem valid5_2 : ∀ n : Ix, checkTree 5 2 n kval tval (cert5_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_3 : Ix → Tree := ![
.leaf 13,
.leaf 4,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid5_3 : ∀ n : Ix, checkTree 5 3 n kval tval (cert5_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 5,
.leaf 12]
theorem valid5_4 : ∀ n : Ix, checkTree 5 4 n kval tval (cert5_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid5_5 : ∀ n : Ix, checkTree 5 5 n kval tval (cert5_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_6 : Ix → Tree := ![
.leaf 7,
.leaf 13,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid5_6 : ∀ n : Ix, checkTree 5 6 n kval tval (cert5_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 8]
theorem valid5_7 : ∀ n : Ix, checkTree 5 7 n kval tval (cert5_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 6]
theorem valid5_8 : ∀ n : Ix, checkTree 5 8 n kval tval (cert5_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_9 : Ix → Tree := ![
.leaf 10,
.leaf 11,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid5_9 : ∀ n : Ix, checkTree 5 9 n kval tval (cert5_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 13]
theorem valid5_10 : ∀ n : Ix, checkTree 5 10 n kval tval (cert5_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert5_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 6,
.leaf 12,
.leaf 13,
.leaf 12]
theorem valid5_11 : ∀ n : Ix, checkTree 5 11 n kval tval (cert5_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases5 (m n : Ix) (u v : ℕ) : Case 5 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 5 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 0 n kval tval _ (valid5_0 n) u v)
  · change Case 5 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 1 n kval tval _ (valid5_1 n) u v)
  · change Case 5 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 2 n kval tval _ (valid5_2 n) u v)
  · change Case 5 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 3 n kval tval _ (valid5_3 n) u v)
  · change Case 5 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 4 n kval tval _ (valid5_4 n) u v)
  · change Case 5 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 5 n kval tval _ (valid5_5 n) u v)
  · change Case 5 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 6 n kval tval _ (valid5_6 n) u v)
  · change Case 5 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 7 n kval tval _ (valid5_7 n) u v)
  · change Case 5 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 8 n kval tval _ (valid5_8 n) u v)
  · change Case 5 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 9 n kval tval _ (valid5_9 n) u v)
  · change Case 5 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 10 n kval tval _ (valid5_10 n) u v)
  · change Case 5 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 5 11 n kval tval _ (valid5_11 n) u v)
end PebbleH4
