import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert1_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_0 : ∀ n : Ix, checkTree 1 0 n kval tval (cert1_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 2,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_1 : ∀ n : Ix, checkTree 1 1 n kval tval (cert1_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_2 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 7,
.leaf 12,
.leaf 0,
.leaf 10,
.leaf 12,
.leaf 12]
theorem valid1_2 : ∀ n : Ix, checkTree 1 2 n kval tval (cert1_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_3 : Ix → Tree := ![
.leaf 9,
.leaf 12,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_3 : ∀ n : Ix, checkTree 1 3 n kval tval (cert1_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_4 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 5,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_4 : ∀ n : Ix, checkTree 1 4 n kval tval (cert1_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_5 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 3,
.leaf 12,
.leaf 9,
.leaf 12]
theorem valid1_5 : ∀ n : Ix, checkTree 1 5 n kval tval (cert1_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_6 : Ix → Tree := ![
.leaf 12,
.leaf 11,
.leaf 7,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_6 : ∀ n : Ix, checkTree 1 6 n kval tval (cert1_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_7 : ∀ n : Ix, checkTree 1 7 n kval tval (cert1_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_8 : Ix → Tree := ![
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
theorem valid1_8 : ∀ n : Ix, checkTree 1 8 n kval tval (cert1_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_9 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 10,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_9 : ∀ n : Ix, checkTree 1 9 n kval tval (cert1_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_10 : ∀ n : Ix, checkTree 1 10 n kval tval (cert1_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert1_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 13,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid1_11 : ∀ n : Ix, checkTree 1 11 n kval tval (cert1_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases1 (m n : Ix) (u v : ℕ) : Case 1 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 1 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 0 n kval tval _ (valid1_0 n) u v)
  · change Case 1 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 1 n kval tval _ (valid1_1 n) u v)
  · change Case 1 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 2 n kval tval _ (valid1_2 n) u v)
  · change Case 1 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 3 n kval tval _ (valid1_3 n) u v)
  · change Case 1 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 4 n kval tval _ (valid1_4 n) u v)
  · change Case 1 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 5 n kval tval _ (valid1_5 n) u v)
  · change Case 1 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 6 n kval tval _ (valid1_6 n) u v)
  · change Case 1 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 7 n kval tval _ (valid1_7 n) u v)
  · change Case 1 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 8 n kval tval _ (valid1_8 n) u v)
  · change Case 1 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 9 n kval tval _ (valid1_9 n) u v)
  · change Case 1 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 10 n kval tval _ (valid1_10 n) u v)
  · change Case 1 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 1 11 n kval tval _ (valid1_11 n) u v)
end PebbleH4
