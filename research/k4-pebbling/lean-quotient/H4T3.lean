import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert3_0 : Ix → Tree := ![
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 4,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
theorem valid3_0 : ∀ n : Ix, checkTree 3 0 n kval tval (cert3_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_1 : Ix → Tree := ![
.leaf 6,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 0,
.leaf 0,
.leaf 7,
.leaf 0,
.leaf 0,
.leaf 6,
.leaf 2,
.leaf 13]
theorem valid3_1 : ∀ n : Ix, checkTree 3 1 n kval tval (cert3_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_2 : Ix → Tree := ![
.leaf 6,
.leaf 0,
.leaf 1,
.leaf 5,
.leaf 0,
.leaf 0,
.leaf 7,
.leaf 1,
.leaf 13,
.leaf 6,
.leaf 0,
.leaf 0]
theorem valid3_2 : ∀ n : Ix, checkTree 3 2 n kval tval (cert3_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_3 : Ix → Tree := ![
.leaf 4,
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
theorem valid3_3 : ∀ n : Ix, checkTree 3 3 n kval tval (cert3_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_4 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 5,
.leaf 3]
theorem valid3_4 : ∀ n : Ix, checkTree 3 4 n kval tval (cert3_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 6,
.leaf 12,
.leaf 4,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 4]
theorem valid3_5 : ∀ n : Ix, checkTree 3 5 n kval tval (cert3_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_6 : Ix → Tree := ![
.leaf 7,
.leaf 7,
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
theorem valid3_6 : ∀ n : Ix, checkTree 3 6 n kval tval (cert3_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_7 : Ix → Tree := ![
.leaf 12,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 8]
theorem valid3_7 : ∀ n : Ix, checkTree 3 7 n kval tval (cert3_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_8 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 5,
.leaf 3,
.leaf 12,
.leaf 11,
.leaf 6,
.leaf 12,
.leaf 6,
.leaf 7]
theorem valid3_8 : ∀ n : Ix, checkTree 3 8 n kval tval (cert3_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_9 : Ix → Tree := ![
.leaf 6,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid3_9 : ∀ n : Ix, checkTree 3 9 n kval tval (cert3_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_10 : Ix → Tree := ![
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
.leaf 8]
theorem valid3_10 : ∀ n : Ix, checkTree 3 10 n kval tval (cert3_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert3_11 : Ix → Tree := ![
.leaf 2,
.leaf 13,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 8,
.leaf 7,
.leaf 12,
.leaf 8,
.leaf 9]
theorem valid3_11 : ∀ n : Ix, checkTree 3 11 n kval tval (cert3_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases3 (m n : Ix) (u v : ℕ) : Case 3 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 3 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 0 n kval tval _ (valid3_0 n) u v)
  · change Case 3 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 1 n kval tval _ (valid3_1 n) u v)
  · change Case 3 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 2 n kval tval _ (valid3_2 n) u v)
  · change Case 3 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 3 n kval tval _ (valid3_3 n) u v)
  · change Case 3 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 4 n kval tval _ (valid3_4 n) u v)
  · change Case 3 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 5 n kval tval _ (valid3_5 n) u v)
  · change Case 3 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 6 n kval tval _ (valid3_6 n) u v)
  · change Case 3 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 7 n kval tval _ (valid3_7 n) u v)
  · change Case 3 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 8 n kval tval _ (valid3_8 n) u v)
  · change Case 3 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 9 n kval tval _ (valid3_9 n) u v)
  · change Case 3 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 10 n kval tval _ (valid3_10 n) u v)
  · change Case 3 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 3 11 n kval tval _ (valid3_11 n) u v)
end PebbleH4
