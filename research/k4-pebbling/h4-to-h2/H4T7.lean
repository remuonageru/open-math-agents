import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert7_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 6,
.leaf 1,
.leaf 1,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
theorem valid7_0 : ∀ n : Ix, checkTree 7 0 n kval tval (cert7_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_1 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 4,
.leaf 12,
.leaf 0,
.leaf 9,
.leaf 0,
.leaf 0,
.leaf 11,
.leaf 2,
.leaf 12]
theorem valid7_1 : ∀ n : Ix, checkTree 7 1 n kval tval (cert7_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 5,
.leaf 0,
.leaf 0,
.leaf 8,
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 0,
.leaf 0]
theorem valid7_2 : ∀ n : Ix, checkTree 7 2 n kval tval (cert7_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_3 : Ix → Tree := ![
.leaf 6,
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
theorem valid7_3 : ∀ n : Ix, checkTree 7 3 n kval tval (cert7_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_4 : Ix → Tree := ![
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
.leaf 3,
.leaf 12]
theorem valid7_4 : ∀ n : Ix, checkTree 7 4 n kval tval (cert7_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_5 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid7_5 : ∀ n : Ix, checkTree 7 5 n kval tval (cert7_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_6 : Ix → Tree := ![
.leaf 7,
.leaf 9,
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
theorem valid7_6 : ∀ n : Ix, checkTree 7 6 n kval tval (cert7_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_7 : Ix → Tree := ![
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
.leaf 6]
theorem valid7_7 : ∀ n : Ix, checkTree 7 7 n kval tval (cert7_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_8 : Ix → Tree := ![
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
theorem valid7_8 : ∀ n : Ix, checkTree 7 8 n kval tval (cert7_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_9 : Ix → Tree := ![
.leaf 6,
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
theorem valid7_9 : ∀ n : Ix, checkTree 7 9 n kval tval (cert7_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_10 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 9]
theorem valid7_10 : ∀ n : Ix, checkTree 7 10 n kval tval (cert7_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert7_11 : Ix → Tree := ![
.leaf 2,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 9,
.leaf 12]
theorem valid7_11 : ∀ n : Ix, checkTree 7 11 n kval tval (cert7_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases7 (m n : Ix) (u v : ℕ) : Case 7 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 7 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 0 n kval tval _ (valid7_0 n) u v)
  · change Case 7 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 1 n kval tval _ (valid7_1 n) u v)
  · change Case 7 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 2 n kval tval _ (valid7_2 n) u v)
  · change Case 7 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 3 n kval tval _ (valid7_3 n) u v)
  · change Case 7 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 4 n kval tval _ (valid7_4 n) u v)
  · change Case 7 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 5 n kval tval _ (valid7_5 n) u v)
  · change Case 7 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 6 n kval tval _ (valid7_6 n) u v)
  · change Case 7 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 7 n kval tval _ (valid7_7 n) u v)
  · change Case 7 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 8 n kval tval _ (valid7_8 n) u v)
  · change Case 7 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 9 n kval tval _ (valid7_9 n) u v)
  · change Case 7 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 10 n kval tval _ (valid7_10 n) u v)
  · change Case 7 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 7 11 n kval tval _ (valid7_11 n) u v)
end PebbleH4
