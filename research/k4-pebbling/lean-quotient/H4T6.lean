import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert6_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 6,
.leaf 9,
.leaf 1,
.leaf 2,
.leaf 7,
.leaf 12,
.leaf 1,
.leaf 6,
.leaf 12,
.leaf 2]
theorem valid6_0 : ∀ n : Ix, checkTree 6 0 n kval tval (cert6_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_1 : Ix → Tree := ![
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
theorem valid6_1 : ∀ n : Ix, checkTree 6 1 n kval tval (cert6_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_2 : Ix → Tree := ![
.leaf 6,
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
theorem valid6_2 : ∀ n : Ix, checkTree 6 2 n kval tval (cert6_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_3 : Ix → Tree := ![
.leaf 9,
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
theorem valid6_3 : ∀ n : Ix, checkTree 6 3 n kval tval (cert6_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 12]
theorem valid6_4 : ∀ n : Ix, checkTree 6 4 n kval tval (cert6_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_5 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid6_5 : ∀ n : Ix, checkTree 6 5 n kval tval (cert6_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_6 : Ix → Tree := ![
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
theorem valid6_6 : ∀ n : Ix, checkTree 6 6 n kval tval (cert6_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_7 : Ix → Tree := ![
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
theorem valid6_7 : ∀ n : Ix, checkTree 6 7 n kval tval (cert6_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_8 : Ix → Tree := ![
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
theorem valid6_8 : ∀ n : Ix, checkTree 6 8 n kval tval (cert6_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_9 : Ix → Tree := ![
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
theorem valid6_9 : ∀ n : Ix, checkTree 6 9 n kval tval (cert6_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_10 : Ix → Tree := ![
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
theorem valid6_10 : ∀ n : Ix, checkTree 6 10 n kval tval (cert6_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert6_11 : Ix → Tree := ![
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
theorem valid6_11 : ∀ n : Ix, checkTree 6 11 n kval tval (cert6_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases6 (m n : Ix) (u v : ℕ) : Case 6 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 6 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 0 n kval tval _ (valid6_0 n) u v)
  · change Case 6 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 1 n kval tval _ (valid6_1 n) u v)
  · change Case 6 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 2 n kval tval _ (valid6_2 n) u v)
  · change Case 6 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 3 n kval tval _ (valid6_3 n) u v)
  · change Case 6 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 4 n kval tval _ (valid6_4 n) u v)
  · change Case 6 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 5 n kval tval _ (valid6_5 n) u v)
  · change Case 6 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 6 n kval tval _ (valid6_6 n) u v)
  · change Case 6 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 7 n kval tval _ (valid6_7 n) u v)
  · change Case 6 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 8 n kval tval _ (valid6_8 n) u v)
  · change Case 6 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 9 n kval tval _ (valid6_9 n) u v)
  · change Case 6 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 10 n kval tval _ (valid6_10 n) u v)
  · change Case 6 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 6 11 n kval tval _ (valid6_11 n) u v)
end PebbleH4
