import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert13_0 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid13_0 : ∀ n : Ix, checkTree 13 0 n kval tval (cert13_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 9,
.leaf 7,
.leaf 12,
.leaf 9,
.leaf 10,
.leaf 12,
.leaf 12]
theorem valid13_1 : ∀ n : Ix, checkTree 13 1 n kval tval (cert13_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_2 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 4,
.leaf 9,
.leaf 0,
.leaf 7,
.leaf 12,
.leaf 0,
.leaf 10,
.leaf 12,
.leaf 0]
theorem valid13_2 : ∀ n : Ix, checkTree 13 2 n kval tval (cert13_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_3 : Ix → Tree := ![
.leaf 9,
.leaf 4,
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
theorem valid13_3 : ∀ n : Ix, checkTree 13 3 n kval tval (cert13_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 6,
.leaf 9,
.leaf 12,
.leaf 9,
.leaf 12]
theorem valid13_4 : ∀ n : Ix, checkTree 13 4 n kval tval (cert13_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_5 : Ix → Tree := ![
.leaf 1,
.leaf 9,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 3,
.leaf 12,
.leaf 9,
.leaf 3]
theorem valid13_5 : ∀ n : Ix, checkTree 13 5 n kval tval (cert13_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_6 : Ix → Tree := ![
.leaf 12,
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
theorem valid13_6 : ∀ n : Ix, checkTree 13 6 n kval tval (cert13_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid13_7 : ∀ n : Ix, checkTree 13 7 n kval tval (cert13_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_8 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 12,
.leaf 9,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 6]
theorem valid13_8 : ∀ n : Ix, checkTree 13 8 n kval tval (cert13_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_9 : Ix → Tree := ![
.leaf 12,
.leaf 10,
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
theorem valid13_9 : ∀ n : Ix, checkTree 13 9 n kval tval (cert13_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid13_10 : ∀ n : Ix, checkTree 13 10 n kval tval (cert13_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert13_11 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 0,
.leaf 12,
.leaf 12,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid13_11 : ∀ n : Ix, checkTree 13 11 n kval tval (cert13_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases13 (m n : Ix) (u v : ℕ) : Case 13 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 13 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 0 n kval tval _ (valid13_0 n) u v)
  · change Case 13 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 1 n kval tval _ (valid13_1 n) u v)
  · change Case 13 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 2 n kval tval _ (valid13_2 n) u v)
  · change Case 13 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 3 n kval tval _ (valid13_3 n) u v)
  · change Case 13 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 4 n kval tval _ (valid13_4 n) u v)
  · change Case 13 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 5 n kval tval _ (valid13_5 n) u v)
  · change Case 13 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 6 n kval tval _ (valid13_6 n) u v)
  · change Case 13 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 7 n kval tval _ (valid13_7 n) u v)
  · change Case 13 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 8 n kval tval _ (valid13_8 n) u v)
  · change Case 13 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 9 n kval tval _ (valid13_9 n) u v)
  · change Case 13 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 10 n kval tval _ (valid13_10 n) u v)
  · change Case 13 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 13 11 n kval tval _ (valid13_11 n) u v)
end PebbleH4
