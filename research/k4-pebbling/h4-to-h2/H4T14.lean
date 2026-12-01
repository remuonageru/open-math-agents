import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert14_0 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 1,
.leaf 5,
.leaf 1,
.leaf 1,
.leaf 4,
.leaf 1,
.leaf 13,
.leaf 4,
.leaf 1,
.leaf 2]
theorem valid14_0 : ∀ n : Ix, checkTree 14 0 n kval tval (cert14_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_1 : Ix → Tree := ![
.leaf 2,
.leaf 2,
.leaf 0,
.leaf 4,
.leaf 0,
.leaf 13,
.leaf 3,
.leaf 0,
.leaf 0,
.leaf 3,
.leaf 2,
.leaf 0]
theorem valid14_1 : ∀ n : Ix, checkTree 14 1 n kval tval (cert14_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_2 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 4,
.leaf 13,
.leaf 0,
.leaf 3,
.leaf 13,
.leaf 0,
.leaf 3,
.leaf 0,
.leaf 0]
theorem valid14_2 : ∀ n : Ix, checkTree 14 2 n kval tval (cert14_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_3 : Ix → Tree := ![
.leaf 5,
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
theorem valid14_3 : ∀ n : Ix, checkTree 14 3 n kval tval (cert14_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_4 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid14_4 : ∀ n : Ix, checkTree 14 4 n kval tval (cert14_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_5 : Ix → Tree := ![
.leaf 1,
.leaf 13,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 3,
.leaf 4,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid14_5 : ∀ n : Ix, checkTree 14 5 n kval tval (cert14_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_6 : Ix → Tree := ![
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid14_6 : ∀ n : Ix, checkTree 14 6 n kval tval (cert14_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_7 : Ix → Tree := ![
.leaf 1,
.leaf 0,
.leaf 13,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 5,
.leaf 12,
.leaf 6,
.leaf 3]
theorem valid14_7 : ∀ n : Ix, checkTree 14 7 n kval tval (cert14_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_8 : Ix → Tree := ![
.leaf 13,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 5,
.leaf 4,
.leaf 12,
.leaf 4,
.leaf 5]
theorem valid14_8 : ∀ n : Ix, checkTree 14 8 n kval tval (cert14_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_9 : Ix → Tree := ![
.leaf 4,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid14_9 : ∀ n : Ix, checkTree 14 9 n kval tval (cert14_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_10 : Ix → Tree := ![
.leaf 1,
.leaf 2,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 6,
.leaf 4,
.leaf 12,
.leaf 6,
.leaf 3]
theorem valid14_10 : ∀ n : Ix, checkTree 14 10 n kval tval (cert14_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert14_11 : Ix → Tree := ![
.leaf 2,
.leaf 0,
.leaf 0,
.leaf 12,
.leaf 3,
.leaf 3,
.leaf 12,
.leaf 3,
.leaf 5,
.leaf 12,
.leaf 3,
.leaf 3]
theorem valid14_11 : ∀ n : Ix, checkTree 14 11 n kval tval (cert14_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases14 (m n : Ix) (u v : ℕ) : Case 14 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 14 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 0 n kval tval _ (valid14_0 n) u v)
  · change Case 14 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 1 n kval tval _ (valid14_1 n) u v)
  · change Case 14 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 2 n kval tval _ (valid14_2 n) u v)
  · change Case 14 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 3 n kval tval _ (valid14_3 n) u v)
  · change Case 14 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 4 n kval tval _ (valid14_4 n) u v)
  · change Case 14 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 5 n kval tval _ (valid14_5 n) u v)
  · change Case 14 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 6 n kval tval _ (valid14_6 n) u v)
  · change Case 14 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 7 n kval tval _ (valid14_7 n) u v)
  · change Case 14 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 8 n kval tval _ (valid14_8 n) u v)
  · change Case 14 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 9 n kval tval _ (valid14_9 n) u v)
  · change Case 14 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 10 n kval tval _ (valid14_10 n) u v)
  · change Case 14 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 14 11 n kval tval _ (valid14_11 n) u v)
end PebbleH4
