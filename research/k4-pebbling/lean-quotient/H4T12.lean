import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert12_0 : Ix → Tree := ![
.leaf 12,
.leaf 2,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 1,
.leaf 1,
.leaf 12,
.leaf 2]
theorem valid12_0 : ∀ n : Ix, checkTree 12 0 n kval tval (cert12_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_1 : Ix → Tree := ![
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
theorem valid12_1 : ∀ n : Ix, checkTree 12 1 n kval tval (cert12_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_2 : Ix → Tree := ![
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
theorem valid12_2 : ∀ n : Ix, checkTree 12 2 n kval tval (cert12_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_3 : Ix → Tree := ![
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
.leaf 4,
.leaf 5]
theorem valid12_3 : ∀ n : Ix, checkTree 12 3 n kval tval (cert12_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_4 : Ix → Tree := ![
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
theorem valid12_4 : ∀ n : Ix, checkTree 12 4 n kval tval (cert12_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_5 : Ix → Tree := ![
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
theorem valid12_5 : ∀ n : Ix, checkTree 12 5 n kval tval (cert12_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_6 : Ix → Tree := ![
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
theorem valid12_6 : ∀ n : Ix, checkTree 12 6 n kval tval (cert12_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_7 : Ix → Tree := ![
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
theorem valid12_7 : ∀ n : Ix, checkTree 12 7 n kval tval (cert12_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_8 : Ix → Tree := ![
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
theorem valid12_8 : ∀ n : Ix, checkTree 12 8 n kval tval (cert12_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_9 : Ix → Tree := ![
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
theorem valid12_9 : ∀ n : Ix, checkTree 12 9 n kval tval (cert12_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_10 : Ix → Tree := ![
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
theorem valid12_10 : ∀ n : Ix, checkTree 12 10 n kval tval (cert12_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert12_11 : Ix → Tree := ![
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
theorem valid12_11 : ∀ n : Ix, checkTree 12 11 n kval tval (cert12_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases12 (m n : Ix) (u v : ℕ) : Case 12 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 12 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 0 n kval tval _ (valid12_0 n) u v)
  · change Case 12 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 1 n kval tval _ (valid12_1 n) u v)
  · change Case 12 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 2 n kval tval _ (valid12_2 n) u v)
  · change Case 12 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 3 n kval tval _ (valid12_3 n) u v)
  · change Case 12 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 4 n kval tval _ (valid12_4 n) u v)
  · change Case 12 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 5 n kval tval _ (valid12_5 n) u v)
  · change Case 12 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 6 n kval tval _ (valid12_6 n) u v)
  · change Case 12 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 7 n kval tval _ (valid12_7 n) u v)
  · change Case 12 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 8 n kval tval _ (valid12_8 n) u v)
  · change Case 12 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 9 n kval tval _ (valid12_9 n) u v)
  · change Case 12 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 10 n kval tval _ (valid12_10 n) u v)
  · change Case 12 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 12 11 n kval tval _ (valid12_11 n) u v)
end PebbleH4
