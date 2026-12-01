import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert2_0 : Ix → Tree := ![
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
theorem valid2_0 : ∀ n : Ix, checkTree 2 0 n kval tval (cert2_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_1 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 11,
.leaf 7,
.leaf 12,
.leaf 10,
.leaf 10,
.leaf 12,
.leaf 12]
theorem valid2_1 : ∀ n : Ix, checkTree 2 1 n kval tval (cert2_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_2 : Ix → Tree := ![
.leaf 12,
.leaf 9,
.leaf 0,
.leaf 4,
.leaf 11,
.leaf 11,
.leaf 8,
.leaf 12,
.leaf 1,
.leaf 11,
.leaf 12,
.leaf 0]
theorem valid2_2 : ∀ n : Ix, checkTree 2 2 n kval tval (cert2_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_3 : Ix → Tree := ![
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
theorem valid2_3 : ∀ n : Ix, checkTree 2 3 n kval tval (cert2_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_4 : Ix → Tree := ![
.leaf 1,
.leaf 12,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 10,
.leaf 12,
.leaf 6,
.leaf 9,
.leaf 12,
.leaf 9,
.leaf 12]
theorem valid2_4 : ∀ n : Ix, checkTree 2 4 n kval tval (cert2_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_5 : Ix → Tree := ![
.leaf 1,
.leaf 11,
.leaf 11,
.leaf 12,
.leaf 10,
.leaf 3,
.leaf 12,
.leaf 8,
.leaf 4,
.leaf 12,
.leaf 11,
.leaf 3]
theorem valid2_5 : ∀ n : Ix, checkTree 2 5 n kval tval (cert2_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_6 : Ix → Tree := ![
.leaf 12,
.leaf 7,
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
theorem valid2_6 : ∀ n : Ix, checkTree 2 6 n kval tval (cert2_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_7 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 6,
.leaf 8,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid2_7 : ∀ n : Ix, checkTree 2 7 n kval tval (cert2_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_8 : Ix → Tree := ![
.leaf 12,
.leaf 10,
.leaf 1,
.leaf 12,
.leaf 9,
.leaf 4,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 12,
.leaf 12,
.leaf 6]
theorem valid2_8 : ∀ n : Ix, checkTree 2 8 n kval tval (cert2_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_9 : Ix → Tree := ![
.leaf 12,
.leaf 10,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid2_9 : ∀ n : Ix, checkTree 2 9 n kval tval (cert2_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_10 : Ix → Tree := ![
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 9,
.leaf 11,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12,
.leaf 12]
theorem valid2_10 : ∀ n : Ix, checkTree 2 10 n kval tval (cert2_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert2_11 : Ix → Tree := ![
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
theorem valid2_11 : ∀ n : Ix, checkTree 2 11 n kval tval (cert2_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases2 (m n : Ix) (u v : ℕ) : Case 2 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 2 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 0 n kval tval _ (valid2_0 n) u v)
  · change Case 2 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 1 n kval tval _ (valid2_1 n) u v)
  · change Case 2 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 2 n kval tval _ (valid2_2 n) u v)
  · change Case 2 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 3 n kval tval _ (valid2_3 n) u v)
  · change Case 2 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 4 n kval tval _ (valid2_4 n) u v)
  · change Case 2 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 5 n kval tval _ (valid2_5 n) u v)
  · change Case 2 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 6 n kval tval _ (valid2_6 n) u v)
  · change Case 2 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 7 n kval tval _ (valid2_7 n) u v)
  · change Case 2 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 8 n kval tval _ (valid2_8 n) u v)
  · change Case 2 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 9 n kval tval _ (valid2_9 n) u v)
  · change Case 2 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 10 n kval tval _ (valid2_10 n) u v)
  · change Case 2 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 2 11 n kval tval _ (valid2_11 n) u v)
end PebbleH4
