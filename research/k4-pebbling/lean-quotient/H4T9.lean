import H4Verify
namespace PebbleH4
set_option maxHeartbeats 100000000
set_option maxRecDepth 150000
def cert9_0 : Ix → Tree := ![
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
theorem valid9_0 : ∀ n : Ix, checkTree 9 0 n kval tval (cert9_0 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_1 : Ix → Tree := ![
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
theorem valid9_1 : ∀ n : Ix, checkTree 9 1 n kval tval (cert9_1 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_2 : Ix → Tree := ![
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
theorem valid9_2 : ∀ n : Ix, checkTree 9 2 n kval tval (cert9_2 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_3 : Ix → Tree := ![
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
theorem valid9_3 : ∀ n : Ix, checkTree 9 3 n kval tval (cert9_3 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_4 : Ix → Tree := ![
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
theorem valid9_4 : ∀ n : Ix, checkTree 9 4 n kval tval (cert9_4 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_5 : Ix → Tree := ![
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
theorem valid9_5 : ∀ n : Ix, checkTree 9 5 n kval tval (cert9_5 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_6 : Ix → Tree := ![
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
theorem valid9_6 : ∀ n : Ix, checkTree 9 6 n kval tval (cert9_6 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_7 : Ix → Tree := ![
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
theorem valid9_7 : ∀ n : Ix, checkTree 9 7 n kval tval (cert9_7 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_8 : Ix → Tree := ![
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
theorem valid9_8 : ∀ n : Ix, checkTree 9 8 n kval tval (cert9_8 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_9 : Ix → Tree := ![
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
theorem valid9_9 : ∀ n : Ix, checkTree 9 9 n kval tval (cert9_9 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_10 : Ix → Tree := ![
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
theorem valid9_10 : ∀ n : Ix, checkTree 9 10 n kval tval (cert9_10 n) = true := by
  intro n; fin_cases n <;> decide +kernel
def cert9_11 : Ix → Tree := ![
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
theorem valid9_11 : ∀ n : Ix, checkTree 9 11 n kval tval (cert9_11 n) = true := by
  intro n; fin_cases n <;> decide +kernel
theorem cases9 (m n : Ix) (u v : ℕ) : Case 9 m n (9+2*(u:ℤ)) v := by
  fin_cases m
  · change Case 9 0 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 0 n kval tval _ (valid9_0 n) u v)
  · change Case 9 1 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 1 n kval tval _ (valid9_1 n) u v)
  · change Case 9 2 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 2 n kval tval _ (valid9_2 n) u v)
  · change Case 9 3 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 3 n kval tval _ (valid9_3 n) u v)
  · change Case 9 4 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 4 n kval tval _ (valid9_4 n) u v)
  · change Case 9 5 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 5 n kval tval _ (valid9_5 n) u v)
  · change Case 9 6 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 6 n kval tval _ (valid9_6 n) u v)
  · change Case 9 7 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 7 n kval tval _ (valid9_7 n) u v)
  · change Case 9 8 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 8 n kval tval _ (valid9_8 n) u v)
  · change Case 9 9 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 9 n kval tval _ (valid9_9 n) u v)
  · change Case 9 10 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 10 n kval tval _ (valid9_10 n) u v)
  · change Case 9 11 n (9+2*(u:ℤ)) v
    simpa only [ev_kval,ev_tval] using (tree_sound 9 11 n kval tval _ (valid9_11 n) u v)
end PebbleH4
