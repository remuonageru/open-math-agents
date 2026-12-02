import Q3Game
import TwoGame

namespace PebbleThreeCert

theorem small_known (k : ℕ) (hk : 0<k) : SmallLoss k := by
  constructor
  · intro x a b c hx ab bc ck cond
    exact (ExactTwo.col_loses_iff k x a b c hk hx (by omega) (by omega) ck ab bc).mpr cond
  · intro x y a b xy yk ab bk cond
    exact (ExactTwo.split_loses_iff k x y a b hk (by omega) yk (by omega) bk xy ab).mpr cond

end PebbleThreeCert
