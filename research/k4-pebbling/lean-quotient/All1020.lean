import Bind1020
namespace QRTrees
theorem all1020 (z : Fin 2) (u v w : Fin 3) (h : Fits 12 u v w) : CellHolds 12 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 12 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 12 1 0 0) h)
  · exact bind1020_1010
  · exact bind1020_1020
  · exact False.elim ((by decide : ¬Fits 12 1 1 0) h)
  · exact bind1020_1110
  · exact bind1020_1120
  · exact False.elim ((by decide : ¬Fits 12 1 2 0) h)
  · exact bind1020_1210
  · exact bind1020_1220
  · exact False.elim ((by decide : ¬Fits 12 2 0 0) h)
  · exact bind1020_2010
  · exact bind1020_2020
  · exact False.elim ((by decide : ¬Fits 12 2 1 0) h)
  · exact bind1020_2110
  · exact bind1020_2120
  · exact False.elim ((by decide : ¬Fits 12 2 2 0) h)
  · exact bind1020_2210
  · exact bind1020_2220
  · exact False.elim ((by decide : ¬Fits 12 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 12 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 12 1 0 0) h)
  · exact bind1020_1011
  · exact bind1020_1021
  · exact False.elim ((by decide : ¬Fits 12 1 1 0) h)
  · exact bind1020_1111
  · exact bind1020_1121
  · exact False.elim ((by decide : ¬Fits 12 1 2 0) h)
  · exact bind1020_1211
  · exact bind1020_1221
  · exact False.elim ((by decide : ¬Fits 12 2 0 0) h)
  · exact bind1020_2011
  · exact bind1020_2021
  · exact False.elim ((by decide : ¬Fits 12 2 1 0) h)
  · exact bind1020_2111
  · exact bind1020_2121
  · exact False.elim ((by decide : ¬Fits 12 2 2 0) h)
  · exact bind1020_2211
  · exact bind1020_2221
end QRTrees
