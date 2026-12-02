import Bind1110
namespace QRTrees
theorem all1110 (z : Fin 2) (u v w : Fin 3) (h : Fits 14 u v w) : CellHolds 14 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 14 0 0 0) h)
  · exact bind1110_0010
  · exact bind1110_0020
  · exact False.elim ((by decide : ¬Fits 14 0 1 0) h)
  · exact bind1110_0110
  · exact bind1110_0120
  · exact False.elim ((by decide : ¬Fits 14 0 2 0) h)
  · exact bind1110_0210
  · exact bind1110_0220
  · exact False.elim ((by decide : ¬Fits 14 1 0 0) h)
  · exact bind1110_1010
  · exact bind1110_1020
  · exact False.elim ((by decide : ¬Fits 14 1 1 0) h)
  · exact bind1110_1110
  · exact bind1110_1120
  · exact False.elim ((by decide : ¬Fits 14 1 2 0) h)
  · exact bind1110_1210
  · exact bind1110_1220
  · exact False.elim ((by decide : ¬Fits 14 2 0 0) h)
  · exact bind1110_2010
  · exact bind1110_2020
  · exact False.elim ((by decide : ¬Fits 14 2 1 0) h)
  · exact bind1110_2110
  · exact bind1110_2120
  · exact False.elim ((by decide : ¬Fits 14 2 2 0) h)
  · exact bind1110_2210
  · exact bind1110_2220
  · exact False.elim ((by decide : ¬Fits 14 0 0 0) h)
  · exact bind1110_0011
  · exact bind1110_0021
  · exact False.elim ((by decide : ¬Fits 14 0 1 0) h)
  · exact bind1110_0111
  · exact bind1110_0121
  · exact False.elim ((by decide : ¬Fits 14 0 2 0) h)
  · exact bind1110_0211
  · exact bind1110_0221
  · exact False.elim ((by decide : ¬Fits 14 1 0 0) h)
  · exact bind1110_1011
  · exact bind1110_1021
  · exact False.elim ((by decide : ¬Fits 14 1 1 0) h)
  · exact bind1110_1111
  · exact bind1110_1121
  · exact False.elim ((by decide : ¬Fits 14 1 2 0) h)
  · exact bind1110_1211
  · exact bind1110_1221
  · exact False.elim ((by decide : ¬Fits 14 2 0 0) h)
  · exact bind1110_2011
  · exact bind1110_2021
  · exact False.elim ((by decide : ¬Fits 14 2 1 0) h)
  · exact bind1110_2111
  · exact bind1110_2121
  · exact False.elim ((by decide : ¬Fits 14 2 2 0) h)
  · exact bind1110_2211
  · exact bind1110_2221
end QRTrees
