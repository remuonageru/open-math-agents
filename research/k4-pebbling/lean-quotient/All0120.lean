import Bind0120
namespace QRTrees
theorem all0120 (z : Fin 2) (u v w : Fin 3) (h : Fits 6 u v w) : CellHolds 6 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 6 0 0 0) h)
  · exact bind0120_0010
  · exact bind0120_0020
  · exact False.elim ((by decide : ¬Fits 6 0 1 0) h)
  · exact bind0120_0110
  · exact bind0120_0120
  · exact False.elim ((by decide : ¬Fits 6 0 2 0) h)
  · exact bind0120_0210
  · exact bind0120_0220
  · exact False.elim ((by decide : ¬Fits 6 1 0 0) h)
  · exact bind0120_1010
  · exact bind0120_1020
  · exact False.elim ((by decide : ¬Fits 6 1 1 0) h)
  · exact bind0120_1110
  · exact bind0120_1120
  · exact False.elim ((by decide : ¬Fits 6 1 2 0) h)
  · exact bind0120_1210
  · exact bind0120_1220
  · exact False.elim ((by decide : ¬Fits 6 2 0 0) h)
  · exact bind0120_2010
  · exact bind0120_2020
  · exact False.elim ((by decide : ¬Fits 6 2 1 0) h)
  · exact bind0120_2110
  · exact bind0120_2120
  · exact False.elim ((by decide : ¬Fits 6 2 2 0) h)
  · exact bind0120_2210
  · exact bind0120_2220
  · exact False.elim ((by decide : ¬Fits 6 0 0 0) h)
  · exact bind0120_0011
  · exact bind0120_0021
  · exact False.elim ((by decide : ¬Fits 6 0 1 0) h)
  · exact bind0120_0111
  · exact bind0120_0121
  · exact False.elim ((by decide : ¬Fits 6 0 2 0) h)
  · exact bind0120_0211
  · exact bind0120_0221
  · exact False.elim ((by decide : ¬Fits 6 1 0 0) h)
  · exact bind0120_1011
  · exact bind0120_1021
  · exact False.elim ((by decide : ¬Fits 6 1 1 0) h)
  · exact bind0120_1111
  · exact bind0120_1121
  · exact False.elim ((by decide : ¬Fits 6 1 2 0) h)
  · exact bind0120_1211
  · exact bind0120_1221
  · exact False.elim ((by decide : ¬Fits 6 2 0 0) h)
  · exact bind0120_2011
  · exact bind0120_2021
  · exact False.elim ((by decide : ¬Fits 6 2 1 0) h)
  · exact bind0120_2111
  · exact bind0120_2121
  · exact False.elim ((by decide : ¬Fits 6 2 2 0) h)
  · exact bind0120_2211
  · exact bind0120_2221
end QRTrees
