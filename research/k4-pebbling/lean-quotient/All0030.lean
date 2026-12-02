import Bind0030
namespace QRTrees
theorem all0030 (z : Fin 2) (u v w : Fin 3) (h : Fits 3 u v w) : CellHolds 3 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 3 0 0 0) h)
  · exact bind0030_0010
  · exact bind0030_0020
  · exact False.elim ((by decide : ¬Fits 3 0 1 0) h)
  · exact bind0030_0110
  · exact bind0030_0120
  · exact False.elim ((by decide : ¬Fits 3 0 2 0) h)
  · exact bind0030_0210
  · exact bind0030_0220
  · exact False.elim ((by decide : ¬Fits 3 1 0 0) h)
  · exact bind0030_1010
  · exact bind0030_1020
  · exact False.elim ((by decide : ¬Fits 3 1 1 0) h)
  · exact bind0030_1110
  · exact bind0030_1120
  · exact False.elim ((by decide : ¬Fits 3 1 2 0) h)
  · exact bind0030_1210
  · exact bind0030_1220
  · exact False.elim ((by decide : ¬Fits 3 2 0 0) h)
  · exact bind0030_2010
  · exact bind0030_2020
  · exact False.elim ((by decide : ¬Fits 3 2 1 0) h)
  · exact bind0030_2110
  · exact bind0030_2120
  · exact False.elim ((by decide : ¬Fits 3 2 2 0) h)
  · exact bind0030_2210
  · exact bind0030_2220
  · exact False.elim ((by decide : ¬Fits 3 0 0 0) h)
  · exact bind0030_0011
  · exact bind0030_0021
  · exact False.elim ((by decide : ¬Fits 3 0 1 0) h)
  · exact bind0030_0111
  · exact bind0030_0121
  · exact False.elim ((by decide : ¬Fits 3 0 2 0) h)
  · exact bind0030_0211
  · exact bind0030_0221
  · exact False.elim ((by decide : ¬Fits 3 1 0 0) h)
  · exact bind0030_1011
  · exact bind0030_1021
  · exact False.elim ((by decide : ¬Fits 3 1 1 0) h)
  · exact bind0030_1111
  · exact bind0030_1121
  · exact False.elim ((by decide : ¬Fits 3 1 2 0) h)
  · exact bind0030_1211
  · exact bind0030_1221
  · exact False.elim ((by decide : ¬Fits 3 2 0 0) h)
  · exact bind0030_2011
  · exact bind0030_2021
  · exact False.elim ((by decide : ¬Fits 3 2 1 0) h)
  · exact bind0030_2111
  · exact bind0030_2121
  · exact False.elim ((by decide : ¬Fits 3 2 2 0) h)
  · exact bind0030_2211
  · exact bind0030_2221
end QRTrees
