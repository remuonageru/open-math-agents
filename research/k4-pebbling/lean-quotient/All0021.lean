import Bind0021
namespace QRTrees
theorem all0021 (z : Fin 2) (u v w : Fin 3) (h : Fits 2 u v w) : CellHolds 2 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 2 0 0 0) h)
  · exact bind0021_0010
  · exact bind0021_0020
  · exact False.elim ((by decide : ¬Fits 2 0 1 0) h)
  · exact bind0021_0110
  · exact bind0021_0120
  · exact False.elim ((by decide : ¬Fits 2 0 2 0) h)
  · exact bind0021_0210
  · exact bind0021_0220
  · exact False.elim ((by decide : ¬Fits 2 1 0 0) h)
  · exact bind0021_1010
  · exact bind0021_1020
  · exact False.elim ((by decide : ¬Fits 2 1 1 0) h)
  · exact bind0021_1110
  · exact bind0021_1120
  · exact False.elim ((by decide : ¬Fits 2 1 2 0) h)
  · exact bind0021_1210
  · exact bind0021_1220
  · exact False.elim ((by decide : ¬Fits 2 2 0 0) h)
  · exact bind0021_2010
  · exact bind0021_2020
  · exact False.elim ((by decide : ¬Fits 2 2 1 0) h)
  · exact bind0021_2110
  · exact bind0021_2120
  · exact False.elim ((by decide : ¬Fits 2 2 2 0) h)
  · exact bind0021_2210
  · exact bind0021_2220
  · exact False.elim ((by decide : ¬Fits 2 0 0 0) h)
  · exact bind0021_0011
  · exact bind0021_0021
  · exact False.elim ((by decide : ¬Fits 2 0 1 0) h)
  · exact bind0021_0111
  · exact bind0021_0121
  · exact False.elim ((by decide : ¬Fits 2 0 2 0) h)
  · exact bind0021_0211
  · exact bind0021_0221
  · exact False.elim ((by decide : ¬Fits 2 1 0 0) h)
  · exact bind0021_1011
  · exact bind0021_1021
  · exact False.elim ((by decide : ¬Fits 2 1 1 0) h)
  · exact bind0021_1111
  · exact bind0021_1121
  · exact False.elim ((by decide : ¬Fits 2 1 2 0) h)
  · exact bind0021_1211
  · exact bind0021_1221
  · exact False.elim ((by decide : ¬Fits 2 2 0 0) h)
  · exact bind0021_2011
  · exact bind0021_2021
  · exact False.elim ((by decide : ¬Fits 2 2 1 0) h)
  · exact bind0021_2111
  · exact bind0021_2121
  · exact False.elim ((by decide : ¬Fits 2 2 2 0) h)
  · exact bind0021_2211
  · exact bind0021_2221
end QRTrees
