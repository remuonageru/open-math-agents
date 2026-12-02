import Bind0210
namespace QRTrees
theorem all0210 (z : Fin 2) (u v w : Fin 3) (h : Fits 8 u v w) : CellHolds 8 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 8 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 0 1 0) h)
  · exact bind0210_0110
  · exact bind0210_0120
  · exact False.elim ((by decide : ¬Fits 8 0 2 0) h)
  · exact bind0210_0210
  · exact bind0210_0220
  · exact False.elim ((by decide : ¬Fits 8 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 1 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 1 1 0) h)
  · exact bind0210_1110
  · exact bind0210_1120
  · exact False.elim ((by decide : ¬Fits 8 1 2 0) h)
  · exact bind0210_1210
  · exact bind0210_1220
  · exact False.elim ((by decide : ¬Fits 8 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 2 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 2 1 0) h)
  · exact bind0210_2110
  · exact bind0210_2120
  · exact False.elim ((by decide : ¬Fits 8 2 2 0) h)
  · exact bind0210_2210
  · exact bind0210_2220
  · exact False.elim ((by decide : ¬Fits 8 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 0 1 0) h)
  · exact bind0210_0111
  · exact bind0210_0121
  · exact False.elim ((by decide : ¬Fits 8 0 2 0) h)
  · exact bind0210_0211
  · exact bind0210_0221
  · exact False.elim ((by decide : ¬Fits 8 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 1 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 1 1 0) h)
  · exact bind0210_1111
  · exact bind0210_1121
  · exact False.elim ((by decide : ¬Fits 8 1 2 0) h)
  · exact bind0210_1211
  · exact bind0210_1221
  · exact False.elim ((by decide : ¬Fits 8 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 8 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 8 2 0 2) h)
  · exact False.elim ((by decide : ¬Fits 8 2 1 0) h)
  · exact bind0210_2111
  · exact bind0210_2121
  · exact False.elim ((by decide : ¬Fits 8 2 2 0) h)
  · exact bind0210_2211
  · exact bind0210_2221
end QRTrees
