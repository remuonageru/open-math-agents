import Bind0102
namespace QRTrees
theorem all0102 (z : Fin 2) (u v w : Fin 3) (h : Fits 4 u v w) : CellHolds 4 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 4 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 0 0 2) h)
  · exact bind0102_0100
  · exact bind0102_0110
  · exact bind0102_0120
  · exact bind0102_0200
  · exact bind0102_0210
  · exact bind0102_0220
  · exact False.elim ((by decide : ¬Fits 4 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 1 0 2) h)
  · exact bind0102_1100
  · exact bind0102_1110
  · exact bind0102_1120
  · exact bind0102_1200
  · exact bind0102_1210
  · exact bind0102_1220
  · exact False.elim ((by decide : ¬Fits 4 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 2 0 2) h)
  · exact bind0102_2100
  · exact bind0102_2110
  · exact bind0102_2120
  · exact bind0102_2200
  · exact bind0102_2210
  · exact bind0102_2220
  · exact False.elim ((by decide : ¬Fits 4 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 0 0 2) h)
  · exact bind0102_0101
  · exact bind0102_0111
  · exact bind0102_0121
  · exact bind0102_0201
  · exact bind0102_0211
  · exact bind0102_0221
  · exact False.elim ((by decide : ¬Fits 4 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 1 0 2) h)
  · exact bind0102_1101
  · exact bind0102_1111
  · exact bind0102_1121
  · exact bind0102_1201
  · exact bind0102_1211
  · exact bind0102_1221
  · exact False.elim ((by decide : ¬Fits 4 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 4 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 4 2 0 2) h)
  · exact bind0102_2101
  · exact bind0102_2111
  · exact bind0102_2121
  · exact bind0102_2201
  · exact bind0102_2211
  · exact bind0102_2221
end QRTrees
