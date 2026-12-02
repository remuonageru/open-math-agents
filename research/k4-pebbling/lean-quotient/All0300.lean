import Bind0300
namespace QRTrees
theorem all0300 (z : Fin 2) (u v w : Fin 3) (h : Fits 9 u v w) : CellHolds 9 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 9 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 0 0 2) h)
  · exact bind0300_0100
  · exact bind0300_0110
  · exact bind0300_0120
  · exact bind0300_0200
  · exact bind0300_0210
  · exact bind0300_0220
  · exact False.elim ((by decide : ¬Fits 9 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 1 0 2) h)
  · exact bind0300_1100
  · exact bind0300_1110
  · exact bind0300_1120
  · exact bind0300_1200
  · exact bind0300_1210
  · exact bind0300_1220
  · exact False.elim ((by decide : ¬Fits 9 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 2 0 2) h)
  · exact bind0300_2100
  · exact bind0300_2110
  · exact bind0300_2120
  · exact bind0300_2200
  · exact bind0300_2210
  · exact bind0300_2220
  · exact False.elim ((by decide : ¬Fits 9 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 0 0 2) h)
  · exact bind0300_0101
  · exact bind0300_0111
  · exact bind0300_0121
  · exact bind0300_0201
  · exact bind0300_0211
  · exact bind0300_0221
  · exact False.elim ((by decide : ¬Fits 9 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 1 0 2) h)
  · exact bind0300_1101
  · exact bind0300_1111
  · exact bind0300_1121
  · exact bind0300_1201
  · exact bind0300_1211
  · exact bind0300_1221
  · exact False.elim ((by decide : ¬Fits 9 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 9 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 9 2 0 2) h)
  · exact bind0300_2101
  · exact bind0300_2111
  · exact bind0300_2121
  · exact bind0300_2201
  · exact bind0300_2211
  · exact bind0300_2221
end QRTrees
