import Bind1101
namespace QRTrees
theorem all1101 (z : Fin 2) (u v w : Fin 3) (h : Fits 13 u v w) : CellHolds 13 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 13 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 0 0 2) h)
  · exact bind1101_0100
  · exact bind1101_0110
  · exact bind1101_0120
  · exact bind1101_0200
  · exact bind1101_0210
  · exact bind1101_0220
  · exact False.elim ((by decide : ¬Fits 13 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 1 0 2) h)
  · exact bind1101_1100
  · exact bind1101_1110
  · exact bind1101_1120
  · exact bind1101_1200
  · exact bind1101_1210
  · exact bind1101_1220
  · exact False.elim ((by decide : ¬Fits 13 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 2 0 2) h)
  · exact bind1101_2100
  · exact bind1101_2110
  · exact bind1101_2120
  · exact bind1101_2200
  · exact bind1101_2210
  · exact bind1101_2220
  · exact False.elim ((by decide : ¬Fits 13 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 0 0 2) h)
  · exact bind1101_0101
  · exact bind1101_0111
  · exact bind1101_0121
  · exact bind1101_0201
  · exact bind1101_0211
  · exact bind1101_0221
  · exact False.elim ((by decide : ¬Fits 13 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 1 0 2) h)
  · exact bind1101_1101
  · exact bind1101_1111
  · exact bind1101_1121
  · exact bind1101_1201
  · exact bind1101_1211
  · exact bind1101_1221
  · exact False.elim ((by decide : ¬Fits 13 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 13 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 13 2 0 2) h)
  · exact bind1101_2101
  · exact bind1101_2111
  · exact bind1101_2121
  · exact bind1101_2201
  · exact bind1101_2211
  · exact bind1101_2221
end QRTrees
