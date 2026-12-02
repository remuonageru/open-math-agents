import Bind1200
namespace QRTrees
theorem all1200 (z : Fin 2) (u v w : Fin 3) (h : Fits 15 u v w) : CellHolds 15 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 15 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 0 0 2) h)
  · exact bind1200_0100
  · exact bind1200_0110
  · exact bind1200_0120
  · exact bind1200_0200
  · exact bind1200_0210
  · exact bind1200_0220
  · exact False.elim ((by decide : ¬Fits 15 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 1 0 2) h)
  · exact bind1200_1100
  · exact bind1200_1110
  · exact bind1200_1120
  · exact bind1200_1200
  · exact bind1200_1210
  · exact bind1200_1220
  · exact False.elim ((by decide : ¬Fits 15 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 2 0 2) h)
  · exact bind1200_2100
  · exact bind1200_2110
  · exact bind1200_2120
  · exact bind1200_2200
  · exact bind1200_2210
  · exact bind1200_2220
  · exact False.elim ((by decide : ¬Fits 15 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 0 0 2) h)
  · exact bind1200_0101
  · exact bind1200_0111
  · exact bind1200_0121
  · exact bind1200_0201
  · exact bind1200_0211
  · exact bind1200_0221
  · exact False.elim ((by decide : ¬Fits 15 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 1 0 2) h)
  · exact bind1200_1101
  · exact bind1200_1111
  · exact bind1200_1121
  · exact bind1200_1201
  · exact bind1200_1211
  · exact bind1200_1221
  · exact False.elim ((by decide : ¬Fits 15 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 15 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 15 2 0 2) h)
  · exact bind1200_2101
  · exact bind1200_2111
  · exact bind1200_2121
  · exact bind1200_2201
  · exact bind1200_2211
  · exact bind1200_2221
end QRTrees
