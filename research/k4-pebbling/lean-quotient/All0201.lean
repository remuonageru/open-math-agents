import Bind0201
namespace QRTrees
theorem all0201 (z : Fin 2) (u v w : Fin 3) (h : Fits 7 u v w) : CellHolds 7 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 7 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 0 0 2) h)
  · exact bind0201_0100
  · exact bind0201_0110
  · exact bind0201_0120
  · exact bind0201_0200
  · exact bind0201_0210
  · exact bind0201_0220
  · exact False.elim ((by decide : ¬Fits 7 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 1 0 2) h)
  · exact bind0201_1100
  · exact bind0201_1110
  · exact bind0201_1120
  · exact bind0201_1200
  · exact bind0201_1210
  · exact bind0201_1220
  · exact False.elim ((by decide : ¬Fits 7 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 2 0 2) h)
  · exact bind0201_2100
  · exact bind0201_2110
  · exact bind0201_2120
  · exact bind0201_2200
  · exact bind0201_2210
  · exact bind0201_2220
  · exact False.elim ((by decide : ¬Fits 7 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 0 0 2) h)
  · exact bind0201_0101
  · exact bind0201_0111
  · exact bind0201_0121
  · exact bind0201_0201
  · exact bind0201_0211
  · exact bind0201_0221
  · exact False.elim ((by decide : ¬Fits 7 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 1 0 2) h)
  · exact bind0201_1101
  · exact bind0201_1111
  · exact bind0201_1121
  · exact bind0201_1201
  · exact bind0201_1211
  · exact bind0201_1221
  · exact False.elim ((by decide : ¬Fits 7 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 7 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 7 2 0 2) h)
  · exact bind0201_2101
  · exact bind0201_2111
  · exact bind0201_2121
  · exact bind0201_2201
  · exact bind0201_2211
  · exact bind0201_2221
end QRTrees
