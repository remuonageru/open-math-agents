import Bind2100
namespace QRTrees
theorem all2100 (z : Fin 2) (u v w : Fin 3) (h : Fits 18 u v w) : CellHolds 18 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 18 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 2) h)
  · exact bind2100_1100
  · exact bind2100_1110
  · exact bind2100_1120
  · exact bind2100_1200
  · exact bind2100_1210
  · exact bind2100_1220
  · exact False.elim ((by decide : ¬Fits 18 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 2 0 2) h)
  · exact bind2100_2100
  · exact bind2100_2110
  · exact bind2100_2120
  · exact bind2100_2200
  · exact bind2100_2210
  · exact bind2100_2220
  · exact False.elim ((by decide : ¬Fits 18 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 18 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 1 0 2) h)
  · exact bind2100_1101
  · exact bind2100_1111
  · exact bind2100_1121
  · exact bind2100_1201
  · exact bind2100_1211
  · exact bind2100_1221
  · exact False.elim ((by decide : ¬Fits 18 2 0 0) h)
  · exact False.elim ((by decide : ¬Fits 18 2 0 1) h)
  · exact False.elim ((by decide : ¬Fits 18 2 0 2) h)
  · exact bind2100_2101
  · exact bind2100_2111
  · exact bind2100_2121
  · exact bind2100_2201
  · exact bind2100_2211
  · exact bind2100_2221
end QRTrees
