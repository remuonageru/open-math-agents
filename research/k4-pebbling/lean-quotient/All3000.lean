import Bind3000
namespace QRTrees
theorem all3000 (z : Fin 2) (u v w : Fin 3) (h : Fits 19 u v w) : CellHolds 19 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 19 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 2) h)
  · exact bind3000_1000
  · exact bind3000_1010
  · exact bind3000_1020
  · exact bind3000_1100
  · exact bind3000_1110
  · exact bind3000_1120
  · exact bind3000_1200
  · exact bind3000_1210
  · exact bind3000_1220
  · exact bind3000_2000
  · exact bind3000_2010
  · exact bind3000_2020
  · exact bind3000_2100
  · exact bind3000_2110
  · exact bind3000_2120
  · exact bind3000_2200
  · exact bind3000_2210
  · exact bind3000_2220
  · exact False.elim ((by decide : ¬Fits 19 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 19 0 2 2) h)
  · exact bind3000_1001
  · exact bind3000_1011
  · exact bind3000_1021
  · exact bind3000_1101
  · exact bind3000_1111
  · exact bind3000_1121
  · exact bind3000_1201
  · exact bind3000_1211
  · exact bind3000_1221
  · exact bind3000_2001
  · exact bind3000_2011
  · exact bind3000_2021
  · exact bind3000_2101
  · exact bind3000_2111
  · exact bind3000_2121
  · exact bind3000_2201
  · exact bind3000_2211
  · exact bind3000_2221
end QRTrees
