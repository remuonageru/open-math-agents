import Bind1011
namespace QRTrees
theorem all1011 (z : Fin 2) (u v w : Fin 3) (h : Fits 11 u v w) : CellHolds 11 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 11 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 2) h)
  · exact bind1011_1000
  · exact bind1011_1010
  · exact bind1011_1020
  · exact bind1011_1100
  · exact bind1011_1110
  · exact bind1011_1120
  · exact bind1011_1200
  · exact bind1011_1210
  · exact bind1011_1220
  · exact bind1011_2000
  · exact bind1011_2010
  · exact bind1011_2020
  · exact bind1011_2100
  · exact bind1011_2110
  · exact bind1011_2120
  · exact bind1011_2200
  · exact bind1011_2210
  · exact bind1011_2220
  · exact False.elim ((by decide : ¬Fits 11 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 11 0 2 2) h)
  · exact bind1011_1001
  · exact bind1011_1011
  · exact bind1011_1021
  · exact bind1011_1101
  · exact bind1011_1111
  · exact bind1011_1121
  · exact bind1011_1201
  · exact bind1011_1211
  · exact bind1011_1221
  · exact bind1011_2001
  · exact bind1011_2011
  · exact bind1011_2021
  · exact bind1011_2101
  · exact bind1011_2111
  · exact bind1011_2121
  · exact bind1011_2201
  · exact bind1011_2211
  · exact bind1011_2221
end QRTrees
