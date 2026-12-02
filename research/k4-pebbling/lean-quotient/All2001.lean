import Bind2001
namespace QRTrees
theorem all2001 (z : Fin 2) (u v w : Fin 3) (h : Fits 16 u v w) : CellHolds 16 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 16 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 2) h)
  · exact bind2001_1000
  · exact bind2001_1010
  · exact bind2001_1020
  · exact bind2001_1100
  · exact bind2001_1110
  · exact bind2001_1120
  · exact bind2001_1200
  · exact bind2001_1210
  · exact bind2001_1220
  · exact bind2001_2000
  · exact bind2001_2010
  · exact bind2001_2020
  · exact bind2001_2100
  · exact bind2001_2110
  · exact bind2001_2120
  · exact bind2001_2200
  · exact bind2001_2210
  · exact bind2001_2220
  · exact False.elim ((by decide : ¬Fits 16 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 16 0 2 2) h)
  · exact bind2001_1001
  · exact bind2001_1011
  · exact bind2001_1021
  · exact bind2001_1101
  · exact bind2001_1111
  · exact bind2001_1121
  · exact bind2001_1201
  · exact bind2001_1211
  · exact bind2001_1221
  · exact bind2001_2001
  · exact bind2001_2011
  · exact bind2001_2021
  · exact bind2001_2101
  · exact bind2001_2111
  · exact bind2001_2121
  · exact bind2001_2201
  · exact bind2001_2211
  · exact bind2001_2221
end QRTrees
