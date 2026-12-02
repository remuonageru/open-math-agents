import Bind2010
namespace QRTrees
theorem all2010 (z : Fin 2) (u v w : Fin 3) (h : Fits 17 u v w) : CellHolds 17 z u v w := by
  fin_cases z <;> fin_cases u <;> fin_cases v <;> fin_cases w
  · exact False.elim ((by decide : ¬Fits 17 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 17 1 0 0) h)
  · exact bind2010_1010
  · exact bind2010_1020
  · exact False.elim ((by decide : ¬Fits 17 1 1 0) h)
  · exact bind2010_1110
  · exact bind2010_1120
  · exact False.elim ((by decide : ¬Fits 17 1 2 0) h)
  · exact bind2010_1210
  · exact bind2010_1220
  · exact False.elim ((by decide : ¬Fits 17 2 0 0) h)
  · exact bind2010_2010
  · exact bind2010_2020
  · exact False.elim ((by decide : ¬Fits 17 2 1 0) h)
  · exact bind2010_2110
  · exact bind2010_2120
  · exact False.elim ((by decide : ¬Fits 17 2 2 0) h)
  · exact bind2010_2210
  · exact bind2010_2220
  · exact False.elim ((by decide : ¬Fits 17 0 0 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 0 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 0 2) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 1 2) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 0) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 1) h)
  · exact False.elim ((by decide : ¬Fits 17 0 2 2) h)
  · exact False.elim ((by decide : ¬Fits 17 1 0 0) h)
  · exact bind2010_1011
  · exact bind2010_1021
  · exact False.elim ((by decide : ¬Fits 17 1 1 0) h)
  · exact bind2010_1111
  · exact bind2010_1121
  · exact False.elim ((by decide : ¬Fits 17 1 2 0) h)
  · exact bind2010_1211
  · exact bind2010_1221
  · exact False.elim ((by decide : ¬Fits 17 2 0 0) h)
  · exact bind2010_2011
  · exact bind2010_2021
  · exact False.elim ((by decide : ¬Fits 17 2 1 0) h)
  · exact bind2010_2111
  · exact bind2010_2121
  · exact False.elim ((by decide : ¬Fits 17 2 2 0) h)
  · exact bind2010_2211
  · exact bind2010_2221
end QRTrees
