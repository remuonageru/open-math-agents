import Compile
import Compress
namespace QRTrees
open PebbleQuotient OMA.S_oeis_a347637

def CellHolds (row : Fin 20) (z : Fin 2) (u v w : Fin 3) := ∀ (s : State), SameGaps s (repRow row z u v w) →
    ∀ k, 5 ≤ k → k%2=1 → s.bounded k → s.rank=3 → canonical s (Equiv.refl _) →
    (lossUnder k s ↔ ∀ i j,s.legal i j → ¬lossUnder k (s.step k i j))

lemma Gap.zero {a b x y : ℕ} (g : Gap a b x y) (e : y=x) : b=a := by rcases g with g|g|g <;> omega
lemma Gap.one {a b x y : ℕ} (g : Gap a b x y) (e : y=x+1) : b=a+1 := by rcases g with g|g|g <;> omega
lemma Gap.wide {a b x y : ℕ} (g : Gap a b x y) (e : x+2≤y) : a+2≤b := by rcases g with g|g|g <;> omega

abbrev perm (a b c d : Vert) : Route := ![a,b,c,d]
abbrev routeId := perm 0 1 2 3

theorem threeRow {k : ℕ} {s : State} {row : Fin 20} {z : Fin 2} {u v w : Fin 3}
    (g : SameGaps s (repRow row z u v w)) (hr : s.rank=3) (can : canonical s (Equiv.refl _)) :
    lossUnder k s ↔ threeRaw ((((rowQuot row 0*4+rowQuot row 1)*4+rowQuot row 2)*4)+rowQuot row 3)
      k (s.r 0) (s.r 1) (s.r 2) (s.r 3) := by
  have h := three_sorted can k
  simpa [lossUnder,hr,codeAt,g.q,repRow,repState] using h

end QRTrees
