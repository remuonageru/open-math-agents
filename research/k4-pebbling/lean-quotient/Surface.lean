import Surface0
import Surface1
import Surface2
import Surface3
import Surface4
import Surface5
import Surface6
namespace PebbleEndpoint
open PebbleH4
set_option maxHeartbeats 500000
set_option linter.unusedVariables false
/-- The simplified model for a pair of cap residuals in canonical order. -/
def twoCaps (row : Fin 35) (k a b : ℤ) : Prop :=
  match row.val with
  | 0 => twoCap0 k a b
  | 1 => twoCap1 k a b
  | 2 => twoCap2 k a b
  | 3 => twoCap3 k a b
  | 4 => twoCap4 k a b
  | 5 => twoCap5 k a b
  | 6 => twoCap6 k a b
  | 7 => twoCap7 k a b
  | 8 => twoCap8 k a b
  | 9 => twoCap9 k a b
  | 10 => twoCap10 k a b
  | 11 => twoCap11 k a b
  | 12 => twoCap12 k a b
  | 13 => twoCap13 k a b
  | 14 => twoCap14 k a b
  | 15 => twoCap15 k a b
  | 16 => twoCap16 k a b
  | 17 => twoCap17 k a b
  | 18 => twoCap18 k a b
  | 19 => twoCap19 k a b
  | 20 => twoCap20 k a b
  | 21 => twoCap21 k a b
  | 22 => twoCap22 k a b
  | 23 => twoCap23 k a b
  | 24 => twoCap24 k a b
  | 25 => twoCap25 k a b
  | 26 => twoCap26 k a b
  | 27 => twoCap27 k a b
  | 28 => twoCap28 k a b
  | 29 => twoCap29 k a b
  | 30 => twoCap30 k a b
  | 31 => twoCap31 k a b
  | 32 => twoCap32 k a b
  | 33 => twoCap33 k a b
  | _ => twoCap34 k a b
/-- The simplified model for a single maximum of k or k−1 in canonical order. -/
def oneCap (row : Fin 35) (deficit : Fin 2) (k a b c : ℤ) : Prop :=
  match row.val with
  | 0 => if deficit=0 then oneCap0_0 k a b c else oneCap0_1 k a b c
  | 1 => if deficit=0 then oneCap1_0 k a b c else oneCap1_1 k a b c
  | 2 => if deficit=0 then oneCap2_0 k a b c else oneCap2_1 k a b c
  | 3 => if deficit=0 then oneCap3_0 k a b c else oneCap3_1 k a b c
  | 4 => if deficit=0 then oneCap4_0 k a b c else oneCap4_1 k a b c
  | 5 => if deficit=0 then oneCap5_0 k a b c else oneCap5_1 k a b c
  | 6 => if deficit=0 then oneCap6_0 k a b c else oneCap6_1 k a b c
  | 7 => if deficit=0 then oneCap7_0 k a b c else oneCap7_1 k a b c
  | 8 => if deficit=0 then oneCap8_0 k a b c else oneCap8_1 k a b c
  | 9 => if deficit=0 then oneCap9_0 k a b c else oneCap9_1 k a b c
  | 10 => if deficit=0 then oneCap10_0 k a b c else oneCap10_1 k a b c
  | 11 => if deficit=0 then oneCap11_0 k a b c else oneCap11_1 k a b c
  | 12 => if deficit=0 then oneCap12_0 k a b c else oneCap12_1 k a b c
  | 13 => if deficit=0 then oneCap13_0 k a b c else oneCap13_1 k a b c
  | 14 => if deficit=0 then oneCap14_0 k a b c else oneCap14_1 k a b c
  | 15 => if deficit=0 then oneCap15_0 k a b c else oneCap15_1 k a b c
  | 16 => if deficit=0 then oneCap16_0 k a b c else oneCap16_1 k a b c
  | 17 => if deficit=0 then oneCap17_0 k a b c else oneCap17_1 k a b c
  | 18 => if deficit=0 then oneCap18_0 k a b c else oneCap18_1 k a b c
  | 19 => if deficit=0 then oneCap19_0 k a b c else oneCap19_1 k a b c
  | 20 => if deficit=0 then oneCap20_0 k a b c else oneCap20_1 k a b c
  | 21 => if deficit=0 then oneCap21_0 k a b c else oneCap21_1 k a b c
  | 22 => if deficit=0 then oneCap22_0 k a b c else oneCap22_1 k a b c
  | 23 => if deficit=0 then oneCap23_0 k a b c else oneCap23_1 k a b c
  | 24 => if deficit=0 then oneCap24_0 k a b c else oneCap24_1 k a b c
  | 25 => if deficit=0 then oneCap25_0 k a b c else oneCap25_1 k a b c
  | 26 => if deficit=0 then oneCap26_0 k a b c else oneCap26_1 k a b c
  | 27 => if deficit=0 then oneCap27_0 k a b c else oneCap27_1 k a b c
  | 28 => if deficit=0 then oneCap28_0 k a b c else oneCap28_1 k a b c
  | 29 => if deficit=0 then oneCap29_0 k a b c else oneCap29_1 k a b c
  | 30 => if deficit=0 then oneCap30_0 k a b c else oneCap30_1 k a b c
  | 31 => if deficit=0 then oneCap31_0 k a b c else oneCap31_1 k a b c
  | 32 => if deficit=0 then oneCap32_0 k a b c else oneCap32_1 k a b c
  | 33 => if deficit=0 then oneCap33_0 k a b c else oneCap33_1 k a b c
  | _ => if deficit=0 then oneCap34_0 k a b c else oneCap34_1 k a b c
theorem twoCaps_iff_prediction (row : Fin 35) (k a b : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a)
    (ord : ordered (layout row) ![a,b,k,k]) (parity : (a+b)%2=0) (total : a+b≤k-5) :
    twoCaps row k a b ↔ prediction row k ![a,b,k,k] := by
  obtain ⟨ab,bc,cd⟩ := ord
  fin_cases row
  · exact twoCap0_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap1_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap2_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap3_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap4_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap5_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap6_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap7_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap8_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap9_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap10_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap11_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap12_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap13_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap14_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap15_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap16_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap17_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap18_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap19_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap20_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap21_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap22_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap23_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap24_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap25_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap26_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap27_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap28_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap29_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap30_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap31_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap32_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap33_iff k a b hk odd lo ab bc cd parity total
  · exact twoCap34_iff k a b hk odd lo ab bc cd parity total
theorem oneCap_iff_prediction (row : Fin 35) (e : Fin 2) (k a b c : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a)
    (ord : ordered (layout row) ![a,b,c,k-e.val]) (parity : (a+b+c+(k-e.val))%2=0)
    (total : a+b+c+(k-e.val)≤3*k-5) :
    oneCap row e k a b c ↔ prediction row k ![a,b,c,k-e.val] := by
  fin_cases e
  · change ordered (layout row) ![a,b,c,k-(0:ℤ)] at ord
    change (a+b+c+(k-(0:ℤ)))%2=0 at parity
    change a+b+c+(k-(0:ℤ))≤3*k-5 at total
    change oneCap row (0:Fin 2) k a b c ↔ prediction row k ![a,b,c,k-(0:ℤ)]
    simp only [sub_zero] at ord parity total ⊢
    obtain ⟨ab,bc,cd⟩ := ord
    fin_cases row
    · exact oneCap0_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap1_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap2_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap3_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap4_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap5_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap6_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap7_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap8_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap9_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap10_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap11_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap12_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap13_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap14_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap15_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap16_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap17_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap18_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap19_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap20_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap21_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap22_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap23_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap24_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap25_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap26_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap27_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap28_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap29_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap30_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap31_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap32_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap33_0_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap34_0_iff k a b c hk odd lo ab bc cd parity total
  · change ordered (layout row) ![a,b,c,k-(1:ℤ)] at ord
    obtain ⟨ab,bc,cd⟩ := ord
    fin_cases row
    · exact oneCap0_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap1_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap2_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap3_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap4_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap5_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap6_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap7_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap8_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap9_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap10_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap11_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap12_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap13_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap14_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap15_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap16_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap17_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap18_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap19_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap20_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap21_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap22_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap23_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap24_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap25_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap26_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap27_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap28_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap29_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap30_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap31_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap32_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap33_1_iff k a b c hk odd lo ab bc cd parity total
    · exact oneCap34_1_iff k a b c hk odd lo ab bc cd parity total
end PebbleEndpoint
#print axioms PebbleEndpoint.twoCaps_iff_prediction
#print axioms PebbleEndpoint.oneCap_iff_prediction
