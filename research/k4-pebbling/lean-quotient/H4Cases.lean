import H4T0
import H4T1
import H4T2
import H4T3
import H4T4
import H4T5
import H4T6
import H4T7
import H4T8
import H4T9
import H4T10
import H4T11
import H4T12
import H4T13
import H4T14

namespace PebbleH4

theorem all_cases (k : ℕ) (odd : Odd k) (large : 9 ≤ k) (q : Fin 15) (m n : Ix) (t : ℕ) :
    Case q m n (k:ℤ) (t:ℤ) := by
  obtain ⟨v,hv⟩ := odd
  obtain ⟨u,hu⟩ : ∃ u : ℕ, k=9+2*u := ⟨v-4,by omega⟩
  have hk : (k : ℤ) = 9+2*(u:ℤ) := by exact_mod_cast hu
  rw [hk]
  fin_cases q
  · change Case 0 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases0 m n u t
  · change Case 1 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases1 m n u t
  · change Case 2 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases2 m n u t
  · change Case 3 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases3 m n u t
  · change Case 4 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases4 m n u t
  · change Case 5 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases5 m n u t
  · change Case 6 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases6 m n u t
  · change Case 7 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases7 m n u t
  · change Case 8 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases8 m n u t
  · change Case 9 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases9 m n u t
  · change Case 10 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases10 m n u t
  · change Case 11 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases11 m n u t
  · change Case 12 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases12 m n u t
  · change Case 13 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases13 m n u t
  · change Case 14 m n (9+2*(u:ℤ)) (t:ℤ)
    exact cases14 m n u t

end PebbleH4
