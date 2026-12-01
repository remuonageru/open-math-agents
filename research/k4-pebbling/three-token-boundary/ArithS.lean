import ArithS0
import ArithS1
namespace ExactTwo
theorem correctS (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  by_cases b0 : (a = b)
  · by_cases b1 : (a > 0)
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ a)
          · exact Sleaf0 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf1 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf2 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x > 0)
        · by_cases b4 : (y < a)
          · exact Sleaf3 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · by_cases b5 : (y ≤ a)
            · exact Sleaf4 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf5 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
        · by_cases b4 : (y < a)
          · exact Sleaf6 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · by_cases b5 : (y ≤ a)
            · exact Sleaf7 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf8 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (x = y)
      · by_cases b3 : (x > 0)
        · exact Sleaf9 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Sleaf10 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · exact Sleaf11 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2
  · by_cases b1 : (a > 0)
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ b)
          · exact Sleaf12 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf13 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf14 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x > 0)
        · by_cases b4 : (x ≤ a)
          · by_cases b5 : (x = a)
            · by_cases b6 : ((y + 2) ≤ b)
              · by_cases b7 : (y ≤ a)
                · by_cases b8 : ((((a + x) + y) % 2) = 0)
                  · exact Sleaf15 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf16 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : ((y - x) ≤ a)
                  · by_cases b9 : ((y - (a - 1)) ≤ x)
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf17 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf18 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · exact Sleaf19 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf20 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
              · by_cases b7 : (y ≤ a)
                · exact Sleaf21 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · by_cases b8 : (y ≤ b)
                  · by_cases b9 : (y < b)
                    · exact Sleaf22 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf23 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf24 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
            · by_cases b6 : (y ≤ a)
              · by_cases b7 : (a ≤ y)
                · by_cases b8 : ((y + 2) ≤ b)
                  · by_cases b9 : ((((a + x) + y) % 2) = 0)
                    · exact Sleaf25 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf26 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf27 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : (((a - 1) - x) ≤ y)
                  · by_cases b9 : ((a - x) ≤ (y - 1))
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf28 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf29 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf30 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf31 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                  · exact Sleaf32 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
              · by_cases b7 : ((y + 2) ≤ b)
                · by_cases b8 : ((y - x) ≤ a)
                  · by_cases b9 : ((y - (a - 1)) ≤ x)
                    · by_cases b10 : ((((a + x) + y) % 2) = 0)
                      · exact Sleaf33 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                      · exact Sleaf34 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
                    · exact Sleaf35 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf36 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · by_cases b8 : (y ≤ b)
                  · by_cases b9 : (y < b)
                    · exact Sleaf37 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                    · exact Sleaf38 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
                  · exact Sleaf39 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
          · by_cases b5 : ((y + 2) ≤ b)
            · by_cases b6 : ((y - x) ≤ a)
              · by_cases b7 : ((y - (a - 1)) ≤ x)
                · by_cases b8 : ((((a + x) + y) % 2) = 0)
                  · exact Sleaf40 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf41 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · exact Sleaf42 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · exact Sleaf43 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
            · by_cases b6 : (y ≤ b)
              · by_cases b7 : (x < y)
                · by_cases b8 : (y < b)
                  · exact Sleaf44 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                  · exact Sleaf45 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7 b8
                · exact Sleaf46 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · exact Sleaf47 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
        · by_cases b4 : (y > 0)
          · by_cases b5 : (y ≤ a)
            · by_cases b6 : (a ≤ y)
              · by_cases b7 : ((y + 2) ≤ b)
                · exact Sleaf48 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Sleaf49 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · by_cases b7 : (((a - 1) - x) ≤ y)
                · exact Sleaf50 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Sleaf51 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · by_cases b6 : (y ≤ b)
              · exact Sleaf52 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · exact Sleaf53 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
          · by_cases b5 : (((a - 1) - x) ≤ y)
            · exact Sleaf54 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf55 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (b ≤ x)
      · by_cases b3 : (x = y)
        · by_cases b4 : (x ≤ b)
          · exact Sleaf56 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Sleaf57 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
        · exact Sleaf58 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (x < y)
        · exact Sleaf59 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (x ≤ a)
          · by_cases b5 : ((y + 2) ≤ b)
            · exact Sleaf60 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf61 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((y + 2) ≤ b)
            · exact Sleaf62 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Sleaf63 k x y a b d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
end ExactTwo
