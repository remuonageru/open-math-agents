import ArithC0
namespace ExactTwo
theorem correctC (k x a b d : ℤ) (d0 : (x ≥ 0)) (d1 : (a ≥ 0)) (d2 : (b ≥ 0)) (d3 : (d ≥ 0)) (d4 : (x ≤ k)) (d5 : (a ≤ k)) (d6 : (b ≤ k)) (d7 : (d ≤ k)) (d8 : (a ≤ b)) (d9 : (b ≤ d)) : C x a b d ↔ ¬CW k x a b d := by
  by_cases b0 : (a > 0)
  · by_cases b1 : (a = b)
    · by_cases b2 : (a = d)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf0 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Cleaf1 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · by_cases b3 : (d ≤ x)
        · exact Cleaf2 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · by_cases b6 : ((a + b) ≤ x)
              · exact Cleaf3 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf4 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf5 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · exact Cleaf6 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((((x + a) + b) % 2) = 0)
            · exact Cleaf7 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Cleaf8 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
    · by_cases b2 : (b < d)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf9 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · by_cases b6 : ((a + b) ≤ x)
              · exact Cleaf10 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf11 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf12 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · exact Cleaf13 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · by_cases b5 : ((b - a) ≤ x)
            · by_cases b6 : (x ≤ (a - 1))
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf14 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf15 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
              · by_cases b7 : ((((x + a) + b) % 2) = 0)
                · exact Cleaf16 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
                · exact Cleaf17 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6 b7
            · by_cases b6 : (x ≤ (a - 1))
              · exact Cleaf18 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
              · exact Cleaf19 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5 b6
      · by_cases b3 : (d ≤ x)
        · exact Cleaf20 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (x ≤ (a - 1))
          · exact Cleaf21 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Cleaf22 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
  · by_cases b1 : (b < d)
    · by_cases b2 : (a = b)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf23 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : ((x + 2) ≤ d)
          · exact Cleaf24 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
          · exact Cleaf25 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
      · by_cases b3 : (d ≤ x)
        · exact Cleaf26 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · by_cases b4 : (b ≤ x)
          · by_cases b5 : ((x + 2) ≤ d)
            · exact Cleaf27 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
            · exact Cleaf28 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4 b5
          · exact Cleaf29 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3 b4
    · by_cases b2 : (b > 0)
      · by_cases b3 : (d ≤ x)
        · exact Cleaf30 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
        · exact Cleaf31 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2 b3
      · exact Cleaf32 k x a b d d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 b0 b1 b2
end ExactTwo
