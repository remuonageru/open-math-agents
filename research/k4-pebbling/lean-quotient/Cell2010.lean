import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1110 row1200 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1110 row1200 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1110 row1200 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1110 row1200 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold ExactTwo.C row1011 row1020 row1110 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2010_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2010 k a b c d ↔ ¬((row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1011 row1020 row1110 row2001 row2010 row2100 row3000
  grind (splits := 256) only

end QRTrees
