import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (ExactTwo.S b k a d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (ExactTwo.S a k b d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row0111 k c a b (d-1))) := by
  unfold ExactTwo.S row0111 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row2010 k (c-1) a b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row2010 k (c-1) b a d) ∨ (row0111 k b a c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row2010 k (b-1) c a d) ∨ (row0111 k c a b (d-1))) := by
  unfold row0111 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (ExactTwo.S b k a d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (ExactTwo.S a k b d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row0111 k c a b (d-1))) := by
  unfold ExactTwo.S row0111 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row2010 k (c-1) a b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row2010 k (c-1) b a d) ∨ (row0111 k b a c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row2010 k (b-1) c a d) ∨ (row0111 k c a b (d-1))) := by
  unfold row0111 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row1101 row1110 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row1101 row1110 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row1101 row1110 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row0120 k b a (c-1) d) ∨ (row0111 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row1101 row1110 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold ExactTwo.S row0111 row0210 row1011 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold row0111 row0210 row1011 row1110 row1200 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold ExactTwo.S row0111 row0210 row1011 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold row0111 row0210 row1011 row1110 row1200 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold ExactTwo.S row0111 row0210 row1011 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold row0111 row0210 row1011 row1110 row1200 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold ExactTwo.S row0111 row0210 row1011 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1200 k a (c-1) b d) ∨ (row1011 k a b c (d-1)) ∨ (row2010 k (a-1) c b d) ∨ (row1200 k a (b-1) c d) ∨ (row1011 k a c b (d-1))) := by
  unfold row0111 row0210 row1011 row1110 row1200 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1110_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1110 k a b c d ↔ ¬((row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d) ∨ (row0111 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1020 k a b (c-1) d) ∨ (row1011 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0111 row0120 row0210 row1011 row1020 row1101 row1110 row1200 row2010 row2100
  grind (splits := 256) only

end QRTrees
