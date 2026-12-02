import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.C ExactTwo.S row0120 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0120 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0120 row0201 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row1101 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0120 row0201 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row1101 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.C ExactTwo.S row0210 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0210 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0201 row0210 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row1101 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((ExactTwo.C k a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0201 row0210 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row3000 k (b-1) a c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row1101 row1110 row1200 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.S row0120 row0300 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0120 row0300 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0120 row0201 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0120 row0201 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.S row0210 row0300 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0210 row0300 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0201 row0210 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0201 row0210 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.S row0120 row0300 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0120 row0300 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0120 row0201 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0120 row0201 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold ExactTwo.S row0210 row0300 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1110 k a b (d-1) c)) := by
  unfold row0210 row0300 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0201 row0210 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold ExactTwo.S row0201 row0210 row0300 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1200_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1200 k a b c d ↔ ¬((row0300 k a (b-1) c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1110 k a b (c-1) d) ∨ (row1101 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1101 row1110 row1200 row2100
  grind (splits := 256) only

end QRTrees
