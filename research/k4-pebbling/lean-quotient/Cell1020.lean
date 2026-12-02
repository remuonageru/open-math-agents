import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0120 row0300 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0120 row0300 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0120 row0300 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0120 row0300 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0120 row0300 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0120 row0300 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0120 row0300 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0120 row0300 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0012 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0012 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold ExactTwo.S row0021 row0030 row0120 row1011 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1020_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1020 k a b c d ↔ ¬((row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1011 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1011 row1020 row1110 row2010
  grind (splits := 256) only

end QRTrees
