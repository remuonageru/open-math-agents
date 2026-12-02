import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row1200 k (d-1) a b c)) := by
  unfold row1200 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row1200 k (d-1) a b c)) := by
  unfold row1200 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row1200 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row1200 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row1200 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row1200 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2100 k a (d-1) b c)) := by
  unfold row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2100 k a (d-1) b c)) := by
  unfold row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2010 k a b (d-1) c)) := by
  unfold row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3000_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row3000 k a b c d ↔ ¬((row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d) ∨ (row2001 k a b c (d-1))) := by
  unfold row2001 row2010 row2100 row3000
  grind (splits := 256) only

end QRTrees
