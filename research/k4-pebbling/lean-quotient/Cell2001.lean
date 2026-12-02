import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1200 k a (d-1) b c) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold ExactTwo.C row1101 row1200 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1200 k a (d-1) b c) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold row1101 row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold ExactTwo.C row1002 row1101 row1200 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold row1002 row1101 row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold ExactTwo.C row1002 row1101 row1200 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row1200 k (c-1) a b d)) := by
  unfold row1002 row1101 row1200 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1011 row1020 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1011 row1020 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1011 row1020 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1011 row1020 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row1200 k (b-1) a c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row1200 row2001 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1200 k a (d-1) b c) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold ExactTwo.C row1101 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1200 k a (d-1) b c) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold row1101 row1200 row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold ExactTwo.C row1002 row1101 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold row1002 row1101 row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold ExactTwo.C row1002 row1101 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2100 k a (c-1) b d)) := by
  unfold row1002 row1101 row2001 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1011 row1020 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1011 row1020 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1011 row1020 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1011 row1020 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.C k b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold ExactTwo.C row1002 row1011 row1101 row2001 row2010 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2001_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row2001 k a b c d ↔ ¬((row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row3000 k (a-1) b c d) ∨ (row2100 k a (b-1) c d) ∨ (row2010 k a b (c-1) d)) := by
  unfold row1002 row1011 row1101 row2001 row2010 row2100 row3000
  grind (splits := 256) only

end QRTrees
