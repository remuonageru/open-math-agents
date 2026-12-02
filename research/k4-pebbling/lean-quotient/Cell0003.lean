import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (ExactTwo.C d a b k)) := by
  unfold ExactTwo.C row0003
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row1002 k (c-1) a b d)) := by
  unfold row0003 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (ExactTwo.C d a b k)) := by
  unfold ExactTwo.C row0003
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row1002 k (c-1) a b d)) := by
  unfold row0003 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (ExactTwo.C d a b k)) := by
  unfold ExactTwo.C row0003
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row1002 k (c-1) a b d)) := by
  unfold row0003 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold ExactTwo.C row0003 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold ExactTwo.C row0003 row0012 row0102
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0003_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0003 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002
  grind (splits := 256) only

end QRTrees
