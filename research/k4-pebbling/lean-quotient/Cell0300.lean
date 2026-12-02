import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold ExactTwo.C row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold row0120 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold ExactTwo.C row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold ExactTwo.C row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold row0120 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold ExactTwo.C row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold ExactTwo.C row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0120 k a (d-1) b c)) := by
  unfold row0120 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0120 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0120 k a (c-1) b d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0120 row0201 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold ExactTwo.C row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0210 k a b (d-1) c)) := by
  unfold row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((ExactTwo.C b c d k) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold ExactTwo.C row0201 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0300_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0300 k a b c d ↔ ¬((row1200 k (a-1) b c d) ∨ (row0210 k a b (c-1) d) ∨ (row0201 k a b c (d-1))) := by
  unfold row0201 row0210 row0300 row1200
  grind (splits := 256) only

end QRTrees
