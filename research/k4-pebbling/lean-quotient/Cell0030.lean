import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold ExactTwo.C row0012 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0012 k a b (d-1) c)) := by
  unfold row0012 row0030 row0120 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold ExactTwo.C row0021 row0030 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0030_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0030 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0021 k a b c (d-1))) := by
  unfold row0021 row0030 row0120 row1020
  grind (splits := 256) only

end QRTrees
