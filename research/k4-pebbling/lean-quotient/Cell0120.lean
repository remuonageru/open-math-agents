import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C k a b d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row3000 k (c-1) a b d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0111 row0120 row1020 row1110 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (ExactTwo.C k a b d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row3000 k (c-1) a b d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0111 row0120 row1020 row1110 row2010 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row1020 row1110 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0111 row0120 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0111 row0120 row0210 row0300 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0111 row0120 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0111 row0120 row0210 row0300 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0111 row0120 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0300 k a (c-1) b d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0111 row0120 row0210 row0300 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0111 row0120 row0210 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0300 k a (c-1) b d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0111 row0120 row0210 row0300 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0012 k a b (d-1) c) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0012 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((ExactTwo.C c b d k) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold ExactTwo.C ExactTwo.S row0021 row0030 row0111 row0120 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0120_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0120 k a b c d ↔ ¬((row1020 k (a-1) b c d) ∨ (row0030 k a b (c-1) d) ∨ (row0021 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0111 k a b c (d-1))) := by
  unfold row0021 row0030 row0111 row0120 row0210 row1020 row1110
  grind (splits := 256) only

end QRTrees
