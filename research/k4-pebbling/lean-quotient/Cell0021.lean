import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (ExactTwo.C k a b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row3000 k (c-1) a b d)) := by
  unfold row0012 row0021 row1011 row1020 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (ExactTwo.C k a b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row3000 k (c-1) a b d)) := by
  unfold row0012 row0021 row1011 row1020 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (ExactTwo.C c a d k) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row1020 k (b-1) a c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0111 row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold row0012 row0021 row0111 row0120 row0300 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0111 row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold row0012 row0021 row0111 row0120 row0300 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0111 row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold row0012 row0021 row0111 row0120 row0300 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0111 row0120 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0300 k a (c-1) b d)) := by
  unfold row0012 row0021 row0111 row0120 row0300 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.C c b d k) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0021_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0021 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0012 k a b c (d-1)) ∨ (row1020 k (a-1) b c d) ∨ (row0120 k a (b-1) c d) ∨ (row0030 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0111 row0120 row1011 row1020
  grind (splits := 256) only

end QRTrees
