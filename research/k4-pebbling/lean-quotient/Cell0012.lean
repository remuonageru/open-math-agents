import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (ExactTwo.C k a b c) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (ExactTwo.S d k a b)) := by
  unfold ExactTwo.C ExactTwo.S row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row3000 k (d-1) a b c) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row2001 k (c-1) a b d)) := by
  unfold row0012 row1002 row1011 row2001 row3000
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (ExactTwo.S d k a b)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row2001 k (c-1) a b d)) := by
  unfold row0003 row0012 row1002 row1011 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (ExactTwo.S d k a b)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row2001 k (c-1) a b d)) := by
  unfold row0003 row0012 row1002 row1011 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (ExactTwo.C d a c k) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (ExactTwo.S c d a k) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row1002 k (b-1) a c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row1011 k (b-1) a c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0300 k a (d-1) b c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0102 row0111 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0300 k a (d-1) b c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0012 row0102 row0111 row0201 row0300 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0102 row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0003 row0012 row0102 row0111 row0201 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0102 row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0003 row0012 row0102 row0111 row0201 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0300 k a (d-1) b c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0102 row0111 row0201 row0300
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0300 k a (d-1) b c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0012 row0102 row0111 row0201 row0300 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0102 row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0003 row0012 row0102 row0111 row0201 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0102 row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d)) := by
  unfold row0003 row0012 row0102 row0111 row0201 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0012 row0021 row0030 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0030 k a b (d-1) c) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0012 row0021 row0030 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((ExactTwo.C d b c k) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S c d b k) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold ExactTwo.C ExactTwo.S row0003 row0012 row0021 row0102 row0111
  obtain ⟨K,rfl⟩ : ∃ K : ℤ, k=2*K+1 := ⟨k/2,by omega⟩
  obtain ⟨A,ha⟩ : ∃ A : ℤ, a=2*A ∨ a=2*A+1 := ⟨a/2,by omega⟩
  obtain ⟨B,hb⟩ : ∃ B : ℤ, b=2*B ∨ b=2*B+1 := ⟨b/2,by omega⟩
  obtain ⟨C,hc⟩ : ∃ C : ℤ, c=2*C ∨ c=2*C+1 := ⟨c/2,by omega⟩
  obtain ⟨D,hd⟩ : ∃ D : ℤ, d=2*D ∨ d=2*D+1 := ⟨d/2,by omega⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    grind (splits := 1000) (liaSteps := 20000) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0012_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0012 k a b c d ↔ ¬((row1002 k (a-1) b c d) ∨ (row0102 k a (b-1) c d) ∨ (row0003 k a b c (d-1)) ∨ (row1011 k (a-1) b c d) ∨ (row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d)) := by
  unfold row0003 row0012 row0021 row0102 row0111 row1002 row1011
  obtain ⟨K,rfl⟩ : ∃ K : ℤ, k=2*K+1 := ⟨k/2,by omega⟩
  obtain ⟨A,ha⟩ : ∃ A : ℤ, a=2*A ∨ a=2*A+1 := ⟨a/2,by omega⟩
  obtain ⟨B,hb⟩ : ∃ B : ℤ, b=2*B ∨ b=2*B+1 := ⟨b/2,by omega⟩
  obtain ⟨C,hc⟩ : ∃ C : ℤ, c=2*C ∨ c=2*C+1 := ⟨c/2,by omega⟩
  obtain ⟨D,hd⟩ : ∃ D : ℤ, d=2*D ∨ d=2*D+1 := ⟨d/2,by omega⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    grind (splits := 1000) (liaSteps := 20000) only

end QRTrees
