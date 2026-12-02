import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S d k a b) ∨ (ExactTwo.S c k a b) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (ExactTwo.S b k a c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (ExactTwo.S b k a d)) := by
  unfold ExactTwo.S row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row2001 k (c-1) a b d) ∨ (row2001 k (d-1) a b c) ∨ (row1011 k (a-1) c b d) ∨ (row2001 k (b-1) a c d) ∨ (row2001 k (d-1) a c b) ∨ (row1011 k (a-1) d b c) ∨ (row2001 k (b-1) a d c) ∨ (row2001 k (c-1) a d b)) := by
  unfold row0111 row1011 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S d k a b) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (ExactTwo.S b k a d)) := by
  unfold ExactTwo.S row0012 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row2001 k (c-1) a b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row2001 k (b-1) a c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row2010 k (c-1) a b d)) := by
  unfold row0012 row0111 row1011 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (ExactTwo.S d k a b) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (ExactTwo.S b k a d)) := by
  unfold ExactTwo.S row0012 row0111
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row2001 k (c-1) a b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row2001 k (b-1) a c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row2010 k (c-1) a b d)) := by
  unfold row0012 row0111 row1011 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row2001 k (b-1) a d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row1011 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row1011 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row2001 k (b-1) a d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row1011 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (ExactTwo.S d k a c) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (ExactTwo.S c k a d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row2001 k (b-1) a c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row2010 k (b-1) a c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row1011 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0201 k a (d-1) c b) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0201 k a (c-1) d b)) := by
  unfold ExactTwo.S row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0201 k a (d-1) c b) ∨ (row1011 k (a-1) d b c) ∨ (row0201 k a (b-1) d c) ∨ (row0201 k a (c-1) d b)) := by
  unfold row0111 row0201 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row0210 row1011 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row0210 row1011 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row0201 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row0201 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0201 k a (d-1) c b) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0201 k a (c-1) d b)) := by
  unfold ExactTwo.S row0111 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0201 k a (d-1) c b) ∨ (row1011 k (a-1) d b c) ∨ (row0201 k a (b-1) d c) ∨ (row0201 k a (c-1) d b)) := by
  unfold row0111 row0201 row1011
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row0210 row1011 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row1011 k (a-1) c b d) ∨ (row0201 k a (b-1) c d) ∨ (row0012 k a c b (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0210 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row0210 row1011 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row0201 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S b c d k) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row0120 row0201
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0120 k a b (d-1) c) ∨ (row1101 k (a-1) b d c) ∨ (row0201 k a (b-1) d c) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0021 row0111 row0120 row0201 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((ExactTwo.S c d b k) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S b d c k) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S b c d k) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0102 row0111 row0120 row0201 row0210
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0111_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row0111 k a b c d ↔ ¬((row1011 k (a-1) b c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row1101 k (a-1) b c d) ∨ (row0201 k a (b-1) c d) ∨ (row0102 k a b c (d-1)) ∨ (row1110 k (a-1) b c d) ∨ (row0210 k a (b-1) c d) ∨ (row0120 k a b (c-1) d)) := by
  unfold row0012 row0021 row0102 row0111 row0120 row0201 row0210 row1011 row1101 row1110
  grind (splits := 256) only

end QRTrees
