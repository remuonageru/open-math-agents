import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1200 k a (d-1) b c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0111 row0201 row1011 row1101 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1200 k a (d-1) b c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0111 row0201 row1011 row1101 row1200 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row1011 row1020 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0021 row0111 row1011 row1020 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row1011 row1020 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0021 row0111 row1011 row1020 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1200 k a (d-1) b c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0111 row0201 row1011 row1101 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0201 k a (d-1) b c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1200 k a (d-1) b c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0111 row0201 row1011 row1101 row1200 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold ExactTwo.S row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0201 k a (c-1) b d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1200 k a (c-1) b d)) := by
  unfold row0012 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row1011 row1020 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0021 row0111 row1011 row1020 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S c k b d) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0021 row0111 row1011 row1020 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0021 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1020 k a b (d-1) c) ∨ (row2001 k (a-1) b d c) ∨ (row1101 k a (b-1) d c) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0021 row0111 row1011 row1020 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S c k b d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1011_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1011 k a b c d ↔ ¬((row0111 k a (b-1) c d) ∨ (row0021 k a b (c-1) d) ∨ (row0012 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1002 k a b c (d-1)) ∨ (row2010 k (a-1) b c d) ∨ (row1110 k a (b-1) c d) ∨ (row1020 k a b (c-1) d)) := by
  unfold row0012 row0021 row0111 row1002 row1011 row1020 row1101 row1110 row2001 row2010
  grind (splits := 256) only

end QRTrees
