import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0120 k b a (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0120 k b a (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0120 k b a (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0120 k b a (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((ExactTwo.S d k a c) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (ExactTwo.S a k c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row1101 row1110
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_0221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+0) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row2001 k (b-1) a c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row0111 k b a (c-1) d) ∨ (row0102 k b a c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row2100 k (b-1) a c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row1101 row1110 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0120 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1020 k a b (d-1) c) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0111 row0120 row0201 row1011 row1020 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (ExactTwo.S b k c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold ExactTwo.S row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1101_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1101 k a b c d ↔ ¬((row0201 k a (b-1) c d) ∨ (row0111 k a b (c-1) d) ∨ (row0102 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1011 k a b (c-1) d) ∨ (row1002 k a b c (d-1)) ∨ (row2100 k (a-1) b c d) ∨ (row1200 k a (b-1) c d) ∨ (row1110 k a b (c-1) d)) := by
  unfold row0102 row0111 row0201 row1002 row1011 row1101 row1110 row1200 row2001 row2100
  grind (splits := 256) only

end QRTrees
