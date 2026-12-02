import RawThree

import TwoRules

namespace QRTrees

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0300 k a (d-1) b c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0102 row0300 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0300 k a (d-1) b c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0102 row0300 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0003 row0102 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0003 row0102 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0030 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0012 row0030 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0030 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0012 row0030 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_1221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : b=a+1) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2000 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0300 k a (d-1) b c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0102 row0300 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2001 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0300 k a (d-1) b c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0102 row0300 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2010 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0003 row0102 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2011 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2020 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold ExactTwo.S row0003 row0102 row1002 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2021 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+0) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0102 k a (c-1) b d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1101 k a (c-1) b d)) := by
  unfold row0003 row0102 row1002 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2100 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0030 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2101 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0012 row0030 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2110 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2111 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2120 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2121 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : c=b+1) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2200 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0012 row0030 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2201 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+0) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0030 k a b (d-1) c) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0012 row0030 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2210 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2211 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : d=c+1) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2220 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : a=0) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (ExactTwo.S d k b c) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold ExactTwo.S row0003 row0012 row0102 row1002 row1011 row1101
  grind (splits := 256) only

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1002_2221 (k a b c d : ℤ) (h0 : 5 ≤ k) (h1 : k%2=1) (h2 : 0 ≤ a) (h3 : d ≤ k) (h4 : 1 ≤ a) (h5 : a+2 ≤ b) (h6 : b+2 ≤ c) (h7 : c+2 ≤ d) :
    row1002 k a b c d ↔ ¬((row0102 k a (b-1) c d) ∨ (row0012 k a b (c-1) d) ∨ (row0003 k a b c (d-1)) ∨ (row2001 k (a-1) b c d) ∨ (row1101 k a (b-1) c d) ∨ (row1011 k a b (c-1) d)) := by
  unfold row0003 row0012 row0102 row1002 row1011 row1101 row2001
  obtain ⟨K,rfl⟩ : ∃ K : ℤ, k=2*K+1 := ⟨k/2,by omega⟩
  obtain ⟨A,ha⟩ : ∃ A : ℤ, a=2*A ∨ a=2*A+1 := ⟨a/2,by omega⟩
  obtain ⟨B,hb⟩ : ∃ B : ℤ, b=2*B ∨ b=2*B+1 := ⟨b/2,by omega⟩
  obtain ⟨C,hc⟩ : ∃ C : ℤ, c=2*C ∨ c=2*C+1 := ⟨c/2,by omega⟩
  obtain ⟨D,hd⟩ : ∃ D : ℤ, d=2*D ∨ d=2*D+1 := ⟨d/2,by omega⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    grind (splits := 1000) (liaSteps := 20000) only

end QRTrees
