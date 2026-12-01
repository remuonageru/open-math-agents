import TwoRules
namespace ExactTwo
set_option maxHeartbeats 300000 in
theorem Sleaf60 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : (x ≤ a)) (b5 : ((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a > 0) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (x < y) = False := eq_false (by omega)
  have t3 : (x > 0) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : (y < x) = False := eq_false (by omega)
  have t6 : (y > 0) = False := eq_false (by omega)
  have t7 : (y ≤ a) = True := eq_true (by omega)
  have t8 : ((b - 1) < x) = False := eq_false (by omega)
  have t9 : ((b - 1) < y) = False := eq_false (by omega)
  have t10 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t11 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t12 : (x = (b - 1)) = False := eq_false (by omega)
  have t13 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t14 : (y = (b - 1)) = False := eq_false (by omega)
  have t15 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t16 : (((b - 1) + 2) ≤ a) = False := eq_false (by omega)
  have t17 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf61 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : (x ≤ a)) (b5 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (a ≤ y) = True := eq_true (by omega)
  have t2 : (b > 0) = True := eq_true (by omega)
  have t3 : (b ≤ x) = False := eq_false (by omega)
  have t4 : (x ≤ a) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf62 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : ¬(x ≤ a)) (b5 : ((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = x) = False := eq_false (by omega)
  have t1 : (a = y) = False := eq_false (by omega)
  have t2 : (a > 0) = False := eq_false (by omega)
  have t3 : (b > 0) = True := eq_true (by omega)
  have t4 : (x < y) = False := eq_false (by omega)
  have t5 : (x ≤ a) = False := eq_false (by omega)
  have t6 : (x ≤ b) = True := eq_true (by omega)
  have t7 : (y < x) = False := eq_false (by omega)
  have t8 : (y ≤ a) = False := eq_false (by omega)
  have t9 : (y ≤ b) = True := eq_true (by omega)
  have t10 : ((y + 2) ≤ b) = True := eq_true (by omega)
  have t11 : ((y - x) ≤ a) = True := eq_true (by omega)
  have t12 : (b ≤ (x - 1)) = False := eq_false (by omega)
  have t13 : (b ≤ (y - 1)) = False := eq_false (by omega)
  have t14 : (x = (b - 1)) = False := eq_false (by omega)
  have t15 : (x ≤ (b - 1)) = True := eq_true (by omega)
  have t16 : (y = (b - 1)) = False := eq_false (by omega)
  have t17 : (y ≤ (b - 1)) = True := eq_true (by omega)
  have t18 : (((b - 1) + 2) ≤ x) = False := eq_false (by omega)
  have t19 : (((b - 1) + 2) ≤ y) = False := eq_false (by omega)
  have t20 : ((x - a) ≤ (y - 1)) = False := eq_false (by omega)
  have t21 : ((y - a) ≤ (x - 1)) = False := eq_false (by omega)
  have t22 : ((((a + x) + y) % 2) = 0) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
set_option maxHeartbeats 300000 in
theorem Sleaf63 (k x y a b : ℤ) (d0 : (x ≥ 0)) (d1 : (y ≥ 0)) (d2 : (a ≥ 0)) (d3 : (b ≥ 0)) (d4 : (x ≤ k)) (d5 : (y ≤ k)) (d6 : (a ≤ k)) (d7 : (b ≤ k)) (d8 : (x ≤ y)) (d9 : (a ≤ b)) (b0 : ¬(a = b)) (b1 : ¬(a > 0)) (b2 : ¬(b ≤ x)) (b3 : ¬(x < y)) (b4 : ¬(x ≤ a)) (b5 : ¬((y + 2) ≤ b)) : S x y a b ↔ ¬SW k x y a b := by
  have t0 : (a = b) = False := eq_false (by omega)
  have t1 : (b > 0) = True := eq_true (by omega)
  have t2 : (b ≤ x) = False := eq_false (by omega)
  have t3 : (x ≤ a) = False := eq_false (by omega)
  have t4 : (x ≤ y) = True := eq_true (by omega)
  have t5 : ((y + 2) ≤ b) = False := eq_false (by omega)
  have t6 : (y = (b - 1)) = True := eq_true (by omega)
  have t7 : (y ≤ (b - 1)) = True := eq_true (by omega)
  simp only [C,S,SI,CI,CW,SW,toPassive,toActive,Solo,min_def,max_def,t0,t1,t2,t3,t4,t5,t6,t7,if_true,if_false,ite_self,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,not_true_eq_false,not_false_eq_true,iff_self]
end ExactTwo
