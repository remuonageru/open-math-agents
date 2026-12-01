import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1

import Mathlib

/-!
# A nonzero radial boundary value for the prime correlation series

The defining Ramanujan estimates give absolute convergence for Re(s)>1.
On the positive radial ray the exponential of the correlation series admits a
continuous logarithm. A nonzero limit at the endpoint then forces that
logarithm to converge on a short final interval. Together with the sparse
Abelian comparison this establishes the sharp prime correlation bound under
the existing diagonal normality hypothesis. -/

namespace SelbergTransfer
open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators

lemma corr_as_sum (F G : SelbergSeries) (x : ℕ) :
    primeCorrelation F G x = ∑ n ∈ Finset.range (x+1),
      if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0 := by
  classical
  simp [primeCorrelation, Finset.sum_filter]

lemma diagonal_re (F : SelbergSeries) (x : ℕ) :
    (primeCorrelation F F x).re = ∑ n ∈ Finset.range (x+1),
      if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0 := by
  rw [corr_as_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    rfl
  · rfl

lemma sum_shell {A : Type*} [AddCommGroup A] (f : ℕ → A) {x y : ℕ} (hxy : x ≤ y) :
    ∑ n ∈ Finset.Ioc x y, f n =
      (∑ n ∈ Finset.range (y+1), f n) - ∑ n ∈ Finset.range (x+1), f n := by
  have h : Finset.range (x+1) ⊆ Finset.range (y+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_sdiff_eq_sub h]
  congr 1
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
  omega

lemma mixed_mass (F G : SelbergSeries) (I : Finset ℕ) :
    (∑ n ∈ I, ‖if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0‖) ≤
      (∑ n ∈ I, if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) +
      (∑ n ∈ I, if n.Prime then ‖G.coefficient n‖^2 / (n:ℝ) else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs
  · rw [norm_div, norm_mul, norm_star, Complex.norm_natCast, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (‖F.coefficient n‖-‖G.coefficient n‖),
      mul_nonneg (norm_nonneg (F.coefficient n)) (norm_nonneg (G.coefficient n))]
  · simp

/-- Normality on primitive functions bounds prime square-mass in every interval (x,x²]. -/
lemma shell_of_normality (F : SelbergSeries) (C : ℝ)
    (bound : ∀ x : ℕ, 2 ≤ x →
      ‖primeCorrelation F F x - (Real.log (Real.log x) : ℂ)‖ ≤ C) :
    ∀ x : ℕ, 2 ≤ x →
      (∑ n ∈ Finset.Ioc x (x^2), if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0)
        ≤ 2*C + Real.log 2 := by
  intro x hx
  have hx₁ : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hlog := Real.log_pos hx₁
  have hx₂ : 2 ≤ x^2 := by nlinarith
  have lo := (Complex.abs_re_le_norm _).trans (bound x hx)
  have hi := (Complex.abs_re_le_norm _).trans (bound (x^2) hx₂)
  rw [Complex.sub_re, Complex.ofReal_re] at lo hi
  have he : Real.log (Real.log ((x^2:ℕ):ℝ)) = Real.log 2 + Real.log (Real.log x) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hlog.ne']
  rw [he] at hi
  rw [sum_shell _ (by nlinarith : x ≤ x^2), ← diagonal_re, ← diagonal_re]
  linarith [(abs_le.mp hi).2, (abs_le.mp lo).1]

end SelbergTransfer

/-! A quantitative comparison of Dirichlet-Abel means and sharp partial sums
when the total variation in each multiplicative interval (x,x²] is bounded. -/

namespace SelbergAbel

open Finset

def X (j : ℕ) : ℕ := 2^(2^j)

lemma X_zero : X 0=2 := by decide

lemma X_succ (j : ℕ) : X (j+1) = X j ^ 2 := by
  simp only [X,pow_succ (2:ℕ) j,pow_mul]

lemma X_two (j : ℕ) : 2 ≤ X j := by
  induction j with
  | zero => rw [X_zero]
  | succ j ih => rw [X_succ]; nlinarith

lemma X_lt (j : ℕ) : X j < X (j+1) := by
  rw [X_succ]
  have h := X_two j
  nlinarith

lemma X_mono : Monotone X := (strictMono_nat_of_lt_succ X_lt).monotone

lemma le_X (j : ℕ) : j≤X j := by
  induction j with
  | zero => omega
  | succ j ih => have := X_lt j; omega

def pre {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) : E :=
  ∑ r ∈ range (n+1), f r

lemma pre_split {E : Type*} [AddCommMonoid E] (f : ℕ → E) {a b : ℕ} (h : a≤b) :
    pre f b = pre f a + ∑ r ∈ Ioc a b, f r := by
  have eqs : range (b+1) = range (a+1) ∪ Ioc a b := by
    ext i
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have dj : Disjoint (range (a+1)) (Ioc a b) := by
    rw [disjoint_left]
    intro i hi hin
    have := mem_range.mp hi
    have := (mem_Ioc.mp hin).1
    omega
  simp only [pre,eqs,sum_union dj]

/-- Sum an error with geometrically decaying shell bounds to either side of j. -/
theorem sum_error_blocks (f : ℕ → ℝ) (j : ℕ) (B K : ℝ) (hK : 0≤K)
    (hf : ∀ n, 0≤f n) (base : pre f 2≤B)
    (before : ∀ k, k<j → (∑ n ∈ Ioc (X k) (X (k+1)),f n) ≤
      K*(2:ℝ)^(k+1)/(2:ℝ)^j)
    (after : ∀ t : ℕ, (∑ n ∈ Ioc (X (j+t)) (X (j+t+1)),f n) ≤ K*(1/2:ℝ)^t) :
    Summable f ∧ (∑' n, f n)≤B+4*K := by
  have near (k : ℕ) (hk : k≤j) :
      pre f (X k) ≤ B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j := by
    induction k with
    | zero => simpa [X_zero] using base
    | succ k ih =>
      rw [pre_split f (X_lt k).le]
      calc
        _ ≤ (B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j)+K*(2:ℝ)^(k+1)/(2:ℝ)^j :=
          add_le_add (ih (by omega)) (before k (by omega))
        _ = _ := by rw [pow_succ]; ring
  have center : pre f (X j) ≤ B+2*K := by
    apply (near j le_rfl).trans
    gcongr
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mpr
    nlinarith
  have far (t : ℕ) : pre f (X (j+t)) ≤ B+2*K+2*K*(1-(1/2:ℝ)^t) := by
    induction t with
    | zero => simpa using center
    | succ t ih =>
      rw [Nat.add_succ,pre_split f (X_lt (j+t)).le]
      calc
        _ ≤ (B+2*K+2*K*(1-(1/2:ℝ)^t))+K*(1/2:ℝ)^t := add_le_add ih (after t)
        _ = _ := by rw [pow_succ]; ring
  have cap (s : Finset ℕ) : (∑ n∈s,f n) ≤ B+4*K := by
    let t := s.sup id
    have sub : s ⊆ range (X (j+t)+1) := by
      intro n hn
      have h₁ : n≤t := le_sup (f:=id) hn
      have h₂ := le_X (j+t)
      exact mem_range.mpr (by omega)
    apply (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => hf n)).trans
    apply (far t).trans
    have hpos : 0≤K*(1/2:ℝ)^t := by positivity
    nlinarith
  exact ⟨summable_of_sum_le hf cap,Real.tsum_le_of_sum_le hf cap⟩

end SelbergAbel

noncomputable section

namespace SelbergAbel

open Finset

def ratio (j n : ℕ) : ℝ := Real.log n / Real.log (X j)

def weight (j n : ℕ) : ℝ := Real.exp (-ratio j n)

def delta (j n : ℕ) : ℝ := weight j n - (if n≤X j then 1 else 0)

def mass (b : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ x : ℕ, 2≤x → (∑ n ∈ Ioc x (x^2), ‖b n‖)≤K

lemma log_X (j : ℕ) : Real.log (X j) = (2:ℝ)^j * Real.log 2 := by
  simp [X,Real.log_pow]

lemma log_X_pos (j : ℕ) : 0 < Real.log (X j) := by
  rw [log_X]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

lemma ratio_nonneg (j n : ℕ) : 0 ≤ ratio j n :=
  div_nonneg (Real.log_natCast_nonneg _) (log_X_pos _).le

lemma weight_le_one (j n : ℕ) : weight j n ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ratio_nonneg _ _))

lemma ratio_X (j k : ℕ) : ratio j (X k) = (2:ℝ)^k / 2^j := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [ratio,log_X,log_X]
  field_simp

lemma ratio_mono {j m n : ℕ} (hm : 0 < m) (hmn : m≤n) : ratio j m ≤ ratio j n := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) (log_X_pos _).le

lemma delta_before {j k n : ℕ} (hk : k<j) (hn : n ∈ Ioc (X k) (X (k+1))) :
    |delta j n| ≤ (2:ℝ)^(k+1)/2^j := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hpos : 0<n := by have := X_two k; omega
  have hcut := hn₂.trans (X_mono (show k+1≤j by omega))
  rw [delta,if_pos hcut,abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
  calc
    _ ≤ ratio j n := by
      have := Real.add_one_le_exp (-ratio j n)
      unfold weight
      linarith
    _ ≤ ratio j (X (k+1)) := ratio_mono hpos hn₂
    _ = _ := ratio_X _ _

lemma delta_after {j t n : ℕ} (hn : n ∈ Ioc (X (j+t)) (X (j+t+1))) :
    |delta j n| ≤ (1/2:ℝ)^t := by
  obtain ⟨hn₁,_⟩ := mem_Ioc.mp hn
  have hcut : ¬ n≤X j := by have := X_mono (show j≤j+t by omega); omega
  have hratio : (2:ℝ)^t ≤ ratio j n := by
    calc
      _ = ratio j (X (j+t)) := by rw [ratio_X,pow_add]; field_simp
      _ ≤ ratio j n := ratio_mono (by have := X_two (j+t); omega) hn₁.le
  rw [delta,if_neg hcut,sub_zero,weight,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    one_div,inv_pow]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp (ratio j n)]

lemma block_bound (b : ℕ → ℂ) {K q : ℝ} (hm : mass b K) (j k : ℕ) (hq : 0≤q)
    (he : ∀ n ∈ Ioc (X k) (X (k+1)), |delta j n|≤q) :
    (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * |delta j n|) ≤ K*q := by
  calc
    _ ≤ ∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * q :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (he n hn) (norm_nonneg _)
    _ = (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖) * q := (sum_mul ..).symm
    _ ≤ K*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      simpa only [X_succ] using hm (X k) (X_two k)

/-- The discrepancy of the Abel weights from the cutoff is absolutely summable
against every sequence with uniformly bounded shell mass. -/
theorem absolute_error (b : ℕ → ℂ) (h0 : b 0=0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖b n‖ * |delta j n|) ∧
    (∑' n, ‖b n‖ * |delta j n|) ≤ ‖b 2‖+4*K := by
  have hK : 0≤K := (sum_nonneg (fun n _ => norm_nonneg _)).trans (hm 2 le_rfl)
  apply sum_error_blocks _ j _ _ hK (fun n => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · have d1 : delta j 1 = 0 := by
      simp [delta,weight,ratio,show 1≤X j by have := X_two j; omega]
    have d2 : |delta j 2| ≤ 1 := by
      rw [delta,if_pos (X_two j),abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
      have h : 0 < weight j 2 := Real.exp_pos _
      linarith
    simpa [pre,sum_range_succ,h0,d1] using
      (mul_le_mul_of_nonneg_left d2 (norm_nonneg (b 2)))
  · intro k hk
    calc
      _ ≤ K * ((2:ℝ)^(k+1)/2^j) := block_bound b hm j k (by positivity)
        (fun _ hn => delta_before hk hn)
      _ = _ := by ring
  · intro t
    exact block_bound b hm j (j+t) (by positivity) (fun _ hn => delta_after hn)

end SelbergAbel
end

noncomputable section

namespace SelbergAbel

open Finset

def weighted (b : ℕ → ℂ) (j n : ℕ) : ℂ := (weight j n : ℂ) * b n

def cut (b : ℕ → ℂ) (N n : ℕ) : ℂ := if n≤N then b n else 0

def diff (b : ℕ → ℂ) (j n : ℕ) : ℂ := (delta j n : ℂ) * b n

lemma cut_zero (b : ℕ → ℂ) {N n : ℕ} (hn : n ∉ range (N+1)) : cut b N n = 0 := by
  rw [cut,if_neg]
  have := mem_range.not.mp hn
  omega

lemma cut_sum (b : ℕ → ℂ) (N : ℕ) : HasSum (cut b N) (pre b N) := by
  have hs : HasSum (cut b N) (∑ n ∈ range (N+1), cut b N n) :=
    hasSum_sum_of_ne_finset_zero (f:=cut b N) (s:=range (N+1)) (fun _ => cut_zero b)
  convert hs using 1
  exact sum_congr rfl (fun n h => by rw [cut,if_pos (by have := mem_range.mp h; omega)])

lemma weighted_eq (b : ℕ → ℂ) (j n : ℕ) :
    weighted b j n = diff b j n + cut b (X j) n := by
  by_cases h : n≤X j
  · simp [weighted,diff,delta,cut,h]
    ring
  · simp [weighted,diff,delta,cut,h]

lemma norm_diff (b : ℕ → ℂ) (j n : ℕ) : ‖diff b j n‖ = ‖b n‖*|delta j n| := by
  rw [diff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]

/-- At each double-exponential cutoff, the Abel sum converges absolutely and
differs from the sharp sum by a uniform constant. -/
theorem abel_difference (b : ℕ → ℂ) (h0 : b 0 = 0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖weighted b j n‖) ∧
    ‖(∑' n, weighted b j n) - pre b (X j)‖ ≤ ‖b 2‖ + 4*K := by
  obtain ⟨hs, bound⟩ := absolute_error b h0 hm j
  have H : Summable (fun n => ‖diff b j n‖) := by simpa only [norm_diff] using hs
  have C := cut_sum b (X j)
  have Cn : Summable (fun n => ‖cut b (X j) n‖) :=
    summable_of_ne_finset_zero (s:=range (X j+1)) (fun _ hn => by rw [cut_zero b hn,norm_zero])
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [weighted_eq]; exact norm_add_le _ _) (H.add Cn)
  · simp_rw [weighted_eq]
    rw [H.of_norm.tsum_add C.summable,C.tsum_eq,add_sub_cancel_right]
    exact (norm_tsum_le_tsum_norm H).trans (by simpa only [norm_diff] using bound)

lemma exists_shell {N : ℕ} (hN : 2≤N) : ∃ j, X j≤N ∧ N<X (j+1) := by
  have hex : ∃ j, N < X (j+1) := ⟨N, (Nat.lt_succ_self _).trans_le (le_X _)⟩
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  cases hk : k with
  | zero => simpa only [X_zero] using hN
  | succ t =>
    have u : t<k := by omega
    exact le_of_not_gt (Nat.find_min hex u)

/-- Bounded Abel means along the sparse sequence control the sharp sums
at every integer N≥2. -/
theorem bounded_sharp (b : ℕ → ℂ) (h0 : b 0=0) {K M : ℝ} (hm : mass b K)
    (hM : ∀ j, ‖∑' n, weighted b j n‖ ≤ M) {N : ℕ} (hN : 2≤N) :
    ‖pre b N‖ ≤ M + ‖b 2‖ + 5*K := by
  obtain ⟨j,h₁,h₂⟩ := exists_shell hN
  have bd := (abel_difference b h0 hm j).2
  have center : ‖pre b (X j)‖ ≤ M + (‖b 2‖+4*K) := by
    let A := ∑' n, weighted b j n
    calc
      _ = ‖A - (A-pre b (X j))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A‖ + ‖A-pre b (X j)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hM j) bd
  have tail : ‖∑ n ∈ Ioc (X j) N, b n‖ ≤ K := by
    calc
      _ ≤ ∑ n ∈ Ioc (X j) N, ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc (X j) (X (j+1)), ‖b n‖ := sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right h₂.le) (fun _ _ _ => norm_nonneg _)
      _ ≤ K := by simpa only [X_succ] using hm (X j) (X_two _)
  rw [pre_split b h₁]
  exact (norm_add_le _ _).trans ((add_le_add center tail).trans (by linarith))


end SelbergAbel
end

noncomputable section

namespace SelbergAbel

open OMA.S_wp_selberg_s_orthogonality_conjecture
open Finset

/-- The real Dirichlet abscissae, regarded as complex numbers in dirichletTerm. -/
def sigma (j : ℕ) : ℂ := 1 + ((1 / Real.log (X j) : ℝ) : ℂ)

def primeProduct (F G : SelbergSeries) (n : ℕ) : ℂ :=
  if n.Prime then F.coefficient n * star (G.coefficient n) else 0

def primeTerm (F G : SelbergSeries) (n : ℕ) : ℂ :=
  if n.Prime then F.coefficient n * star (G.coefficient n) / (n : ℂ) else 0

def diagonalShells : Prop :=
  ∀ F : SelbergSeries, Primitive F → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
    (∑ n ∈ Ioc x (x^2), if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) ≤ K

/-- Boundedness in the right half-plane along a sequence decreasing to one. -/
def primeDirichletBound : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
    ∃ C : ℝ, ∀ j : ℕ, ‖∑' n : ℕ, dirichletTerm (primeProduct F G) n (sigma j)‖ ≤ C

lemma sigma_gt_one (j : ℕ) : 1 < (sigma j).re := by
  simp only [sigma,Complex.add_re,Complex.one_re,Complex.ofReal_re,lt_add_iff_pos_right]
  exact one_div_pos.mpr (log_X_pos j)

lemma weight_cpow {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (weight j n : ℂ) = ((n:ℂ) ^ ((1 / Real.log (X j) : ℝ) : ℂ))⁻¹ := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow pos.le, ← Complex.ofReal_inv]
  congr 1
  rw [weight,ratio,Real.rpow_def_of_pos pos,Real.exp_neg]
  rw [mul_one_div]

lemma weighted_dirichlet (F G : SelbergSeries) (j n : ℕ) :
    weighted (primeTerm F G) j n = dirichletTerm (primeProduct F G) n (sigma j) := by
  by_cases h : n.Prime
  · have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
    rw [weighted,weight_cpow h.pos,primeTerm,if_pos h,dirichletTerm,primeProduct,
      if_pos h,sigma,Complex.cpow_add _ _ hn,Complex.cpow_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp [weighted,primeTerm,dirichletTerm,primeProduct,h]

lemma mixed_shells (F G : SelbergSeries) (hF : Primitive F) (hG : Primitive G)
    (shells : diagonalShells) : ∃ K : ℝ, mass (primeTerm F G) K := by
  obtain ⟨KF, f⟩ := shells F hF
  obtain ⟨KG, g⟩ := shells G hG
  exact ⟨KF+KG, fun x hx =>
    (SelbergTransfer.mixed_mass F G _).trans (add_le_add (f x hx) (g x hx))⟩

lemma absolute_primeDirichlet (shells : diagonalShells) (F G : SelbergSeries)
    (hF : Primitive F) (hG : Primitive G) (j : ℕ) :
    Summable (fun n : ℕ => ‖dirichletTerm (primeProduct F G) n (sigma j)‖) := by
  obtain ⟨_,hm⟩ := mixed_shells F G hF hG shells
  simpa only [weighted_dirichlet] using
    (abel_difference _ (by simp [primeTerm]) hm j).1

lemma pre_primeTerm (F G : SelbergSeries) (N : ℕ) :
    pre (primeTerm F G) N = primeCorrelation F G N :=
  (SelbergTransfer.corr_as_sum F G N).symm

/-- Under diagonal shell bounds, sharp orthogonality is equivalent to bounded
prime Dirichlet correlations along the specified real abscissae. -/
theorem dirichlet_iff_orthogonality (shells : diagonalShells) :
    primeDirichletBound ↔ OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 := by
  constructor
  · intro H F G hF hG hFG
    obtain ⟨K,hm⟩ := mixed_shells F G hF hG shells
    obtain ⟨M,hM⟩ := H F G hF hG hFG
    refine ⟨M+‖primeTerm F G 2‖+5*K,fun N hN => ?_⟩
    rw [← pre_primeTerm]
    exact bounded_sharp _ (by simp [primeTerm]) hm
      (by simpa only [weighted_dirichlet] using hM) hN
  · intro H F G hF hG hFG
    obtain ⟨K,hm⟩ := mixed_shells F G hF hG shells
    obtain ⟨M,hM⟩ := H F G hF hG hFG
    refine ⟨M+(‖primeTerm F G 2‖+4*K),fun j => ?_⟩
    let A := ∑' n, weighted (primeTerm F G) j n
    let S := pre (primeTerm F G) (X j)
    have hS : ‖S‖ ≤ M := by simpa only [S,pre_primeTerm] using hM (X j) (X_two j)
    have hd : ‖A-S‖ ≤ ‖primeTerm F G 2‖+4*K :=
      (abel_difference _ (by simp [primeTerm]) hm j).2
    calc
      _ = ‖A‖ := by simp only [A,weighted_dirichlet]
      _ = ‖S + (A-S)‖ := by rw [add_sub_cancel]
      _ ≤ ‖S‖+‖A-S‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hS hd


end SelbergAbel
end

namespace SelbergAbel

open OMA.S_wp_selberg_s_orthogonality_conjecture

/-- The defining Ramanujan bounds suffice for absolute convergence throughout
the open half-plane, including all sparse evaluation points. -/
theorem summable_prime_dirichlet (F G : SelbergSeries) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖dirichletTerm (primeProduct F G) n s‖) := by
  let ε := (s.re - 1) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨A,hA,H⟩ := F.ramanujan ε hε
  obtain ⟨B,hB,J⟩ := G.ramanujan ε hε
  have hp : ε+ε-s.re < -1 := by dsimp [ε]; linarith
  have summ := (Real.summable_nat_rpow.mpr hp).mul_left (A*B)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ summ
  intro n
  by_cases hn : n.Prime
  · have hx : 0 < (n:ℝ) := by exact_mod_cast hn.pos
    rw [dirichletTerm,primeProduct,if_pos hn,norm_div,norm_mul,norm_star,
      Complex.norm_natCast_cpow_of_pos hn.pos]
    calc
      _ ≤ (A*(n:ℝ)^ε) * (B*(n:ℝ)^ε) / (n:ℝ)^s.re :=
        div_le_div_of_nonneg_right (mul_le_mul (H n hn.pos) (J n hn.pos)
          (norm_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg hx.le _))) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [Real.rpow_sub hx,Real.rpow_add hx]; ring
  · simp only [dirichletTerm,primeProduct,if_neg hn,zero_div,norm_zero]
    exact mul_nonneg (mul_nonneg hA.le hB.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)


end SelbergAbel

open Filter Set
open scoped Topology

namespace SelbergBoundary

/-- A nonzero finite radial limit of exp(A) gives an actual finite radial limit of A
provided A is continuous on the positive ray. This controls the winding ambiguity. -/
theorem log_lift {A : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hA : ContinuousOn A (Ioi 0)) (he : Tendsto (fun t => Complex.exp (A t)) (𝓝[>] 0) (𝓝 z)) :
    ∃ l : ℂ, Tendsto A (𝓝[>] 0) (𝓝 l) := by
  let w (t : ℝ) := Complex.exp (A t) / z
  have hw : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    simpa [w,hz] using he.div_const z
  have hevent : ∀ᶠ t in 𝓝[>] 0, w t ∈ Complex.slitPlane :=
    hw (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  change 0 < d at hd
  let D (t : ℝ) := A t - Complex.log (w t)
  have hcont : ContinuousOn D (Ioo 0 d) := by
    apply (hA.mono Ioo_subset_Ioi_self).sub
    have hwcont : ContinuousOn w (Ioo 0 d) :=
      (Complex.continuous_exp.comp_continuousOn (hA.mono Ioo_subset_Ioi_self)).div_const _
    exact fun t ht => (continuousAt_clog (hsub ht)).comp_continuousWithinAt (hwcont t ht)
  have hmap : MapsTo D (Ioo 0 d) (Complex.exp ⁻¹' {z}) := by
    intro t _
    change Complex.exp (A t-Complex.log (w t)) = z
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hz)]
    field_simp
  have hf := Complex.isCoveringMapOn_exp z (Set.mem_compl_singleton_iff.mpr hz)
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {z}) :=
    isDiscrete_iff_discreteTopology.mpr hf.discreteTopology_fiber
  have mid : d/2 ∈ Ioo (0:ℝ) d := ⟨by linarith,by linarith⟩
  have eq : ∀ t ∈ Ioo (0:ℝ) d, D t = D (d/2) :=
    fun t ht => isPreconnected_Ioo.constant_of_mapsTo hdisc hcont hmap ht mid
  have hlt : Tendsto (fun t => Complex.log (w t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hw
  refine ⟨D (d/2), ?_⟩
  have hh := tendsto_const_nhds (x:=D (d/2)) |>.add hlt
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  have heq := eq t ht
  dsimp [D] at heq ⊢
  linear_combination -heq

end SelbergBoundary

namespace SelbergAbel
open Filter Set OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped Topology
noncomputable section

def radial (F G : SelbergSeries) (t : ℝ) : ℂ := LSeries (primeProduct F G) (1+(t:ℂ))

theorem term_agrees (F G : SelbergSeries) (s : ℂ) (n : ℕ) :
    LSeries.term (primeProduct F G) s n=dirichletTerm (primeProduct F G) n s := by
  by_cases h : n=0
  · subst n; simp [dirichletTerm,primeProduct,Nat.not_prime_zero]
  · simp [LSeries.term,dirichletTerm,h]

theorem radial_continuous (F G : SelbergSeries) : ContinuousOn (radial F G) (Ioi 0) := by
  have ab : LSeries.abscissaOfAbsConv (primeProduct F G) ≤ (1:ℝ) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    change Summable (LSeries.term _ (y:ℂ))
    simpa only [funext (term_agrees F G (y:ℂ))] using
      (summable_prime_dirichlet F G (s:=(y:ℂ)) (by simpa using hy)).of_norm
  intro x hx
  have hab : LSeries.abscissaOfAbsConv (primeProduct F G) < (1+(x:ℂ)).re := by
    apply lt_of_le_of_lt ab
    change (1:EReal)< ((1+x:ℝ):EReal)
    exact_mod_cast (show (1:ℝ)<1+x by exact lt_add_of_pos_right _ hx)
  have hmap : Continuous (fun t : ℝ => (1:ℂ)+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
  exact (LSeries_hasDerivAt hab).continuousAt.comp_continuousWithinAt (f:=fun t : ℝ => (1:ℂ)+(t:ℂ))
    hmap.continuousWithinAt

theorem sample_tends : Tendsto (fun j : ℕ => 1 / Real.log (X j)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).atTop_mul_const
        (Real.log_pos (show (1:ℝ)<2 by norm_num))
    simpa only [one_div,log_X,Function.comp_def] using tendsto_inv_atTop_zero.comp hh
  · exact Filter.Eventually.of_forall fun j => one_div_pos.mpr (log_X_pos j)

/-- A finite, nonzero radial boundary value of the mixed prime Euler exponential suffices. -/
theorem bound_of_euler_limit (F G : SelbergSeries) {z : ℂ} (hz : z ≠ 0)
    (lim : Tendsto (fun t => Complex.exp (radial F G t)) (𝓝[>] 0) (𝓝 z)) :
    ∃ M : ℝ, ∀ j : ℕ, ‖∑' n : ℕ, dirichletTerm (primeProduct F G) n (sigma j)‖ ≤ M := by
  obtain ⟨l,hl⟩ := SelbergBoundary.log_lift hz (radial_continuous F G) lim
  have hseq := hl.comp sample_tends
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ hseq).exists_norm_le
  refine ⟨M,fun j => ?_⟩
  have U := hM _ (mem_range_self j)
  change ‖∑' n, LSeries.term (primeProduct F G) (sigma j) n‖ ≤ M at U
  simpa only [term_agrees] using U

end
end SelbergAbel

namespace SelbergTransfer
open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators
/-- The local positive square-mass condition needed for unsmoothing is already a
consequence of the primitive case of the sibling hypothesis on diagonal normality. -/
lemma mass_from_sibling (h : OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H1) :
    ∀ F : SelbergSeries, Primitive F → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
      (∑ n ∈ Finset.Ioc x (x^2), if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) ≤ K := by
  intro F hF
  obtain ⟨m,C,hm,hC⟩ := h F
  obtain rfl := hm hF
  exact ⟨_, shell_of_normality F C (by simpa using hC)⟩


end SelbergTransfer

namespace SelbergAbel
open Filter Set OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped Topology

theorem orthogonality_of_radial_boundary
    (diagonal : OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H1)
    (boundary : ∀ F G : SelbergSeries, Primitive F → Primitive G →
      ¬sameSeries F.value G.value → ∃ z : ℂ, z ≠ 0 ∧
        Tendsto (fun t => Complex.exp (radial F G t)) (𝓝[>] 0) (𝓝 z)) :
    OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 := by
  apply (dirichlet_iff_orthogonality (SelbergTransfer.mass_from_sibling diagonal)).mp
  intro F G hF hG distinct
  obtain ⟨z,hz,hlim⟩ := boundary F G hF hG distinct
  exact bound_of_euler_limit F G hz hlim

end SelbergAbel
#print axioms SelbergAbel.orthogonality_of_radial_boundary
