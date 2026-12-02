import OMAStatements.S_wp_selberg_s_orthogonality_conjecture

import Mathlib

/-!
# Mixed Euler products and Selberg prime orthogonality

This self-contained file includes the earlier diagonal/off-diagonal split,
Abel unsmoothing and diagonal shell bound. The new results begin with the
mixed prime-power estimates and extend through the conditional root theorem.
The upstream problem statement appears under OMAStatements. Its conjecture is
used only to specify the type of the final theorem.
-/

section

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1

open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators Topology

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ F : SelbergSeries, ∃ (m : ℤ) (C : ℝ), (Primitive F → m = 1) ∧ ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F F x - (m : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤ C)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value → ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F G x‖ ≤ C)

theorem main : H1 → H2 → type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1

end

section

/-!
# Unsmoothing Selberg's off-diagonal prime correlation
For Xⱼ = 2^(2^j), let sⱼ = 1 + 1/log Xⱼ. At these real parameters > 1 the
mixed prime Dirichlet series is absolutely convergent. A uniform bound on these
sparse values suffices if the diagonal square mass on (x,x²] is bounded.

H1 follows from the primitive diagonal normality conjecture in the sibling step:
the main term changes by exactly log 2 on (x,x²]. H3 is an abstract Tauberian
lemma with an independent kernel-checked companion proof. Thus the open
analytic estimate is H2 once the sibling diagonal estimate is available.
-/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1
open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators

/-- A consequence of diagonal normality on each multiplicative shell. -/
def H1 : Prop := ∀ F : SelbergSeries, Primitive F → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
  (∑ n ∈ Finset.Ioc x (x^2), if n.Prime then ‖F.coefficient n‖^2 / (n:ℝ) else 0) ≤ K

/-- Uniform boundedness at one sequence of interior points tending to one. -/
def H2 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    ∃ M : ℝ, ∀ j : ℕ,
      let X : ℕ := 2^(2^j)
      ‖∑' n : ℕ, (Real.exp (-(Real.log n / Real.log X)) : ℂ) *
        (if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0)‖ ≤ M

/-- A general quantitative passage from absolutely weighted interior sums to sharp partial sums. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℂ) (K M : ℝ), b 0 = 0 →
    (∀ x : ℕ, 2 ≤ x → (∑ n ∈ Finset.Ioc x (x^2), ‖b n‖) ≤ K) →
    (∀ j : ℕ, let X : ℕ := 2^(2^j)
      ‖∑' n : ℕ, (Real.exp (-(Real.log n / Real.log X)) : ℂ) * b n‖ ≤ M) →
    ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Finset.range (N+1), b n‖ ≤ M + ‖b 2‖ + 5*K

lemma corr_as_sum (F G : SelbergSeries) (x : ℕ) :
    primeCorrelation F G x = ∑ n ∈ Finset.range (x+1),
      if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0 := by
  classical
  simp [primeCorrelation, Finset.sum_filter]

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

theorem main : H1 → H2 → H3 → OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 := by
  intro localMass abelBound unsmooth F G hF hG hFG
  obtain ⟨KF, boundF⟩ := localMass F hF
  obtain ⟨KG, boundG⟩ := localMass G hG
  obtain ⟨M, boundM⟩ := abelBound F G hF hG hFG
  let b (n : ℕ) : ℂ := if n.Prime then F.coefficient n * star (G.coefficient n) / (n:ℂ) else 0
  have h0 : b 0 = 0 := by simp [b]
  have mass (x : ℕ) (hx : 2 ≤ x) : ∑ n ∈ Finset.Ioc x (x^2), ‖b n‖ ≤ KF+KG :=
    (mixed_mass F G _).trans (add_le_add (boundF x hx) (boundG x hx))
  have h := unsmooth b (KF+KG) M h0 mass boundM
  exact ⟨_, by simpa only [corr_as_sum, b] using h⟩

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1

end

section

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

end

section

namespace SelbergLocalLog

/-- The principal-logarithm Taylor remainder on the closed half unit disk. -/
theorem norm_log_sub_self_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hr : ‖z‖ < 1 := lt_of_le_of_lt hz one_half_lt_one
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  apply (Complex.norm_log_one_add_sub_self_le hr).trans
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

/-- The uniform square majorant controls both the absolute convergence and the
norm of the sum of all the logarithmic corrections. -/
theorem sum_log_remainder {ι : Type*} (u : ι → ℂ) (w : ι → ℝ)
    (hw : Summable (fun i => w i ^ 2)) (hu : ∀ i, ‖u i‖ ≤ w i)
    (half : ∀ i, ‖u i‖ ≤ 1 / 2) :
    Summable (fun i => ‖Complex.log (1 + u i) - u i‖) ∧
    ‖∑' i, (Complex.log (1 + u i) - u i)‖ ≤ ∑' i, w i ^ 2 := by
  have major (i : ι) : ‖Complex.log (1 + u i) - u i‖ ≤ w i ^ 2 :=
    (norm_log_sub_self_half (half i)).trans (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) major hw,
    tsum_of_norm_bounded hw.hasSum major⟩

/-- A square majorant independent of the parameter gives continuous logarithm
correction by the Weierstrass test. -/
theorem continuousOn_log_remainder {ι X : Type*} [TopologicalSpace X]
    (D : Set X) (u : ι → X → ℂ) (w : ι → ℝ)
    (hc : ∀ i, ContinuousOn (u i) D) (hw : Summable (fun i => w i ^ 2))
    (hu : ∀ i, ∀ x ∈ D, ‖u i x‖ ≤ w i) (half : ∀ i, ∀ x ∈ D, ‖u i x‖ ≤ 1 / 2) :
    ContinuousOn (fun x => ∑' i, (Complex.log (1 + u i x) - u i x)) D := by
  apply continuousOn_tsum _ hw
  · intro i x hx
    exact (norm_log_sub_self_half (half i x hx)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hu i x hx) 2)
  · intro i
    apply ContinuousOn.sub _ (hc i)
    intro x hx
    have h : ContinuousWithinAt (fun t => 1 + u i t) D x :=
      (continuousOn_const.add (hc i)) x hx
    exact h.clog (Complex.mem_slitPlane_of_norm_lt_one
      (lt_of_le_of_lt (half i x hx) one_half_lt_one))

end SelbergLocalLog

end

section

open Filter Set
open scoped Topology

namespace SelbergLocalLog

/-- The sampling points in the open Euler half-plane tend to the boundary from the right. -/
noncomputable def sample (j : ℕ) : ℝ := 1 / Real.log (((2 ^ (2 ^ j) : ℕ) : ℝ))

theorem sample_pos (j : ℕ) : 0 < sample j := by
  apply one_div_pos.mpr
  apply Real.log_pos
  exact_mod_cast (Nat.one_lt_pow (by positivity : 2 ^ j ≠ 0) (by decide : 1 < 2))

theorem sample_tendsto : Tendsto sample atTop (𝓝[>] (0 : ℝ)) := by
  have pow2 : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have x : Tendsto (fun j : ℕ => ((2 ^ (2 ^ j) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (pow2.comp pow2)
  unfold sample
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp x)

/-- A continuous logarithmic branch with nonzero exponential limit stays bounded
on every sequence converging to zero through the positive ray. -/
theorem bounded_on_samples {B : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hB : ContinuousOn B (Ioi 0))
    (he : Tendsto (fun t => Complex.exp (B t)) (𝓝[>] 0) (𝓝 z))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) : ∃ M : ℝ, ∀ j, ‖B (t j)‖ ≤ M := by
  obtain ⟨b,hb⟩ := SelbergBoundary.log_lift hz hB he
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto (fun j => B (t j)) (hb.comp ht)).exists_norm_le
  exact ⟨M,fun j => hM _ ⟨j,rfl⟩⟩

theorem bounded_on_sparse {B : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hB : ContinuousOn B (Ioi 0))
    (he : Tendsto (fun t => Complex.exp (B t)) (𝓝[>] 0) (𝓝 z)) :
    ∃ M : ℝ, ∀ j, ‖B (sample j)‖ ≤ M :=
  bounded_on_samples hz hB he sample_tendsto

/-- Adding a uniformly bounded error to a lifted logarithm preserves the sparse estimate. -/
theorem bounded_of_log_comparison {B A : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hB : ContinuousOn B (Ioi 0))
    (he : Tendsto (fun t => Complex.exp (B t)) (𝓝[>] 0) (𝓝 z))
    {C : ℝ} (err : ∀ j, ‖A (sample j) - B (sample j)‖ ≤ C) :
    ∃ M : ℝ, ∀ j, ‖A (sample j)‖ ≤ M := by
  obtain ⟨M,h⟩ := bounded_on_sparse hz hB he
  refine ⟨C+M,fun j => ?_⟩
  calc ‖A (sample j)‖ = ‖(A (sample j) - B (sample j)) + B (sample j)‖ := by rw [sub_add_cancel]
       _ ≤ C+M := norm_add_le_of_le (err j) (h j)

end SelbergLocalLog

end

section

namespace SelbergLocalLog

/-- The sample exponent reproduces the exponential smoothing in the sparse
Selberg hypothesis, including its denominator n. -/
theorem sample_weight (n j : ℕ) (hn : 0<n) :
    (n : ℝ) ^ (-(1 + sample j)) =
      Real.exp (-(Real.log n / Real.log (((2^(2^j) : ℕ) : ℝ)))) / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show -(1 + sample j) = -sample j + (-1) by ring, Real.rpow_add hp,
    Real.rpow_neg_one, Real.rpow_def_of_pos hp, div_eq_mul_inv]
  congr 2
  dsimp only [sample]
  ring

end SelbergLocalLog

end

section

namespace SelbergLocalLog
open Set

/-- A summable error in each linear term can be combined with the quadratic
logarithm remainder before summing the Euler logarithms. -/
theorem log_sum_difference {ι : Type*} (u v : ι → ℂ) (a b : ι → ℝ)
    (hv : Summable v) (ha : Summable (fun i => a i ^ 2)) (hb : Summable b)
    (bound : ∀ i, ‖u i‖ ≤ a i) (half : ∀ i, ‖u i‖ ≤ 1/2)
    (tail : ∀ i, ‖u i - v i‖ ≤ b i) :
    Summable (fun i => Complex.log (1 + u i)) ∧
    ‖(∑' i, Complex.log (1 + u i)) - ∑' i, v i‖ ≤ (∑' i, a i ^ 2) + ∑' i, b i := by
  have major (i : ι) : ‖Complex.log (1 + u i) - v i‖ ≤ a i ^ 2 + b i := by
    calc ‖Complex.log (1 + u i) - v i‖
       = ‖(Complex.log (1 + u i) - u i) + (u i - v i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ a i ^ 2 + b i := norm_add_le_of_le
        ((norm_log_sub_self_half (half i)).trans (pow_le_pow_left₀ (norm_nonneg _) (bound i) 2)) (tail i)
  have h : Summable (fun i => Complex.log (1 + u i) - v i) := (ha.add hb).of_norm_bounded major
  have hlog : Summable (fun i => Complex.log (1 + u i)) :=
    (h.add hv).congr (fun i => sub_add_cancel ..)
  refine ⟨hlog,?_⟩
  rw [← hlog.tsum_sub hv, ← ha.tsum_add hb]
  exact tsum_of_norm_bounded (ha.add hb).hasSum major

/-- It suffices to have a summable majorant for each smaller positive exponent.
This allows the first-order Dirichlet series to diverge at the boundary. -/
theorem continuousOn_pos_tsum {ι : Type*} {f : ι → ℝ → ℂ}
    (hc : ∀ i, ContinuousOn (f i) (Ioi 0))
    (major : ∀ s : ℝ, 0<s → ∃ g : ι → ℝ, Summable g ∧ ∀ i t, s≤t → ‖f i t‖≤g i) :
    ContinuousOn (fun t => ∑' i, f i t) (Ioi 0) := by
  intro x hx
  change 0<x at hx
  obtain ⟨g,hg,dom⟩ := major (x/2) (by positivity)
  have H : ContinuousOn (fun t => ∑' i, f i t) (Ioi (x/2)) := by
    apply continuousOn_tsum _ hg
    · intro i t ht
      exact dom i t (le_of_lt ht)
    · intro i
      apply (hc i).mono
      exact fun t ht => lt_trans (by positivity : 0 < x / 2) ht
  exact (H.continuousAt (isOpen_Ioi.mem_nhds (by change x/2<x;linarith))).continuousWithinAt

/-- The first-order sum and the logarithmic Euler product differ by a uniformly
bounded term. The square summability and tail bounds may be uniform even when v
itself converges only at positive exponents. -/
theorem exp_log_sum_eq_product {ι : Type*} (u : ι → ℂ)
    (hu : Summable (fun i => Complex.log (1 + u i))) (half : ∀ i, ‖u i‖≤1/2) :
    Complex.exp (∑' i, Complex.log (1 + u i)) = ∏' i, (1 + u i) := by
  apply Complex.cexp_tsum_eq_tprod _ hu
  intro i
  exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
    (lt_of_le_of_lt (half i) one_half_lt_one))

end SelbergLocalLog

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open Set Filter
open scoped Topology BigOperators

noncomputable def mixed (F G : SelbergSeries) (n : ℕ) : ℂ :=
  F.coefficient n * star (G.coefficient n)

/-- Coefficientwise Rankin--Selberg Dirichlet term at the real point 1+t. -/
noncomputable def term (F G : SelbergSeries) (n : ℕ) (t : ℝ) : ℂ :=
  mixed F G n * Complex.ofReal ((n:ℝ) ^ (-(1+t)))

noncomputable def tail (F G : SelbergSeries) (p : ℕ) (t : ℝ) : ℂ :=
  ∑' j : ℕ, term F G (p^(j+2)) t

noncomputable def increment (F G : SelbergSeries) (p : ℕ) (t : ℝ) : ℂ :=
  term F G p t + tail F G p t

noncomputable def ratio (p : ℕ) := (p:ℝ)^(-(3/4:ℝ))

lemma ratio_nonneg (p : ℕ) : 0 ≤ ratio p := Real.rpow_nonneg (by positivity) _
lemma ratio_two_lt : ratio 2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
lemma ratio_le_two {p : ℕ} (hp : 2 ≤ p) : ratio p ≤ ratio 2 := by
  apply Real.rpow_le_rpow_of_nonpos (by norm_num)
  · exact_mod_cast hp
  · norm_num

lemma ratio_sq (p : ℕ) : (ratio p)^2 = (p:ℝ)^(-(3/2:ℝ)) := by
  rw [ratio,←Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma summable_ratio_sq : Summable (fun p : ℕ => (ratio p)^2) := by
  simp_rw [ratio_sq]
  exact Real.summable_nat_rpow.mpr (by norm_num)

lemma mixed_weight_bound (F G : SelbergSeries) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ), 1≤n → ∀ t : ℝ, ‖term F G n t‖ ≤ C * (n:ℝ)^(2*ε-(1+t)) := by
  obtain ⟨A,hA,f⟩ := F.ramanujan ε hε
  obtain ⟨B,hB,g⟩ := G.ramanujan ε hε
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro n hn t
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have u : 2*ε-(1+t) = (ε+ε) + (-(1+t)) := by ring
  have M := mul_le_mul (f n hn) (g n hn) (norm_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg hp.le _))
  simp only [term,mixed,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _),u,Real.rpow_add hp]
  calc
    _ ≤ (A*(n:ℝ)^ε)*(B*(n:ℝ)^ε)*(n:ℝ)^(-(1+t)) :=
        mul_le_mul_of_nonneg_right M (Real.rpow_nonneg hp.le _)
    _ = _ := by ring

/-- Unconditional Ramanujan majorant uniform from the boundary to the right. -/
theorem uniform_majorant (F G : SelbergSeries) :
    ∃ C : ℝ, 0<C ∧ ∀ (p j : ℕ), 2≤p → ∀ t : ℝ, 0≤t →
      ‖term F G (p^j) t‖ ≤ C*(ratio p)^j := by
  obtain ⟨C,hC,h⟩ := mixed_weight_bound F G (ε:=1/8) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro p j hp t ht
  have hp1 : 1≤p^j := Nat.one_le_pow j p (by omega)
  have h1 : (1:ℝ)≤(p^j:ℕ) := by exact_mod_cast hp1
  apply (h _ hp1 t).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ ≤ ((p^j:ℕ):ℝ)^(-(3/4:ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (ratio p)^j := by
      rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),mul_comm,
        Real.rpow_mul_natCast (by positivity),ratio]

lemma local_geo (r : ℝ) (h0 : 0≤r) (hlt : r<1) (C : ℝ) :
    Summable (fun j : ℕ => C*r^(j+2)) ∧
    (∑' j : ℕ, C*r^(j+2)) = C*r^2*(1-r)⁻¹ := by
  have s:=summable_geometric_of_lt_one h0 hlt
  have E : (fun j : ℕ => C*r^(j+2)) = fun j : ℕ => (C*r^2)*r^j := by
    funext j; rw [pow_add];ring
  rw [E]
  exact ⟨s.mul_left _,by rw [s.tsum_mul_left,tsum_geometric_of_lt_one h0 hlt]⟩

lemma continuous_term (F G : SelbergSeries) {n : ℕ} (hn : 0<n) : Continuous (term F G n) := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold term
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    ((Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id).neg))

/-- Local tails are absolutely convergent, including at t=0, and continuous there. -/
theorem tail_control (F G : SelbergSeries) {C : ℝ} (hC : 0<C)
    (h : ∀ p j : ℕ, 2≤p → ∀ t : ℝ, 0≤t → ‖term F G (p^j) t‖ ≤ C*(ratio p)^j)
    {p : ℕ} (hp : 2≤p) :
    ContinuousOn (tail F G p) (Ici 0) ∧
    ∀ t : ℝ, 0≤t → Summable (fun j : ℕ => ‖term F G (p^(j+2)) t‖) ∧
      ‖tail F G p t‖ ≤ (C*(1-ratio 2)⁻¹)*(ratio p)^2 := by
  obtain ⟨S,T⟩ := local_geo (ratio p) (ratio_nonneg _) ((ratio_le_two hp).trans_lt ratio_two_lt) C
  constructor
  · apply continuousOn_tsum (u:=fun j : ℕ => C*(ratio p)^(j+2))
    · intro j
      exact (continuous_term _ _ (pow_pos (by omega) _)).continuousOn
    · exact S
    · intro j t ht
      exact h _ _ hp _ ht
  · intro t ht
    have mk (j : ℕ) := h p (j+2) hp t ht
    have Sn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) mk S
    refine ⟨Sn, (norm_tsum_le_tsum_norm Sn).trans ((Sn.tsum_le_tsum mk S).trans ?_)⟩
    rw [T,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact inv_anti₀ (sub_pos.mpr ratio_two_lt) (sub_le_sub_left (ratio_le_two hp) 1)

theorem factor_eq_tsum (F G : SelbergSeries) {p : ℕ} (hp : 2≤p) {t : ℝ} (ht : 0≤t) :
    1+increment F G p t = ∑' j : ℕ, term F G (p^j) t := by
  obtain ⟨C,hC,H⟩:=uniform_majorant F G
  have S := (tail_control F G hC H hp).2 t ht
  have all : Summable (fun j : ℕ => term F G (p^j) t) :=
    (summable_nat_add_iff 2).mp S.1.of_norm
  have one : term F G 1 t = 1 := by simp [term,mixed,F.normalized,G.normalized]
  simpa [increment,tail,Finset.sum_range_succ,one,add_assoc] using all.sum_add_tsum_nat_add 2

end SelbergMixed

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog

/-- The prime contribution to the smoothed mixed Dirichlet series at 1+t. -/
noncomputable def primeSeries (F G : SelbergSeries) (t : ℝ) : ℂ :=
  ∑' p : ℕ, if p.Prime then term F G p t else 0

/-- At the double-exponential sampling points the Dirichlet prime series is
literally the weighted prime series in the official reduced hypothesis. -/
theorem primeSeries_sample_eq (F G : SelbergSeries) (j : ℕ) :
    primeSeries F G (sample j) =
      let X : ℕ := 2^(2^j)
      ∑' p : ℕ, (Real.exp (-(Real.log p / Real.log X)) : ℂ) *
        (if p.Prime then F.coefficient p * star (G.coefficient p) / (p : ℂ) else 0) := by
  dsimp only [primeSeries]
  apply tsum_congr
  intro p
  by_cases hp : p.Prime
  · simp only [if_pos hp,term,mixed,sample_weight p j hp.pos,Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  · simp [hp]

theorem H2_of_primeSeriesBound
    (bound : ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
      ∃ M : ℝ, ∀ j : ℕ, ‖primeSeries F G (sample j)‖ ≤ M) :
    OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H2 := by
  intro F G hF hG fg
  obtain ⟨M,H⟩ := bound F G hF hG fg
  exact ⟨M,fun j => by simpa only [primeSeries_sample_eq] using H j⟩

end SelbergMixed

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog Set Filter
open scoped Topology BigOperators

/-- The incomplete Euler product uses the genuine coefficientwise local series
at every retained prime. Its first coefficient is the mixed prime coefficient. -/
noncomputable def retained (F G : SelbergSeries) (N p : ℕ) (t : ℝ) : ℂ :=
  if p.Prime ∧ N ≤ p then increment F G p t else 0

noncomputable def eulerLog (F G : SelbergSeries) (N : ℕ) (t : ℝ) : ℂ :=
  ∑' p : ℕ, Complex.log (1+retained F G N p t)

noncomputable def eulerProduct (F G : SelbergSeries) (N : ℕ) (t : ℝ) : ℂ :=
  ∏' p : ℕ, (1+retained F G N p t)

def GoodCutoff (F G : SelbergSeries) (N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → N ≤ p → ∀ t : ℝ, 0≤t → ‖increment F G p t‖ ≤ 1/2

private structure Estimates (F G : SelbergSeries) where
  A : ℝ
  B : ℝ
  ap : 0≤A
  bp : 0≤B
  lin : ∀ p : ℕ, p.Prime → ∀ t : ℝ, 0≤t → ‖term F G p t‖ ≤ A*ratio p
  rest : ∀ p : ℕ, p.Prime → ∀ t : ℝ, 0≤t → ‖tail F G p t‖ ≤ B*(ratio p)^2
  cont : ∀ p : ℕ, p.Prime → ContinuousOn (increment F G p) (Ici 0)

private lemma estimates (F G : SelbergSeries) : Nonempty (Estimates F G) := by
  obtain ⟨A,hA,h⟩ := uniform_majorant F G
  refine ⟨⟨A,A*(1-ratio 2)⁻¹,hA.le,mul_nonneg hA.le (inv_nonneg.mpr (sub_nonneg.mpr ratio_two_lt.le)),?_,?_,?_⟩⟩
  · intro p hp t ht
    simpa only [pow_one] using h p 1 hp.two_le t ht
  · intro p hp t ht
    exact ((tail_control F G hA h hp.two_le).2 t ht).2
  · intro p hp
    exact (continuous_term F G hp.pos).continuousOn.add (tail_control F G hA h hp.two_le).1

private lemma Estimates.inc {F G} (E : Estimates F G) {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0≤t) :
    ‖increment F G p t‖ ≤ (E.A+E.B)*ratio p := by
  apply (norm_add_le _ _).trans
  rw [add_mul]
  have hr := (ratio_le_two hp.two_le).trans ratio_two_lt.le
  have small : (ratio p)^2 ≤ ratio p := by
    have q := mul_nonneg (ratio_nonneg p) (sub_nonneg.mpr hr)
    nlinarith
  exact add_le_add (E.lin _ hp _ ht) ((E.rest _ hp _ ht).trans (mul_le_mul_of_nonneg_left small E.bp))

/-- Deleting a sufficiently long initial segment guarantees a zero-free
half-disk for every remaining local factor, uniformly up to t=0. -/
theorem eventually_goodCutoff (F G : SelbergSeries) : ∃ N₀ : ℕ, ∀ N ≥ N₀, GoodCutoff F G N := by
  obtain ⟨E⟩:=estimates F G
  have tend : Tendsto (fun p : ℕ => (E.A+E.B)*ratio p) atTop (𝓝 0) := by
    have r := (tendsto_rpow_neg_atTop (by norm_num : 0<(3/4:ℝ))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [ratio,Function.comp_def,mul_zero] using (tendsto_const_nhds (x:=E.A+E.B)).mul r
  obtain ⟨N,hN⟩:=eventually_atTop.1 (tend (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  exact ⟨N,fun _ hn p hp hnp _ ht => (E.inc hp ht).trans (le_of_lt (hN p (hn.trans hnp)))⟩

noncomputable def first (F G : SelbergSeries) (p : ℕ) (t : ℝ) : ℂ :=
  if p.Prime then term F G p t else 0

noncomputable def errorTerm (F G : SelbergSeries) (N p : ℕ) (t : ℝ) :=
  Complex.log (1+retained F G N p t)-first F G p t

/-- The correction is defined at the boundary even when the separate prime
correlation and Euler logarithm need not converge there. -/
noncomputable def correction (F G : SelbergSeries) (N : ℕ) (t : ℝ) :=
  ∑' p : ℕ, errorTerm F G N p t

private noncomputable def major {F G : SelbergSeries} (E : Estimates F G) (N p : ℕ) : ℝ :=
  ((E.A+E.B)^2+E.B)*(ratio p)^2 + (if p<N then E.A*ratio p else 0)

private lemma major_sum {F G : SelbergSeries} (E : Estimates F G) (N : ℕ) :
    Summable (major E N) := by
  have S : Summable (fun p : ℕ => if p<N then E.A*ratio p else 0) :=
    summable_of_ne_finset_zero (s:=Finset.range N) (fun i h => if_neg (by simpa using h))
  exact (summable_ratio_sq.mul_left _).add S

private lemma major_dominates {F G : SelbergSeries} (E : Estimates F G) {N : ℕ}
    (good : GoodCutoff F G N) (p : ℕ) (t : ℝ) (ht : 0≤t) :
    ‖errorTerm F G N p t‖ ≤ major E N p := by
  have Cu : 0≤(E.A+E.B)^2+E.B := add_nonneg (sq_nonneg _) E.bp
  have big : 0≤((E.A+E.B)^2+E.B)*(ratio p)^2 := mul_nonneg Cu (sq_nonneg _)
  by_cases hp : p.Prime
  · by_cases cut : N≤p
    · have u := increment F G p t
      have bd := E.inc hp ht
      have b2:= (norm_log_sub_self_half (good p hp cut t ht)).trans (pow_le_pow_left₀ (norm_nonneg _) bd 2)
      have b3:=E.rest p hp t ht
      have eq : Complex.log (1+increment F G p t)-term F G p t =
          (Complex.log (1+increment F G p t)-increment F G p t)+tail F G p t := by
        unfold increment;ring
      simp only [errorTerm,retained,first,if_pos hp,if_pos (And.intro hp cut),major,if_neg (not_lt.mpr cut),add_zero,eq]
      exact (norm_add_le_of_le b2 b3).trans_eq (by ring)
    · have lt := lt_of_not_ge cut
      simpa [errorTerm,retained,first,major,hp,cut,lt] using (E.lin p hp t ht).trans (le_add_of_nonneg_left big)
  · simp [errorTerm,retained,first,hp,major]
    split <;> first | exact add_nonneg big (mul_nonneg E.ap (ratio_nonneg _)) | simpa using big

private lemma error_cont {F G : SelbergSeries} (E : Estimates F G) {N : ℕ}
    (good : GoodCutoff F G N) (p : ℕ) : ContinuousOn (errorTerm F G N p) (Ici 0) := by
  change ContinuousOn (fun t => errorTerm F G N p t) (Ici 0)
  by_cases hp : p.Prime
  · by_cases c : N≤p
    · simp only [errorTerm,retained,first,if_pos hp,if_pos (And.intro hp c)]
      refine ContinuousOn.sub ?_ (continuous_term F G hp.pos).continuousOn
      intro t ht
      exact ((continuousOn_const.add (E.cont p hp)) t ht).clog (Complex.mem_slitPlane_of_norm_lt_one
        ((good p hp c t ht).trans_lt one_half_lt_one))
    · simp only [errorTerm,retained,first,hp,c,and_false,if_false,if_true,add_zero,Complex.log_one,zero_sub]
      exact (continuous_term F G hp.pos).neg.continuousOn
  · simpa [errorTerm,retained,first,hp] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Ici 0))

theorem correction_regular {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) :
    ContinuousOn (correction F G N) (Ici 0) ∧
    ∃ K : ℝ, ∀ t ≥ 0, Summable (fun p : ℕ => ‖errorTerm F G N p t‖) ∧ ‖correction F G N t‖ ≤ K := by
  obtain ⟨E⟩:=estimates F G
  have S:=major_sum E N
  constructor
  · exact continuousOn_tsum (error_cont E good) S (major_dominates E good)
  · refine ⟨∑'p,major E N p,fun t ht => ?_⟩
    have b (p : ℕ) := major_dominates E good p t ht
    exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b S,tsum_of_norm_bounded S.hasSum b⟩

end SelbergMixed

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog Set Filter
open scoped Topology BigOperators

private theorem prime_majorant (F G : SelbergSeries) {s : ℝ} (hs : 0<s) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ p t, s≤t → ‖first F G p t‖ ≤ g p := by
  obtain ⟨C,hC,H⟩:=mixed_weight_bound F G (ε:=s/4) (by positivity)
  let g (p : ℕ) := C*(p:ℝ)^(-(1+s/2))
  refine ⟨g,(Real.summable_nat_rpow.mpr (by linarith : -(1+s/2)< -1)).mul_left C,?_⟩
  intro p t ht
  by_cases hp : p.Prime
  · simp only [first,if_pos hp]
    refine (H p (by have := hp.two_le;omega) t).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (show 1≤p by have := hp.two_le;omega)
    · linarith
  · simp only [first,if_neg hp,norm_zero,g]
    exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)

theorem summable_prime_series (F G : SelbergSeries) {t : ℝ} (ht : 0<t) :
    Summable (fun p : ℕ => ‖first F G p t‖) := by
  obtain ⟨g,hg,H⟩:=prime_majorant F G ht
  exact Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => H p t le_rfl) hg

theorem continuous_primeSeries (F G : SelbergSeries) : ContinuousOn (primeSeries F G) (Ioi 0) := by
  apply continuousOn_pos_tsum (f:=first F G)
  · intro p
    by_cases hp:p.Prime
    · change ContinuousOn (fun t => first F G p t) _
      simpa only [first,if_pos hp] using (continuous_term F G hp.pos).continuousOn (s:=Ioi 0)
    · change ContinuousOn (fun t => first F G p t) _
      simpa only [first,if_neg hp] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Ioi 0))
  · exact fun _ hs => prime_majorant F G hs

theorem eulerLog_summable {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) {t : ℝ} (ht : 0<t) :
    Summable (fun p : ℕ => Complex.log (1+retained F G N p t)) := by
  obtain ⟨_,K,err⟩:=correction_regular good
  have sE:=((err t ht.le).1).of_norm
  have sP:=(summable_prime_series F G ht).of_norm
  exact (sE.add sP).congr (fun p => sub_add_cancel ..)

/-- Absolute convergence permits termwise splitting on the open half-line. -/
theorem eulerLog_eq_add {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) {t : ℝ} (ht : 0<t) :
    eulerLog F G N t = primeSeries F G t+correction F G N t := by
  have L:=eulerLog_summable good ht
  have P:=(summable_prime_series F G ht).of_norm
  have eq:=L.tsum_sub P
  change correction F G N t=eulerLog F G N t-primeSeries F G t at eq
  rw [eq]; abel

theorem exp_eulerLog {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) {t : ℝ} (ht : 0<t) :
    Complex.exp (eulerLog F G N t) = eulerProduct F G N t := by
  apply exp_log_sum_eq_product _ (eulerLog_summable good ht)
  intro p
  by_cases hp:p.Prime ∧ N ≤ p
  · simpa only [retained,if_pos hp] using good p hp.1 hp.2 t ht.le
  · simp [retained,hp]

theorem multipliable_euler {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) {t : ℝ} (ht : 0<t) :
    Multipliable (fun p : ℕ => 1+retained F G N p t) :=
  Complex.multipliable_of_summable_log (eulerLog_summable good ht)

theorem continuous_eulerLog {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) :
    ContinuousOn (eulerLog F G N) (Ioi 0) := by
  exact ((continuous_primeSeries F G).add ((correction_regular good).1.mono Ioi_subset_Ici_self)).congr
    (fun _ ht => eulerLog_eq_add good ht)

theorem eulerLog_difference_bounded {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) :
    ∃ K : ℝ, ∀ t>0, ‖eulerLog F G N t-primeSeries F G t‖ ≤ K := by
  obtain ⟨K,h⟩:=(correction_regular good).2
  refine ⟨K,fun t ht => ?_⟩
  rw [eulerLog_eq_add good ht,add_sub_cancel_left]
  exact (h t ht.le).2

theorem correction_limit {F G : SelbergSeries} {N : ℕ} (good : GoodCutoff F G N) :
    Tendsto (fun t => eulerLog F G N t-primeSeries F G t) (𝓝[>] 0) (𝓝 (correction F G N 0)) := by
  have C : Tendsto (correction F G N) (𝓝[>] 0) (𝓝 (correction F G N 0)) :=
    ((correction_regular good).1 0 (by simp)).mono Ioi_subset_Ici_self
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [eulerLog_eq_add good ht,add_sub_cancel_left]

end SelbergMixed

end

section

namespace SelbergLocalLog
open Filter Set
open scoped Topology

/-- A continuous logarithm differs from the prime series by a correction with a
boundary value. A finite limit of that series is then equivalent to a nonzero
finite limit of the Euler product. -/
theorem nonzero_limit_iff_prime_limit {E L A C : ℝ → ℂ}
    (hL : ContinuousOn L (Ioi 0)) (hC : ContinuousOn C (Ici 0))
    (product : ∀ t>0, E t = Complex.exp (L t))
    (correction : ∀ t>0, L t = A t + C t) :
    (∃ z : ℂ, z ≠ 0 ∧ Tendsto E (𝓝[>] 0) (𝓝 z)) ↔
      ∃ a : ℂ, Tendsto A (𝓝[>] 0) (𝓝 a) := by
  have hc : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) :=
    (hC 0 (by simp)).mono Ioi_subset_Ici_self
  have e : E =ᶠ[𝓝[>] 0] fun t => Complex.exp (L t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using product t ht
  have l : L =ᶠ[𝓝[>] 0] fun t => A t + C t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using correction t ht
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨b,hb⟩ := SelbergBoundary.log_lift hz hL (he.congr' e)
    refine ⟨b-C 0,(hb.sub hc).congr' ?_⟩
    filter_upwards [l] with t ht using (sub_eq_iff_eq_add.mpr ht)
  · rintro ⟨a,ha⟩
    have hl : Tendsto L (𝓝[>] 0) (𝓝 (a+C 0)) := (ha.add hc).congr' l.symm
    exact ⟨_,Complex.exp_ne_zero _,(Complex.continuous_exp.continuousAt.tendsto.comp hl).congr' e.symm⟩

end SelbergLocalLog

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog Set Filter
open scoped Topology

/-- At any sufficiently large cutoff, a finite nonzero boundary value of the
incomplete mixed Euler product is equivalent to a finite complex boundary
value of the smoothed mixed prime sum. -/
theorem product_limit_iff_prime_limit {F G : SelbergSeries} {N : ℕ}
    (good : GoodCutoff F G N) :
    (∃ z : ℂ, z ≠ 0 ∧ Tendsto (eulerProduct F G N) (𝓝[>] 0) (𝓝 z)) ↔
    ∃ a : ℂ, Tendsto (primeSeries F G) (𝓝[>] 0) (𝓝 a) := by
  have hc := (correction_regular good).1
  have hl : ContinuousOn (eulerLog F G N) (Ioi 0) :=
    ((continuous_primeSeries F G).add (hc.mono Ioi_subset_Ici_self)).congr
      (fun t ht => eulerLog_eq_add good ht)
  exact nonzero_limit_iff_prime_limit hl hc
    (fun _ ht => (exp_eulerLog good ht).symm)
    (fun _ ht => eulerLog_eq_add good ht)

theorem primeSeries_bound_of_product_limit {F G : SelbergSeries} {N : ℕ}
    (good : GoodCutoff F G N) {z : ℂ} (hz : z ≠ 0)
    (lim : Tendsto (eulerProduct F G N) (𝓝[>] 0) (𝓝 z)) :
    ∃ M : ℝ, ∀ j, ‖primeSeries F G (sample j)‖ ≤ M := by
  obtain ⟨a,ha⟩ := (product_limit_iff_prime_limit good).mp ⟨z,hz,lim⟩
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto
    (fun j => primeSeries F G (sample j)) (ha.comp sample_tendsto)).exists_norm_le
  exact ⟨M,fun j => hM _ ⟨j,rfl⟩⟩

/-- The unknown product limit may be assumed for arbitrarily large cutoffs.
The Ramanujan estimate then supplies a cutoff with controlled local factors. -/
theorem H2_of_large_cutoff_product_limits
    (boundary : ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
      ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ z : ℂ, z ≠ 0 ∧ Tendsto (eulerProduct F G N) (𝓝[>] 0) (𝓝 z)) :
    OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H2 := by
  apply H2_of_primeSeriesBound
  intro F G hF hG fg
  obtain ⟨N₀,good⟩:=eventually_goodCutoff F G
  obtain ⟨N,hn,z,hz,lim⟩:=boundary F G hF hG fg N₀
  exact primeSeries_bound_of_product_limit (good N hn) hz lim

end SelbergMixed

end

section

namespace SelbergLocalLog
open Filter Set
open scoped Topology

/-- On a final interval the values have modulus bounded above and away from zero
and avoid one ray from the origin. -/
def SlitAnnulus (E : ℝ → ℂ) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∃ a b : ℝ, 0<a ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    a ≤ ‖E t / u‖ ∧ ‖E t / u‖ ≤ b ∧ E t / u ∈ Complex.slitPlane

theorem slitAnnulus_of_limit {E : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (lim : Tendsto E (𝓝[>] 0) (𝓝 z)) : SlitAnnulus E := by
  have hw : Tendsto (fun t => E t/z) (𝓝[>] 0) (𝓝 1) := by simpa [hz] using lim.div_const z
  have hn : Tendsto (fun t => ‖E t/z‖) (𝓝[>] 0) (𝓝 1) := by simpa using hw.norm
  refine ⟨z,hz,1/2,2,by norm_num,?_⟩
  have low := hn.eventually_const_le one_half_lt_one
  have high := hn.eventually_le_const (by norm_num : (1:ℝ)<2)
  exact low.and (high.and (hw (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)))

/-- Radial convergence of the product can be weakened to a bounded annulus
avoiding a ray when the conclusion is boundedness of its continuous logarithm. -/
theorem eventually_bounded_lift_of_slit {B : ℝ → ℂ} (hB : ContinuousOn B (Ioi 0))
    (control : SlitAnnulus (fun t => Complex.exp (B t))) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖B t‖≤M := by
  obtain ⟨u,hu,a,b,ha,ctrl⟩ := control
  obtain ⟨d,hd,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ctrl
  change 0 < d at hd
  let w (t : ℝ) := Complex.exp (B t) / u
  let D (t : ℝ) := B t - Complex.log (w t)
  have slit (t : ℝ) (ht : t∈Ioo 0 d) : w t∈Complex.slitPlane := (sub ht).2.2
  have hcont : ContinuousOn D (Ioo 0 d) := by
    have hw : ContinuousOn w (Ioo 0 d) :=
      (Complex.continuous_exp.comp_continuousOn (hB.mono Ioo_subset_Ioi_self)).div_const _
    exact (hB.mono Ioo_subset_Ioi_self).sub (hw.clog slit)
  have hm : MapsTo D (Ioo 0 d) (Complex.exp ⁻¹' {u}) := by
    intro t ht
    change Complex.exp (B t - Complex.log (w t)) = u
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (slit t ht))]
    dsimp [w]
    field_simp
  have fiber := Complex.isCoveringMapOn_exp u (Set.mem_compl_singleton_iff.mpr hu)
  have disc : IsDiscrete (Complex.exp ⁻¹' {u}) :=
    isDiscrete_iff_discreteTopology.mpr fiber.discreteTopology_fiber
  have mid : d/2 ∈ Ioo (0:ℝ) d := ⟨by linarith,by linarith⟩
  have same (t : ℝ) (ht : t∈Ioo 0 d) : D t=D (d/2) :=
    isPreconnected_Ioo.constant_of_mapsTo disc hcont hm ht mid
  refine ⟨‖D (d/2)‖ + (max |Real.log a| |Real.log b| + Real.pi),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  have m := sub ht
  have lo : Real.log a ≤ Real.log ‖w t‖ := Real.log_le_log ha m.1
  have hi : Real.log ‖w t‖ ≤ Real.log b := Real.log_le_log (ha.trans_le m.1) m.2.1
  have reBound : |(Complex.log (w t)).re| ≤ max |Real.log a| |Real.log b| := by
    rw [Complex.log_re,abs_le]
    exact ⟨by have h := neg_abs_le (Real.log a); linarith [le_max_left |Real.log a| |Real.log b|],
      hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have imBound : |(Complex.log (w t)).im| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le,Complex.log_im_le_pi _⟩
  have logBound := (Complex.norm_le_abs_re_add_abs_im (Complex.log (w t))).trans
    (add_le_add reBound imBound)
  have recover : B t = D (d/2) + Complex.log (w t) := sub_eq_iff_eq_add.mp (same t ht)
  rw [recover]
  exact norm_add_le_of_le le_rfl logBound

theorem bounded_on_sparse_of_slit {B : ℝ → ℂ} (hB : ContinuousOn B (Ioi 0))
    (control : SlitAnnulus (fun t => Complex.exp (B t))) :
    ∃ M : ℝ, ∀ j : ℕ, ‖B (sample j)‖≤M := by
  obtain ⟨M,hM⟩ := eventually_bounded_lift_of_slit hB control
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun j : ℕ => ‖B (sample j)‖) :=
    ⟨M,sample_tendsto hM⟩
  obtain ⟨N,hN⟩ := hb.bddAbove_range
  exact ⟨N,fun j => hN ⟨j,rfl⟩⟩

end SelbergLocalLog

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog Set Filter
open scoped Topology

/-- Every good cutoff has a finite nonzero radial product limit as soon as one
good cutoff does. The limits may differ by the finite Euler factors. -/
theorem good_cutoff_limits_equivalent {F G : SelbergSeries} {N M : ℕ}
    (hN : GoodCutoff F G N) (hM : GoodCutoff F G M) :
    (∃ z : ℂ, z ≠ 0 ∧ Tendsto (eulerProduct F G N) (𝓝[>] 0) (𝓝 z)) ↔
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (eulerProduct F G M) (𝓝[>] 0) (𝓝 w) :=
  (product_limit_iff_prime_limit hN).trans (product_limit_iff_prime_limit hM).symm

/-- The product may oscillate as it approaches the boundary provided it stays
in a bounded annulus and avoids one fixed ray. -/
theorem primeSeries_bound_of_product_slit {F G : SelbergSeries} {N : ℕ}
    (good : GoodCutoff F G N) (control : SlitAnnulus (eulerProduct F G N)) :
    ∃ M : ℝ, ∀ j, ‖primeSeries F G (sample j)‖ ≤ M := by
  have slit : SlitAnnulus (fun t => Complex.exp (eulerLog F G N t)) := by
    obtain ⟨u,hu,a,b,ha,cr⟩ := control
    refine ⟨u,hu,a,b,ha,?_⟩
    filter_upwards [self_mem_nhdsWithin,cr] with t ht hm
    simpa only [exp_eulerLog good ht] using hm
  obtain ⟨K,hK⟩ := bounded_on_sparse_of_slit (continuous_eulerLog good) slit
  obtain ⟨C,hC⟩ := eulerLog_difference_bounded good
  refine ⟨K+C, fun j => ?_⟩
  let t := sample j
  have e : ‖primeSeries F G t - eulerLog F G N t‖ ≤ C := by
    rw [norm_sub_rev];exact hC _ (sample_pos j)
  calc ‖primeSeries F G t‖ = ‖eulerLog F G N t + (primeSeries F G t - eulerLog F G N t)‖ := by rw [add_sub_cancel]
       _ ≤ K+C := norm_add_le_of_le (hK j) e

theorem H2_of_large_cutoff_slit_products
    (boundary : ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
      ∀ N₀ : ℕ, ∃ N ≥ N₀, SlitAnnulus (eulerProduct F G N)) :
    OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H2 := by
  apply H2_of_primeSeriesBound
  intro F G hF hG fg
  obtain ⟨N₀,good⟩:=eventually_goodCutoff F G
  obtain ⟨N,hn,slit⟩:=boundary F G hF hG fg N₀
  exact primeSeries_bound_of_product_slit (good N hn) slit

end SelbergMixed

end

section

open Filter Set
open scoped Topology

namespace SelbergLocalLog

/-- The fixed-ray criterion admits an everywhere bounded real lift whose
exponential has two distinct radial accumulation points. -/
theorem slit_without_radial_limit :
    ∃ B : ℝ → ℂ, ContinuousOn B (Ioi 0) ∧
      SlitAnnulus (fun t => Complex.exp (B t)) ∧
      ¬∃ z : ℂ, Tendsto (fun t => Complex.exp (B t)) (𝓝[>] 0) (𝓝 z) := by
  let B (t : ℝ) : ℂ := (Real.sin t⁻¹ : ℝ)
  refine ⟨B,?_,?_,?_⟩
  · exact Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sin.comp_continuousOn
      (continuousOn_id.inv₀ (fun t ht => ne_of_gt ht)))
  · refine ⟨1,one_ne_zero,Real.exp (-1),Real.exp 1,Real.exp_pos _,Eventually.of_forall (fun t => ?_)⟩
    dsimp [B]
    rw [div_one,← Complex.ofReal_exp,Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨Real.exp_le_exp.mpr (Real.neg_one_le_sin _),Real.exp_le_exp.mpr (Real.sin_le_one _),
      Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos _)⟩
  · rintro ⟨z,hz⟩
    have seq (x : ℝ) : Tendsto (fun n : ℕ => (x+(n:ℝ)*(2*Real.pi))⁻¹) atTop (𝓝[>] 0) := by
      apply tendsto_inv_atTop_nhdsGT_zero.comp
      apply tendsto_atTop.2
      intro b
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) ((b-x)/(2*Real.pi))] with n hn
      rw [div_le_iff₀ (by positivity)] at hn
      linarith
    have val (x : ℝ) : Complex.exp (Real.sin x : ℝ) = z := by
      have t : Tendsto (fun _ : ℕ => Complex.exp (Real.sin x : ℝ)) atTop (𝓝 z) := by
        simpa only [Function.comp_def,B,inv_inv,Real.sin_add_nat_mul_two_pi] using hz.comp (seq x)
      exact tendsto_nhds_unique tendsto_const_nhds t
    have Z0 : (1 : ℂ)=z := by simpa using val 0
    have Z1 : Complex.exp 1=z := by simpa using val (Real.pi/2)
    have eq := congrArg Complex.re (Z0.trans Z1.symm)
    have pos : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    change (1:ℝ)=(Complex.exp (1:ℂ)).re at eq
    rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,Complex.exp_ofReal_re] at eq
    linarith

end SelbergLocalLog

end

section

/-!
# Removing a Dirichlet weight

Write Xⱼ = 2^(2^j). On a shell (Xₖ, Xₖ₊₁] below Xⱼ, the defect of the
exponential weight from 1 is at most log(Xₖ₊₁)/log(Xⱼ) = 2^(k+1)/2^j.
On the t-th shell above Xⱼ, the weight is at most exp(−2^t) ≤ 2^(−t).
Summing the geometric bounds gives a uniform error of ‖b 2‖ + 4K.
A final partial shell adds at most K to the sharp-sum bound.
-/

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

noncomputable def ratio (j n : ℕ) : ℝ := Real.log n / Real.log (X j)

noncomputable def weight (j n : ℕ) : ℝ := Real.exp (-ratio j n)

noncomputable def delta (j n : ℕ) : ℝ := weight j n - (if n≤X j then 1 else 0)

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

noncomputable def weighted (b : ℕ → ℂ) (j n : ℕ) : ℂ := (weight j n : ℂ) * b n

noncomputable def cut (b : ℕ → ℂ) (N n : ℕ) : ℂ := if n≤N then b n else 0

noncomputable def diff (b : ℕ → ℂ) (j n : ℕ) : ℂ := (delta j n : ℂ) * b n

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

theorem SelbergMixed.remove_smoothing : OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H3 := by
  intro b K M h0 hm hM N hN
  exact SelbergAbel.bounded_sharp b h0 hm hM hN

end

section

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

end

section

namespace SelbergMixed
open OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergLocalLog Set Filter
open scoped Topology

/-- On some good incomplete product for each distinct primitive pair, the
radial values eventually stay in a bounded annulus avoiding a fixed ray. -/
def PairBoundary : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
    ∃ N : ℕ, GoodCutoff F G N ∧ SlitAnnulus (eulerProduct F G N)

/-- The stronger alternative requires a finite nonzero radial limit. -/
def PairProductLimit : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬sameSeries F.value G.value →
    ∃ N : ℕ, GoodCutoff F G N ∧ ∃ z : ℂ, z≠0 ∧ Tendsto (eulerProduct F G N) (𝓝[>] 0) (𝓝 z)

theorem boundary_of_limit (lim : PairProductLimit) : PairBoundary := by
  intro F G hF hG fg
  obtain ⟨N,good,z,hz,H⟩:=lim F G hF hG fg
  exact ⟨N,good,slitAnnulus_of_limit hz H⟩

theorem radial_of_boundary (bound : PairBoundary) :
    OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H2 := by
  apply H2_of_primeSeriesBound
  intro F G hF hG fg
  obtain ⟨N,good,h⟩:=bound F G hF hG fg
  exact primeSeries_bound_of_product_slit good h

theorem sharp_of_shell_and_boundary
    (shell : OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H1)
    (boundary : PairBoundary) : OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 :=
  OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.main shell (radial_of_boundary boundary) remove_smoothing

/-- The diagonal Selberg estimate provides shell control. The conditional
conclusion is the exact original conjecture, including sharp partial sums. -/
theorem original_of_diagonal_and_boundary
    (diagonal : OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H1)
    (boundary : PairBoundary) : type_of% @OMA.S_wp_selberg_s_orthogonality_conjecture.main := by
  apply OMA.R_wp_selberg_s_orthogonality_conjecture_R1.main diagonal
  apply sharp_of_shell_and_boundary _ boundary
  intro F hF
  obtain ⟨m,C,hm,hC⟩ := diagonal F
  obtain rfl := hm hF
  exact ⟨_,SelbergTransfer.shell_of_normality F C (by simpa using hC)⟩

end SelbergMixed

end

#print axioms SelbergMixed.factor_eq_tsum

#print axioms SelbergMixed.eventually_goodCutoff

#print axioms SelbergMixed.correction_limit

#print axioms SelbergMixed.multipliable_euler

#print axioms SelbergMixed.product_limit_iff_prime_limit

#print axioms SelbergMixed.good_cutoff_limits_equivalent

#print axioms SelbergMixed.radial_of_boundary

#print axioms SelbergMixed.original_of_diagonal_and_boundary

#print axioms SelbergLocalLog.slit_without_radial_limit
