import CharacterPairs

/-!
# Diagonal prime correlations of shifted Dirichlet characters

Removing the pole of zeta controls the principal-character Abel samples.
The comparison with sharp sums gives a bounded error in Mertens' theorem.
Expanding the correlation of a finite sum of pairwise distinct shifted
characters gives the sum of squared multiplicities as its diagonal coefficient.
-/

noncomputable section

open Filter Set Complex
open scoped Topology

namespace SelbergCharacters

/-- The logarithmic Euler series has a finite boundary value after its zeta pole is removed. -/
theorem normalized_zeta_exponent_limit :
    ∃ z : ℂ, Tendsto (fun t : ℝ =>
      LSeries (logCoeffs (1 : DirichletCharacter ℂ 1)) (point 0 + (t : ℂ)) + (Real.log t : ℂ))
      (𝓝[>] 0) (𝓝 z) := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hab := LSeries.abscissaOfAbsConv_le_of_le_const
    (f := logCoeffs χ) ⟨1, fun n _ => logCoeffs_norm χ n⟩
  have hs : Continuous (fun t : ℝ => point 0 + (t : ℂ)) := by fun_prop
  apply SelbergBoundary.log_lift (show (1 : ℂ) ≠ 0 by norm_num)
  · intro t ht
    have ha : LSeries.abscissaOfAbsConv (logCoeffs χ) < (point 0 + (t : ℂ)).re := by
      apply lt_of_le_of_lt hab
      simp only [add_re, re_point, ofReal_re]
      exact_mod_cast (lt_add_of_pos_right (1 : ℝ) ht)
    exact ((LSeries_hasDerivAt ha).continuousAt.comp_continuousWithinAt
      (f := fun t : ℝ => point 0 + (t : ℂ)) hs.continuousWithinAt).add
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (Real.continuousAt_log (ne_of_gt ht)).continuousWithinAt)
  · have ht : Tendsto (fun t : ℝ => point 0 + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [point] using (hs.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ne_of_gt ht
        simp [point, ht0]
    apply (riemannZeta_residue_one.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hr : 1 < (point 0 + (t : ℂ)).re := by simpa using ht0
    have he : riemannZeta (point 0 + (t : ℂ)) =
        Complex.exp (LSeries (logCoeffs χ) (point 0 + (t : ℂ))) := by
      rw [← DirichletCharacter.LFunction_modOne_eq (χ := χ)]
      exact (χ.LFunction_eq_LSeries hr).trans (χ.LSeries_eq_exp_LSeries hr).symm
    change ((point 0 + (t : ℂ)) - 1) * riemannZeta (point 0 + (t : ℂ)) =
      Complex.exp (LSeries (logCoeffs χ) (point 0 + (t : ℂ)) + (Real.log t : ℂ))
    rw [he, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht0]
    simp [point, mul_comm]

/-- The Abel samples of the principal prime sum differ from log log X by a bounded amount. -/
theorem diagonal_sampled_bound :
    ∃ C : ℝ, ∀ j : ℕ, ‖(∑' p : Nat.Primes, localTerm (1 : DirichletCharacter ℂ 1) (sample 0 j) p) -
      (Real.log (Real.log (SelbergAbel.X j)) : ℂ)‖ ≤ C := by
  let χ : DirichletCharacter ℂ 1 := 1
  obtain ⟨w, hw⟩ := normalized_zeta_exponent_limit
  have lim := hw.comp SelbergAbel.sample_tends
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ lim).exists_norm_le
  let g (p : Nat.Primes) : ℝ := ((p : ℝ)⁻¹)^2
  have hg : Summable g := by
    convert (Nat.Primes.summable_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)) using 2 with p
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _)]
    simp [g, inv_pow]
  refine ⟨C + ∑' p, g p, fun j => ?_⟩
  let s := sample 0 j
  let a := localTerm χ s
  let b (p : Nat.Primes) := -Complex.log (1 - a p)
  let target := (Real.log (Real.log (SelbergAbel.X j)) : ℂ)
  have hs : 1 < s.re := sample_re ..
  have ha : Summable a := local_summable χ hs
  have hb : Summable b := χ.summable_neg_log_one_sub_mul_prime_cpow hs
  have hB : ‖(∑' p, b p) - target‖ ≤ C := by
    rw [show (∑' p, b p) = LSeries (logCoeffs χ) s from χ.eulerProduct_log_eq_LSeries hs]
    have hj := hC _ (mem_range_self j)
    simpa only [Function.comp_apply, one_div, Real.log_inv, Complex.ofReal_neg, sub_eq_add_neg,
      s, sample, χ, target] using hj
  have he (p : Nat.Primes) : ‖b p - a p‖ ≤ g p := localError χ hs.le p
  have hE := (norm_tsum_le_tsum_norm (hb.sub ha).norm).trans
    (Summable.tsum_le_tsum he (hb.sub ha).norm hg)
  rw [hb.tsum_sub ha] at hE
  change ‖(∑' p, a p) - target‖ ≤ _
  calc
    _ = ‖((∑' p, b p) - target) - ((∑' p, b p) - ∑' p, a p)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hB hE

end SelbergCharacters
end

noncomputable section
open Finset Complex SelbergAbel
namespace SelbergCharacters

private def mainLog (x : ℕ) : ℂ := (Real.log (Real.log (x:ℝ)):ℝ)

private theorem variation_loglog {a b : ℕ} (ah : 2≤a) (lo : a≤b) (hi : b≤a^2) :
    ‖mainLog b - mainLog a‖ ≤ Real.log 2 := by
  have ap : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
  have bp : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have la : 0 < Real.log (a:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<a))
  have low := Real.log_le_log ap (by exact_mod_cast lo : (a:ℝ)≤b)
  have lb := la.trans_le low
  have high := Real.log_le_log bp (by exact_mod_cast hi : (b:ℝ)≤(a:ℝ)^2)
  rw [Real.log_pow] at high
  norm_num only [Nat.cast_ofNat] at high
  have ds := Real.log_le_log la low
  have us := Real.log_le_log lb high
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) la.ne'] at us
  simp only [mainLog,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ds)]
  linarith

private theorem principal_one (n : ℕ) : (1 : DirichletCharacter ℂ 1) n=1 := by
  have h : (n:ZMod 1)=1 := Subsingleton.elim _ _
  rw [h,map_one]

private theorem principal_weight (n : ℕ) : primeWeight (1 : DirichletCharacter ℂ 1) 0 n =
    if n.Prime then 1/(n:ℂ) else 0 := by simp [primeWeight,twist,principal_one]

/-- A principal Abel sample bound with main term log log yields the corresponding
uniform bound for sharp prime sums at every integer x≥2. -/
theorem prime_mertens_of_samples
    (hs : ∃ C : ℝ, ∀ j : ℕ, ‖(∑' p : Nat.Primes, localTerm (1 : DirichletCharacter ℂ 1) (sample 0 j) p) -
      (Real.log (Real.log (X j)):ℂ)‖ ≤ C) :
    ∃ M : ℝ, ∀ x : ℕ, 2≤x →
      ‖(∑ p ∈ (range (x+1)).filter Nat.Prime, 1/(p:ℂ))-(Real.log (Real.log x):ℂ)‖≤M := by
  let b := primeWeight (1 : DirichletCharacter ℂ 1) 0
  have zero : b 0=0 := by simp [b,primeWeight]
  have hm : mass b 4 := fun x hx => by
    simpa only [b,principal_weight,one_mul,mul_one] using SelbergPrimeShell.bounded_coefficients
      (fun _ => (1:ℂ)) 1 zero_le_one (fun _ _ => by simp) x hx
  obtain ⟨C,h⟩:=hs
  let A (j : ℕ) := ∑' n, weighted b j n
  have samples (j : ℕ) : ‖A j-mainLog (X j)‖ ≤ C := by
    dsimp only [A,b,mainLog]
    simp only [weighted_prime]
    rw [←Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n * (n:ℂ)^(-(sample 0 j)))]
    exact h j
  refine ⟨C+(‖b 2‖+4*4)+4+Real.log 2,?_⟩
  intro x hx
  obtain ⟨j,lo,hi⟩:=exists_shell hx
  have compared := (abel_difference b zero hm j).2
  have center : ‖pre b (X j)-mainLog (X j)‖≤C+(‖b 2‖+4*4) := by
    have id : pre b (X j)-mainLog (X j)=(A j-mainLog (X j))-(A j-pre b (X j)) := by abel
    rw [id]
    exact (norm_sub_le ..).trans (add_le_add (samples j) compared)
  have tail : ‖∑ n ∈ Ioc (X j) x,b n‖ ≤ 4 := by
    calc
      _ ≤ ∑ n ∈ Ioc (X j) x,‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc (X j) (X (j+1)),‖b n‖ :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hi.le) (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := by simpa only [X_succ] using hm (X j) (X_two _)
  have v := variation_loglog (X_two j) lo (by simpa only [X_succ] using hi.le)
  have id : pre b x - mainLog x =
    (pre b (X j)-mainLog (X j)) + (∑ n ∈ Ioc (X j) x,b n) - (mainLog x-mainLog (X j)) := by
    rw [pre_split b lo];abel
  have result : ‖pre b x - mainLog x‖ ≤ _ := id ▸
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add center tail)) v)
  simpa only [pre,b,principal_weight,Finset.sum_filter,mainLog] using result

/-- Sharp Mertens bound for the reciprocal primes, including x=2. -/
theorem sharp_prime_mertens : ∃ M : ℝ, ∀ x : ℕ, 2≤x →
    ‖(∑ p ∈ (range (x+1)).filter Nat.Prime, 1/(p:ℂ))-(Real.log (Real.log x):ℂ)‖≤M :=
  prime_mertens_of_samples diagonal_sampled_bound

end SelbergCharacters
end

noncomputable section
open Finset Complex OMA.S_wp_selberg_s_orthogonality_conjecture
namespace SelbergCharacters
variable {q : ℕ} [NeZero q]

/-- A finite set of exceptional prime coefficients changes the sharp principal
sum by a uniformly bounded amount. -/
theorem sharp_prime_mertens_finite (a : ℕ → ℂ) (E : Finset ℕ)
    (ha : ∀ p : ℕ, p.Prime → p ∉ E → a p=1) :
    ∃ M : ℝ, ∀ x : ℕ, 2≤x → ‖(∑ p ∈ (range (x+1)).filter Nat.Prime, a p/(p:ℂ)) -
      (Real.log (Real.log x):ℂ)‖≤M := by
  obtain ⟨C,hC⟩:=sharp_prime_mertens
  let d (p : ℕ) := (a p-1)/(p:ℂ)
  let e (p : ℕ) := if p.Prime then ‖d p‖ else 0
  have summ : Summable e := by
    apply summable_of_ne_finset_zero (s:=E)
    intro i hi
    by_cases prime : i.Prime
    · simp [e,d,prime,ha i prime hi]
    · simp [e,prime]
  refine ⟨(∑' i,e i)+C,?_⟩
  intro x hx
  let P := (range (x+1)).filter Nat.Prime
  have err : ‖∑ p∈P,d p‖ ≤ ∑' i,e i := calc
    _ ≤ ∑ p∈P,‖d p‖ := norm_sum_le _ _
    _ = ∑ p∈P,e p := sum_congr rfl fun i hi => by simp [e,(mem_filter.mp hi).2]
    _ ≤ _ := Summable.sum_le_tsum P (fun i _ => by dsimp [e];split <;> positivity) summ
  have eq : (∑ p∈P,a p/(p:ℂ))=(∑ p∈P,d p)+(∑ p∈P,1/(p:ℂ)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [d]
    ring
  change ‖(∑ p∈P,a p/(p:ℂ))-(Real.log (Real.log x):ℂ)‖≤_
  rw [eq,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add err (hC x hx))

/-- Outside the prime divisors of the modulus, the diagonal shifted coefficient
is exactly one. -/
theorem diagonal_twist_at_prime (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (prime : p.Prime) (good : ¬p ∣ q) :
    twist χ t p * star (twist χ t p) = 1 := by
  rw [twist_mul_star χ χ t t p prime.ne_zero,mul_inv_cancel,sub_self,twist]
  have unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr (prime.coprime_iff_not_dvd.mpr good)
  simp [MulChar.one_apply unit]

/-- Sharp diagonal prime sum for every Dirichlet character and every real shift. -/
theorem diagonal_character_coefficients (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ∃ M : ℝ, ∀ x : ℕ, 2≤x → ‖(∑ p ∈ (range (x+1)).filter Nat.Prime,
      twist χ t p * star (twist χ t p)/(p:ℂ)) - (Real.log (Real.log x):ℂ)‖≤M := by
  apply sharp_prime_mertens_finite _ q.primeFactors
  intro p prime good
  apply diagonal_twist_at_prime χ t prime
  exact fun hd => good (prime.mem_primeFactors hd (NeZero.ne q))

/-- Sharp diagonal normality with multiplicity one for a given Selberg series
having the twisted character coefficients at all but finitely many primes. -/
theorem diagonal_selberg_character (F : SelbergSeries) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (S : Finset ℕ)
    (hF : ∀ p : ℕ, p.Prime → p ∉ S → F.coefficient p=twist χ t p) :
    ∃ M : ℝ, ∀ x : ℕ, 2≤x →
      ‖primeCorrelation F F x-(Real.log (Real.log x):ℂ)‖≤M := by
  apply sharp_prime_mertens_finite _ (S∪q.primeFactors)
  intro p prime out
  have hS : p∉S := fun hs => out (mem_union_left _ hs)
  have hd : ¬p∣q := fun hd => out (mem_union_right _ (prime.mem_primeFactors hd (NeZero.ne q)))
  rw [hF p prime hS]
  exact diagonal_twist_at_prime χ t prime hd

theorem diagonal_selberg_character_oma (F : SelbergSeries) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (S : Finset ℕ) (hF : ∀ p : ℕ, p.Prime → p ∉ S → F.coefficient p=twist χ t p) :
    ∃ (m : ℤ) (C : ℝ), (Primitive F → m=1) ∧ ∀ x : ℕ, 2≤x →
      ‖primeCorrelation F F x-(m:ℂ)*(Real.log (Real.log x):ℂ)‖≤C := by
  obtain ⟨M,h⟩:=diagonal_selberg_character F χ t S hF
  exact ⟨1,M,fun _ => rfl,fun _ hx => by simpa using h _ hx⟩
end SelbergCharacters
end

noncomputable section
open Finset Complex OMA.S_wp_selberg_s_orthogonality_conjecture

namespace SelbergFiniteProducts

def corr (a b : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ p ∈ (range (x+1)).filter Nat.Prime, a p * star (b p) / (p:ℂ)

def boundedError (f g : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖f x - g x‖ ≤ C

lemma boundedError_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, boundedError (f i) (g i)) :
    boundedError (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  let C i := if hi : i ∈ s then (h i hi).choose else 0
  refine ⟨∑ i ∈ s, C i, fun x hx => ?_⟩
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  simpa [C,hi] using (h i hi).choose_spec x hx

lemma boundedError_scale (c : ℂ) {f g : ℕ → ℂ} (h : boundedError f g) :
    boundedError (fun x => c * f x) (fun x => c * g x) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨‖c‖*C, fun x hx => ?_⟩
  simpa only [←mul_sub,norm_mul] using mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg c)

lemma corr_sum_left {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ) (b : ℕ → ℂ) (x : ℕ) :
    corr (fun p => ∑ i ∈ s, a i p) b x = ∑ i ∈ s, corr (a i) b x := by
  simp only [corr,sum_mul,sum_div]
  rw [sum_comm]

lemma corr_sum_right {ι : Type*} (s : Finset ι) (a : ℕ → ℂ) (b : ι → ℕ → ℂ) (x : ℕ) :
    corr a (fun p => ∑ i ∈ s, b i p) x = ∑ i ∈ s, corr a (b i) x := by
  simp only [corr,star_sum,mul_sum,sum_div]
  rw [sum_comm]

lemma corr_weights (r s : ℕ) (a b : ℕ → ℂ) (x : ℕ) :
    corr (fun p => (r:ℂ)*a p) (fun p => (s:ℂ)*b p) x =
    ((r:ℂ)*(s:ℂ)) * corr a b x := by
  rw [corr,corr,mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [star_mul,star_natCast]
  ring

/-- A finite family with a unit diagonal and bounded off-diagonal correlations
has diagonal multiplicity equal to the sum of squared multiplicities. -/
theorem integer_multiplicity {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℕ)
    (a : ι → ℕ → ℂ) (L : ℕ → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, boundedError (corr (a i) (a j))
      (fun x => if i=j then L x else 0)) :
    boundedError (corr (fun p => ∑ i ∈ s, (r i : ℂ)*a i p) (fun p => ∑ i ∈ s, (r i : ℂ)*a i p))
      (fun x => ((∑ i ∈ s, r i ^ 2 : ℕ):ℂ) * L x) := by
  let w (i j : ι) : ℂ := (r i : ℂ) * r j
  have row i (hi : i ∈ s) := boundedError_sum s
    (fun j x => w i j * corr (a i) (a j) x)
    (fun j x => w i j * (if i=j then L x else 0))
    (fun j hj => boundedError_scale (w i j) (h i hi j hj))
  have all := boundedError_sum s _ _ row
  have left (x : ℕ) :
      corr (fun p => ∑ i ∈ s, (r i : ℂ)*a i p) (fun p => ∑ i ∈ s, (r i : ℂ)*a i p) x =
      ∑ i ∈ s, ∑ j ∈ s, w i j * corr (a i) (a j) x := by
    rw [corr_sum_left]
    apply sum_congr rfl
    intro i _
    rw [corr_sum_right]
    exact sum_congr rfl fun j _ => corr_weights ..
  have right (x : ℕ) :
      ((∑ i ∈ s, r i ^ 2 : ℕ):ℂ) * L x =
      ∑ i ∈ s, ∑ j ∈ s, w i j * (if i=j then L x else 0) := by
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    simp [mul_ite,hi,w,pow_two]
  obtain ⟨C,hC⟩ := all
  refine ⟨C, fun x hx => ?_⟩
  dsimp only
  rw [left x,right x]
  exact hC x hx

/-- Agreement at all but finitely many primes preserves any bounded-error diagonal formula. -/
theorem transfer_diagonal (F : SelbergSeries) (a : ℕ → ℂ) (S : Finset ℕ) (L : ℕ → ℂ)
    (agree : ∀ p : ℕ, p.Prime → p ∉ S → F.coefficient p = a p)
    (bound : boundedError (corr a a) L) : boundedError (primeCorrelation F F) L := by
  let d (p : ℕ) := (F.coefficient p * star (F.coefficient p) - a p * star (a p)) / (p:ℂ)
  obtain ⟨C,hC⟩ := bound
  refine ⟨(∑ p ∈ S, ‖d p‖) + C, fun x hx => ?_⟩
  let P := (range (x+1)).filter Nat.Prime
  have ds : primeCorrelation F F x - corr a a x = ∑ p ∈ P, d p := by
    rw [primeCorrelation, corr, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_div ..).symm
  have bd : ‖∑ p ∈ P, d p‖ ≤ ∑ p ∈ S, ‖d p‖ := calc
    _ ≤ ∑ p ∈ P, ‖d p‖ := norm_sum_le _ _
    _ = ∑ p ∈ P ∩ S, ‖d p‖ := (sum_subset (inter_subset_left) (by
      intro p hp h
      have hn : p ∉ S := fun hs => h (mem_inter.mpr ⟨hp,hs⟩)
      simp [d,agree p (mem_filter.mp hp).2 hn])).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => norm_nonneg _
  calc
    _ = ‖(primeCorrelation F F x - corr a a x) + (corr a a x - L x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (ds ▸ bd) (hC x hx)

end SelbergFiniteProducts
end

noncomputable section
open Finset Complex OMA.S_wp_selberg_s_orthogonality_conjecture
open SelbergCharacters

namespace SelbergFiniteProducts
/-- A Selberg series having a finite sum of shifted character prime coefficients
with integer multiplicities has the predicted diagonal main term. -/
theorem diagonal_of_finite_character_data {q : ℕ} [NeZero q] {ι : Type*} [DecidableEq ι]
    (F : SelbergSeries) (s : Finset ι) (r : ι → ℕ)
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ)
    (distinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → χ i ≠ χ j ∨ t i ≠ t j)
    (S : Finset ℕ) (agree : ∀ p : ℕ, p.Prime → p ∉ S →
      F.coefficient p = ∑ i ∈ s, (r i:ℂ) * twist (χ i) (t i) p) :
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F F x -
      ((∑ i ∈ s, (r i)^2 : ℕ):ℂ) * (Real.log (Real.log x):ℂ)‖ ≤ C := by
  apply transfer_diagonal F _ S _ agree
  apply integer_multiplicity
  intro i hi j hj
  by_cases eq : i=j
  · subst j
    simpa only [corr,boundedError,if_true] using diagonal_character_coefficients (χ i) (t i)
  · obtain ⟨C,hC⟩ := bounded_two_characters (χ i) (χ j) (t i) (t j) (distinct i hi j hj eq)
    exact ⟨C, fun x hx => by simpa only [if_neg eq,sub_zero,corr] using hC x hx⟩

end SelbergFiniteProducts
end

#print axioms SelbergCharacters.sharp_prime_mertens

#print axioms SelbergCharacters.diagonal_selberg_character_oma

#print axioms SelbergFiniteProducts.diagonal_of_finite_character_data
