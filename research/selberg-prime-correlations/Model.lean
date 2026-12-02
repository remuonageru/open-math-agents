import OMAStatements.S_wp_selberg_s_orthogonality_conjecture

namespace SelbergAudit

open OMA.S_wp_selberg_s_orthogonality_conjecture
open Filter
open scoped Topology

theorem seriesHasSum (F : SelbergSeries) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum F.coefficient s (F.value s) := by
  have tail : HasSum (fun n : ℕ => LSeries.term F.coefficient s (n + 1)) (F.value s) := by
    simpa only [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), dirichletTerm] using (F.series s hs).1
  apply (hasSum_nat_add_iff' 1).mp
  simpa using tail

theorem finiteAbscissa (F : SelbergSeries) :
    LSeries.abscissaOfAbsConv F.coefficient < ⊤ :=
  (seriesHasSum F (s := 2) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)

theorem sameSeries_iff_coefficients (F G : SelbergSeries) :
    sameSeries F.value G.value ↔ ∀ n : ℕ, n ≠ 0 → F.coefficient n = G.coefficient n := by
  constructor
  · intro h n hn
    apply LSeries.eq_of_LSeries_eventually_eq (finiteAbscissa F) (finiteAbscissa G) _ hn
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (seriesHasSum F (s := x) hx).LSeries_eq.trans <|
      (h x hx).trans (seriesHasSum G (s := x) hx).LSeries_eq.symm
  · intro h s hs
    exact (seriesHasSum F hs).LSeries_eq.symm.trans <|
      (LSeries_congr (fun {n} hn => h n hn) s).trans (seriesHasSum G hs).LSeries_eq

theorem distinct_iff_witness (F G : SelbergSeries) :
    ¬ sameSeries F.value G.value ↔ ∃ n : ℕ, 1 < n ∧ F.coefficient n ≠ G.coefficient n := by
  rw [sameSeries_iff_coefficients]
  constructor
  · intro h
    push Not at h
    obtain ⟨n, hn, hne⟩ := h
    refine ⟨n, ?_, hne⟩
    have h1 : n ≠ 1 := by
      rintro rfl
      exact hne (F.normalized.trans G.normalized.symm)
    omega
  · rintro ⟨n, h, hne⟩ he
    exact hne (he n (by omega))

theorem primeCorrelation_congr {F F' G G' : SelbergSeries}
    (hf : sameSeries F.value F'.value) (hg : sameSeries G.value G'.value) (x : ℕ) :
    primeCorrelation F G x = primeCorrelation F' G' x := by
  unfold primeCorrelation
  apply Finset.sum_congr rfl
  intro p hp
  have h : p ≠ 0 := (Finset.mem_filter.mp hp).2.ne_zero
  rw [(sameSeries_iff_coefficients F F').mp hf p h, (sameSeries_iff_coefficients G G').mp hg p h]

theorem gammaRegular_of_pos {r : ℕ} {w : Fin r → ℝ} {μ : Fin r → ℂ}
    (hw : ∀ j, 0 < w j ∧ 0 ≤ (μ j).re) {s : ℂ} (hs : 0 < s.re) : gammaRegular w μ s := by
  intro j n h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he
  have hp := mul_pos (hw j).1 hs
  have hm := (hw j).2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem gammaRegular_both_on_strip {r : ℕ} {w : Fin r → ℝ} {μ : Fin r → ℂ}
    (hw : ∀ j, 0 < w j ∧ 0 ≤ (μ j).re) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    gammaRegular w μ s ∧ gammaRegular w μ (1 - star s) := by
  refine ⟨gammaRegular_of_pos hw h₀, gammaRegular_of_pos hw ?_⟩
  simpa [Complex.sub_re] using sub_pos.mpr h₁

theorem primitive_congr {F G : SelbergSeries} (h : sameSeries F.value G.value) :
    Primitive F ↔ Primitive G := by
  have transfer {F G : SelbergSeries} (h : sameSeries F.value G.value)
      (pf : Primitive F) : Primitive G := by
    constructor
    · intro hg
      exact pf.1 fun s hs => (h s hs).trans (hg s hs)
    · intro A B hG
      exact pf.2 A B fun s hs => (h s hs).trans (hG s hs)
  exact ⟨transfer h, transfer (fun s hs => (h s hs).symm)⟩

theorem identity_iff_coef_zero (F : SelbergSeries) :
    sameSeries F.value (fun _ => 1) ↔ ∀ n : ℕ, 1 < n → F.coefficient n = 0 := by
  have hd (s : ℂ) : LSeries LSeries.delta s = 1 :=
    congrFun LSeries_delta s
  constructor
  · intro h n hn
    have hs : LSeriesSummable LSeries.delta (2 : ℂ) := by
      change Summable (LSeries.term LSeries.delta 2)
      simp [show LSeries.term LSeries.delta 2 = fun n : ℕ => if n = 1 then 1 else 0 from
        funext (LSeries.term_delta 2)]
      exact (hasSum_ite_eq 1 (1 : ℂ)).summable
    have hab := hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
    have hval : F.coefficient n = LSeries.delta n := by
      apply LSeries.eq_of_LSeries_eventually_eq (finiteAbscissa F) hab _ (by omega)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (seriesHasSum F (s := x) hx).LSeries_eq.trans ((h x hx).trans (hd x).symm)
    simpa [LSeries.delta, show n ≠ 1 by omega] using hval
  · intro h s hs
    refine (seriesHasSum F hs).LSeries_eq.symm.trans ((LSeries_congr ?_ s).trans (hd s))
    intro n hn
    by_cases hn' : n = 1
    · simpa [hn', LSeries.delta] using F.normalized
    · simpa [hn', LSeries.delta] using h n (by omega)

theorem primitive_has_nonzero_coefficient {F : SelbergSeries} (h : Primitive F) :
    ∃ n : ℕ, 1 < n ∧ F.coefficient n ≠ 0 := by
  have hn : ¬ ∀ n : ℕ, 1 < n → F.coefficient n = 0 :=
    mt (identity_iff_coef_zero F).mpr h.1
  push Not at hn
  exact hn

end SelbergAudit

#print axioms SelbergAudit.sameSeries_iff_coefficients
#print axioms SelbergAudit.gammaRegular_both_on_strip
#print axioms SelbergAudit.primitive_has_nonzero_coefficient
