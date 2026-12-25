/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs
import AnalysisToolkit.Complex.JensenZeros

/-!
# A uniqueness theorem in the right half-plane

The positive integers violate the Blaschke condition in the right half-plane: a function of
exponential growth in `Re s` that vanishes at them is zero.
-/

open Complex Set Filter Topology MeasureTheory

public noncomputable section

namespace HilbertPoints

/-- `|log t| t^δ` is bounded on `(0, B]`, uniformly for `δ ∈ [a, b]`, `a > 0`. -/
private theorem abs_log_mul_rpow_le {B t a b δ : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (htB : t ≤ B)
    (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ ≤ b) :
    |Real.log t| * t ^ δ ≤ 1 / a + Real.log B * B ^ b := by
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  rcases le_total t 1 with h1 | h1
  · have h := Real.abs_log_mul_self_rpow_lt t a ht h1 ha
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht a)] at h
    have h2 : t ^ δ ≤ t ^ a := Real.rpow_le_rpow_of_exponent_ge ht h1 haδ
    have h3 : 0 ≤ Real.log B * B ^ b := mul_nonneg hlB (Real.rpow_nonneg (by linarith) _)
    calc |Real.log t| * t ^ δ ≤ |Real.log t| * t ^ a := by gcongr
      _ ≤ 1 / a + Real.log B * B ^ b := by linarith
  · have h2 : t ^ δ ≤ B ^ b :=
      (Real.rpow_le_rpow ht.le htB (ha.le.trans haδ)).trans
        (Real.rpow_le_rpow_of_exponent_le hB hδb)
    have h3 : |Real.log t| ≤ Real.log B := by
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact Real.log_le_log ht htB
    have h4 : 0 ≤ 1 / a := by positivity
    calc |Real.log t| * t ^ δ ≤ Real.log B * B ^ b := by
          gcongr
      _ ≤ 1 / a + Real.log B * B ^ b := by linarith

/-- The derivative in `s` of `t^{2s}`, for `t ≥ 0` and `Re s > 0`. -/
private theorem hasDerivAt_ofReal_cpow_two_mul {t : ℝ} (ht : 0 ≤ t) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun x : ℂ ↦ (t : ℂ) ^ (2 * x)) (2 * Real.log t * (t : ℂ) ^ (2 * s)) s := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have he : (fun x : ℂ ↦ ((0 : ℝ) : ℂ) ^ (2 * x)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with x hx
      rw [ofReal_zero, zero_cpow]
      intro h0
      have : x = 0 := by simpa using h0
      simp [this] at hx
    simpa using (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq he
  · have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have h1 := ((hasDerivAt_id s).const_mul (2 : ℂ)).const_cpow (c := (t : ℂ)) (Or.inl h0)
    refine h1.congr_deriv ?_
    rw [ofReal_log h.le]
    simp only [id_eq, mul_one]
    ring

/-- The Cayley transform `w ↦ a (1 + w) / (1 - w)` maps the unit disc into `Re s > 0`. -/
private theorem re_cayley_pos {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((a : ℂ) * (1 + w) / (1 - w)).re := by
  have h2 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have h3 : 0 < normSq (1 - w) := normSq_pos.2 (isUnit_one_sub_of_norm_lt_one hw).ne_zero
  have e : ((a : ℂ) * (1 + w) / (1 - w)).re = a * (1 - normSq w) / normSq (1 - w) := by
    rw [div_re]
    simp [normSq_apply]
    ring
  rw [e]
  exact div_pos (mul_pos ha (by linarith)) h3

/-- The Cayley transform maps `(n - a) / (n + a)` to `n`. -/
private theorem cayley_sub_div_add {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (a : ℂ) * (1 + (((n - a) / (n + a) : ℝ) : ℂ)) / (1 - (((n - a) / (n + a) : ℝ) : ℂ)) = n := by
  have h3 : (n : ℂ) + a ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_add]
    exact ofReal_ne_zero.2 (by positivity)
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  push_cast
  rw [one_add_div h3, one_sub_div h3]
  have e1 : (n : ℂ) + a + (n - a) = 2 * n := by ring
  have e2 : (n : ℂ) + a - (n - a) = 2 * a := by ring
  rw [e1, e2]
  field_simp

/-- The points `(n - a) / (n + a)`, `a > 0`, are pairwise distinct. -/
private theorem injective_sub_div_add {a : ℝ} (ha : 0 < a) :
    Function.Injective fun n : ℕ ↦ (((n - a) / (n + a) : ℝ) : ℂ) := by
  intro m n h
  have h' := ofReal_inj.1 h
  have hm : (0 : ℝ) < m + a := by positivity
  have hn : (0 : ℝ) < n + a := by positivity
  rw [div_eq_div_iff hm.ne' hn.ne'] at h'
  have : (m : ℝ) = n := by
    have : 2 * a * ((m : ℝ) - n) = 0 := by linear_combination h'
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  exact_mod_cast this

/-- Jensen's inequality on the circle of radius `R`, for zeros `u n` of `F` in `(0, R]`, with
`log (1 / u n) ≥ 1 - u n`. -/
private theorem sum_one_sub_add_log_le {F : ℂ → ℂ} {M R : ℝ} (hM : 1 ≤ M) (hR0 : 0 < R)
    (hR1 : R < 1) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hFM : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ ≤ M) (h0 : F 0 ≠ 0) {u : ℕ → ℝ} {s : Finset ℕ}
    (hinj : InjOn (fun n ↦ (u n : ℂ)) s) (hu : ∀ n ∈ s, 0 < u n ∧ u n ≤ R)
    (hz : ∀ n ∈ s, F (u n) = 0) :
    ∑ n ∈ s, (1 - u n + Real.log R) ≤ Real.log M - Real.log ‖F 0‖ := by
  have hFR : AnalyticOnNhd ℂ F (Metric.closedBall 0 R) :=
    hF.mono (Metric.closedBall_subset_ball hR1)
  have hnu : ∀ n ∈ s, ‖(u n : ℂ) - 0‖ = u n := fun n hn ↦ by
    rw [sub_zero, norm_real, Real.norm_of_nonneg (hu n hn).1.le]
  have hJ := AnalysisToolkit.sum_log_div_norm_comp_add_le_circleAverage
    (ζ := fun n : ℕ ↦ (u n : ℂ)) (s := s) hR0 hFR h0 hinj
    (fun n hn ↦ ⟨hz n hn, by rw [hnu n hn]; exact (hu n hn).2⟩)
  have hA : Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 R ≤ Real.log M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz ↦ ?_
    · refine MeromorphicOn.circleIntegrable_log_norm (hFR.mono ?_).meromorphicOn
      rw [abs_of_pos hR0]
      exact Metric.sphere_subset_closedBall
    · rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hz
      rcases (norm_nonneg (F z)).eq_or_lt with h | h
      · rw [← h, Real.log_zero]
        exact Real.log_nonneg hM
      · exact Real.log_le_log h (hFM z (hz ▸ hR1))
  have hS : ∑ n ∈ s, (1 - u n + Real.log R) ≤ ∑ n ∈ s, Real.log (R / ‖(u n : ℂ) - 0‖) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [hnu n hn, Real.log_div hR0.ne' (hu n hn).1.ne']
    linarith [Real.log_le_sub_one_of_pos (hu n hn).1]
  linarith

/-- Jensen's inequality for the zeros `(n - a) / (n + a)`, `n₁ ≤ n ≤ N`, of a function in the
disc bounded by `M`. -/
private theorem sum_one_sub_le {F : ℂ → ℂ} {M a : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (hFM : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ ≤ M)
    (h0 : F 0 ≠ 0) {n₁ N : ℕ} (hn₁ : a < n₁) (hN : n₁ ≤ N)
    (hz : ∀ n ∈ Finset.Icc n₁ N, F (((n - a) / (n + a) : ℝ) : ℂ) = 0) :
    ∑ n ∈ Finset.Icc n₁ N, (1 - (n - a) / (n + a)) ≤ Real.log M - Real.log ‖F 0‖ := by
  set u : ℕ → ℝ := fun n ↦ (n - a) / (n + a) with hu
  have hpos : ∀ n ∈ Finset.Icc n₁ N, 0 < u n ∧ u n ≤ u N := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ N := by exact_mod_cast hn.2
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [hu]
    dsimp only
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have huN : u N < 1 ∧ 0 < u N := by
    have h1 : (n₁ : ℝ) ≤ N := by exact_mod_cast hN
    refine ⟨?_, (hpos N (Finset.mem_Icc.2 ⟨hN, le_rfl⟩)).1⟩
    rw [hu]
    dsimp only
    rw [div_lt_one (by linarith)]
    linarith
  have hlim : Tendsto (fun R ↦ ∑ n ∈ Finset.Icc n₁ N, (1 - u n + Real.log R)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.Icc n₁ N, (1 - u n))) := by
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    have h := (Real.continuousAt_log one_ne_zero).tendsto.const_add (1 - u n)
    rw [Real.log_one, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT huN.1] with R hR
  exact sum_one_sub_add_log_le hM (huN.2.trans hR.1) hR.2 hF hFM h0
    (injective_sub_div_add ha).injOn (fun n hn ↦ ⟨(hpos n hn).1, (hpos n hn).2.trans hR.1.le⟩) hz

/-- A holomorphic function in `Re s > 0` that is not zero at some point is not zero at some
point of the positive real axis. -/
private theorem exists_pos_ofReal_ne_zero {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {s | 0 < s.re})
    {s : ℂ} (hs : 0 < s.re) (hgs : g s ≠ 0) : ∃ a : ℝ, 0 < a ∧ g a ≠ 0 := by
  by_contra! h
  refine hgs (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hs)
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using by simpa using ht
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with t ht using h t ht

/-- The tails of the series `∑ a / n`, `a > 0`, are not bounded. -/
private theorem not_forall_sum_Icc_div_le {a C : ℝ} (ha : 0 < a) (n₁ : ℕ) :
    ¬ ∀ N, n₁ ≤ N → ∑ n ∈ Finset.Icc n₁ N, a / n ≤ C := by
  intro hsum
  have hS : Summable (fun n : ℕ ↦ if n₁ ≤ n then a / n else 0) := by
    have hnn : ∀ n : ℕ, 0 ≤ if n₁ ≤ n then a / n else 0 := fun n ↦ by
      split_ifs <;> positivity
    refine summable_of_sum_range_le (c := C) hnn fun m ↦ ?_
    refine le_trans ?_ (hsum (max m n₁) (le_max_right _ _))
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ by positivity
    rw [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Icc.2 ⟨hn.2, hn.1.le.trans (le_max_left _ _)⟩
  have hS' : Summable (fun n : ℕ ↦ a / n) :=
    hS.congr_atTop (by filter_upwards [eventually_ge_atTop n₁] with n hn using ite_eq_left hn)
  refine Real.not_summable_one_div_natCast ((hS'.mul_left a⁻¹).congr fun n ↦ ?_)
  field_simp

/-- A bounded holomorphic function in `Re s > 0` that vanishes at the integers `n ≥ n₀` is
zero. -/
private theorem eq_zero_of_bounded_of_natCast {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {s | 0 < s.re}) {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ s : ℂ, 0 < s.re → ‖g s‖ ≤ M) {n₀ : ℕ}
    (h0 : ∀ n : ℕ, n₀ ≤ n → 0 < n → g n = 0) : ∀ s : ℂ, 0 < s.re → g s = 0 := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  by_contra! hne
  obtain ⟨s, hs, hgs⟩ := hne
  obtain ⟨a, ha, hga⟩ := exists_pos_ofReal_ne_zero (hg.analyticOnNhd hop) hs hgs
  set F : ℂ → ℂ := fun w ↦ g (a * (1 + w) / (1 - w)) with hF
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    refine hg.comp (fun w hw ↦ ?_) fun w hw ↦ re_cayley_pos ha (mem_ball_zero_iff.1 hw)
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop)
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.1 hw)).ne_zero
  have hF0 : F 0 = g a := by simp [hF]
  set n₁ := max n₀ (⌊a⌋₊ + 1)
  have han₁ : a < n₁ := by
    refine (Nat.lt_floor_add_one a).trans_le ?_
    exact_mod_cast le_max_right n₀ (⌊a⌋₊ + 1)
  refine not_forall_sum_Icc_div_le (C := Real.log M - Real.log ‖F 0‖) ha n₁ fun N hN ↦ ?_
  refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) (sum_one_sub_le (F := F) ha hM
    (hFd.analyticOnNhd Metric.isOpen_ball)
    (fun w hw ↦ hb _ (re_cayley_pos ha hw)) (hF0 ▸ hga) han₁ hN fun n hn ↦ ?_)
  · have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have h2 : (0 : ℝ) < n := by linarith
    have e : 1 - ((n : ℝ) - a) / (n + a) = 2 * a / (n + a) := by
      rw [one_sub_div (by positivity)]
      ring
    rw [e, div_le_div_iff₀ h2 (by positivity)]
    nlinarith
  · have h1 : n₁ ≤ n := (Finset.mem_Icc.1 hn).1
    have h2 : a < n := han₁.trans_le (by exact_mod_cast h1)
    rw [hF]
    dsimp only
    rw [cayley_sub_div_add ha]
    exact h0 n ((le_max_left _ _).trans h1) (by exact_mod_cast ha.trans h2)

/-- A holomorphic function `f` in the half-plane `Re s > 0` with
`|f(s)| ≤ C e^{A Re s} (1 + |s|)^k` that vanishes at the integers `n ≥ n₀` is zero. -/
theorem eq_zero_of_natCast_eq_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re})
    {A C : ℝ} {k : ℕ}
    (hb : ∀ s : ℂ, 0 < s.re → ‖f s‖ ≤ C * Real.exp (A * s.re) * (1 + ‖s‖) ^ k) {n₀ : ℕ}
    (h0 : ∀ n : ℕ, n₀ ≤ n → 0 < n → f n = 0) : ∀ s : ℂ, 0 < s.re → f s = 0 := by
  have h1 : ∀ s : ℂ, 0 < s.re → (1 : ℂ) + s ≠ 0 := by
    intro s hs h
    have := congrArg re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb 1 (by simp))
    have h2 : 0 < Real.exp (A * (1 : ℂ).re) * (1 + ‖(1 : ℂ)‖) ^ k := by positivity
    rw [mul_assoc] at h
    exact (mul_nonneg_iff_of_pos_right h2).1 h
  set g : ℂ → ℂ := fun s ↦ f s * exp (-(A : ℂ) * s) * ((1 + s) ^ k)⁻¹ with hg
  have hgd : DifferentiableOn ℂ g {s | 0 < s.re} :=
    (hf.mul (by fun_prop : Differentiable ℂ fun s : ℂ ↦ exp (-(A : ℂ) * s)).differentiableOn).mul
      ((by fun_prop : Differentiable ℂ fun s : ℂ ↦ (1 + s) ^ k).differentiableOn.inv
        fun s hs ↦ pow_ne_zero _ (h1 s hs))
  have hgb : ∀ s : ℂ, 0 < s.re → ‖g s‖ ≤ max (C * 2 ^ k) 1 := by
    intro s hs
    have h2 : 1 + ‖s‖ ≤ 2 * ‖1 + s‖ := by
      have ha : 1 ≤ ‖1 + s‖ := by
        refine le_trans ?_ (re_le_norm _)
        simp only [add_re, one_re]
        linarith
      have hb' : ‖s‖ ≤ ‖1 + s‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [add_re, one_re, add_im, one_im, zero_add]
        nlinarith
      linarith
    have h3 : 0 < ‖1 + s‖ := norm_pos_iff.2 (h1 s hs)
    have he : ‖exp (-(A : ℂ) * s)‖ = (Real.exp (A * s.re))⁻¹ := by
      rw [norm_exp, ← Real.exp_neg]
      simp
    refine le_trans ?_ (le_max_left _ _)
    rw [hg]
    dsimp only
    rw [norm_mul, norm_mul, he, norm_inv, norm_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos h3 k), div_le_iff₀ (Real.exp_pos _)]
    calc ‖f s‖ ≤ C * Real.exp (A * s.re) * (1 + ‖s‖) ^ k := hb s hs
      _ ≤ C * Real.exp (A * s.re) * (2 * ‖1 + s‖) ^ k := by gcongr
      _ = C * 2 ^ k * ‖1 + s‖ ^ k * Real.exp (A * s.re) := by rw [mul_pow]; ring
  intro s hs
  have h := eq_zero_of_bounded_of_natCast hgd (le_max_right _ _) hgb (n₀ := n₀)
    (fun n hn hn0 ↦ by simp [hg, h0 n hn hn0]) s hs
  rw [hg] at h
  simpa [exp_ne_zero, pow_ne_zero k (h1 s hs)] using h

/-- The bound `|log t| t^{2σ'} ≤ K t^{σ/2}` for `0 ≤ t ≤ B` and `σ/2 < σ' < 3σ/2`, which
dominates the derivative of `t^{2s}` near `Re s = σ`. -/
private theorem abs_log_mul_rpow_two_mul_le {B t σ x : ℝ} (ht : 0 ≤ t) (htB : t ≤ B)
    (hx : σ / 2 < x) (hx' : x < 3 * σ / 2) :
    |Real.log t| * t ^ (2 * x) ≤
      (1 / (σ / 2) + Real.log (max B 1) * max B 1 ^ (5 * σ / 2)) * t ^ (σ / 2) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp
  · have e : t ^ (2 * x) = t ^ (2 * x - σ / 2) * t ^ (σ / 2) := by
      rw [← Real.rpow_add h, sub_add_cancel]
    rw [e, ← mul_assoc]
    gcongr
    exact abs_log_mul_rpow_le (le_max_right B 1) h (htB.trans (le_max_left B 1))
      (by linarith) (by linarith) (by linarith)

/-- The function `s ↦ ∫ G |F|^{2 s} dμ`, for bounded `F` and integrable `G |F|^{2 ε}` for all
`ε > 0`, is holomorphic in the half-plane `Re s > 0`. -/
theorem differentiableOn_integral_rpow {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {F : X → ℝ} {G : X → ℂ} {B : ℝ}
    (hF : MeasureTheory.AEStronglyMeasurable F μ) (hG : MeasureTheory.AEStronglyMeasurable G μ)
    (hF0 : ∀ x, 0 ≤ F x) (hFB : ∀ᵐ x ∂μ, F x ≤ B)
    (hint : ∀ ε : ℝ, 0 < ε → MeasureTheory.Integrable (fun x ↦ (F x ^ (2 * ε) : ℝ) * G x) μ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, (F x : ℂ) ^ (2 * s) * G x ∂μ) {s | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  set σ := s₀.re with hσ
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x ↦ (F x : ℂ) ^ (2 * s) * G x) μ := fun s ↦
    ((Complex.measurable_ofReal.comp_aemeasurable hF.aemeasurable).pow_const
      (2 * s)).aestronglyMeasurable.mul hG
  have hnorm : ∀ (s : ℂ), 0 < s.re → ∀ x, ‖(F x : ℂ) ^ (2 * s)‖ = F x ^ (2 * s.re) := by
    intro s hs x
    rw [norm_cpow_eq_rpow_re_of_nonneg (hF0 x)]
    · simp
    · simpa using hs.ne'
  have hball : ∀ s ∈ Metric.ball s₀ (σ / 2), σ / 2 < s.re ∧ s.re < 3 * σ / 2 := by
    intro s hs
    have h := (abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.1 hs)
    rw [sub_re, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hint0 : Integrable (fun x ↦ (F x : ℂ) ^ (2 * s₀) * G x) μ := by
    refine (hint σ hs₀).norm.mono' (hmeas s₀) (ae_of_all _ fun x ↦ ?_)
    simp [hnorm s₀ hs₀ x, abs_of_nonneg (Real.rpow_nonneg (hF0 x) _), ← hσ]
  set K := 1 / (σ / 2) + Real.log (max B 1) * max B 1 ^ (5 * σ / 2)
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (σ / 2),
      ‖2 * Real.log (F x) * (F x : ℂ) ^ (2 * s) * G x‖ ≤
        2 * K * ‖((F x ^ (2 * (σ / 4)) : ℝ) : ℂ) * G x‖ := by
    filter_upwards [hFB] with x hx s hs
    obtain ⟨h1, h2⟩ := hball s hs
    have hr : ‖((F x ^ (2 * (σ / 4)) : ℝ) : ℂ)‖ = F x ^ (σ / 2) := by
      rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hF0 x) _)]
      ring_nf
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm s (by linarith), hr, norm_real,
      Real.norm_eq_abs, RCLike.norm_ofNat]
    have key : |Real.log (F x)| * F x ^ (2 * s.re) ≤ K * F x ^ (σ / 2) :=
      abs_log_mul_rpow_two_mul_le (hF0 x) hx h1 h2
    calc 2 * |Real.log (F x)| * F x ^ (2 * s.re) * ‖G x‖
        = 2 * (|Real.log (F x)| * F x ^ (2 * s.re)) * ‖G x‖ := by ring
      _ ≤ 2 * (K * F x ^ (σ / 2)) * ‖G x‖ := by gcongr
      _ = 2 * K * (F x ^ (σ / 2) * ‖G x‖) := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun s x ↦ (F x : ℂ) ^ (2 * s) * G x)
    (F' := fun s x ↦ 2 * Real.log (F x) * (F x : ℂ) ^ (2 * s) * G x)
    (bound := fun x ↦ 2 * K * ‖((F x ^ (2 * (σ / 4)) : ℝ) : ℂ) * G x‖)
    (Metric.ball_mem_nhds s₀ (half_pos hs₀)) (Eventually.of_forall hmeas) hint0 ?_ hbound
    ((hint (σ / 4) (by positivity)).norm.const_mul _) ?_).2.differentiableAt
  · exact (((Complex.measurable_ofReal.comp
      (Real.measurable_log)).comp_aemeasurable hF.aemeasurable).aestronglyMeasurable.const_mul
        2).mul ((Complex.measurable_ofReal.comp_aemeasurable
        hF.aemeasurable).pow_const (2 * s₀)).aestronglyMeasurable |>.mul hG
  · refine ae_of_all _ fun x s hs ↦ ?_
    have hs0 : 0 < s.re := by linarith [(hball s hs).1]
    exact (hasDerivAt_ofReal_cpow_two_mul (hF0 x) hs0).mul_const (G x)

end HilbertPoints
