/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.DiscMeans

/-!
# A geometric comparison

Lemma 4.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The derivative of `arg` along a curve that avoids the real axis, as the imaginary part of the
derivative of its logarithm. -/
private theorem hasDerivAt_arg_of_im_ne_zero {g : ℝ → ℂ} {g' : ℂ} {y : ℝ}
    (hg : HasDerivAt g g' y) (hgim : (g y).im ≠ 0) :
    HasDerivAt (fun t ↦ (g t).arg) (g' / g y).im y := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hg.clog_real (Or.inr hgim))
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using h

/-- `d/dy arg(1 + y e^{iθ}) = sin θ / N`, `N = 1 + 2y cos θ + y²`. -/
private theorem hasDerivAt_arg_one_add_mul_exp {y θ : ℝ} (hy : 0 < y) (hs : 0 < Real.sin θ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t * Complex.exp (θ * Complex.I)).arg)
      (Real.sin θ / (1 + 2 * y * Real.cos θ + y ^ 2)) y := by
  have hpyth := Real.sin_sq_add_cos_sq θ
  have hre := Complex.exp_ofReal_mul_I_re θ
  have heim := Complex.exp_ofReal_mul_I_im θ
  set e := Complex.exp (θ * Complex.I)
  have hg : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) * e) e y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const e).const_add 1
  have hgim : (1 + (y : ℂ) * e).im ≠ 0 := by simpa [heim] using (mul_pos hy hs).ne'
  refine (hasDerivAt_arg_of_im_ne_zero hg hgim).congr_deriv ?_
  have hn : Complex.normSq (1 + y * e) = 1 + 2 * y * Real.cos θ + y ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hre, heim]
    linear_combination y ^ 2 * hpyth
  rw [Complex.div_im, hn]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, hre, heim]
  ring

/-- `d/dy arg(y + e^{iθ}) = -sin θ / N`, `N = 1 + 2y cos θ + y²`. -/
private theorem hasDerivAt_arg_add_exp (y : ℝ) {θ : ℝ} (hs : 0 < Real.sin θ) :
    HasDerivAt (fun t : ℝ ↦ (t + Complex.exp (θ * Complex.I)).arg)
      (-Real.sin θ / (1 + 2 * y * Real.cos θ + y ^ 2)) y := by
  have hpyth := Real.sin_sq_add_cos_sq θ
  have hre := Complex.exp_ofReal_mul_I_re θ
  have heim := Complex.exp_ofReal_mul_I_im θ
  set e := Complex.exp (θ * Complex.I)
  have hg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + e) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp.add_const e
  have hgim : ((y : ℂ) + e).im ≠ 0 := by simpa [heim] using hs.ne'
  refine (hasDerivAt_arg_of_im_ne_zero hg hgim).congr_deriv ?_
  have hn : Complex.normSq (y + e) = 1 + 2 * y * Real.cos θ + y ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, hre, heim]
    linear_combination hpyth
  rw [one_div, Complex.inv_im, hn]
  simp [heim]

/-- `arg(y + e^{iθ}) = arctan(sin θ / (y + cos θ)) ≤ sin θ / (y + cos θ)`. -/
private theorem arg_add_exp_le {y θ : ℝ} (hy : 0 < y + Real.cos θ) (hs : 0 < Real.sin θ) :
    (y + Complex.exp (θ * Complex.I)).arg ≤ Real.sin θ / (y + Real.cos θ) := by
  have hexpre := Complex.exp_ofReal_mul_I_re θ
  have heim := Complex.exp_ofReal_mul_I_im θ
  set e := Complex.exp (θ * Complex.I)
  have hre : 0 < ((y : ℂ) + e).re := by simpa [hexpre] using hy
  have hlt := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have harctan : ((y : ℂ) + e).arg = Real.arctan (Real.sin θ / (y + Real.cos θ)) := by
    rw [← Real.arctan_tan hlt.1 hlt.2, Complex.tan_arg]
    simp [hexpre, heim]
  rw [harctan]
  exact Real.arctan_le_self (div_nonneg hs.le hy.le)

/-- The function `F_θ(x) = arg(1 + x e^{iθ}) - x arg(x + e^{iθ})` of the proof of Lemma 4.1 is
nonnegative for `x ≥ 1`, `0 < θ < π`. -/
theorem mul_arg_le_arg {x θ : ℝ} (hx : 1 ≤ x) (hθ : θ ∈ Ioo 0 Real.pi) :
    x * (x + Complex.exp (θ * Complex.I)).arg ≤ (1 + x * Complex.exp (θ * Complex.I)).arg := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hc : -1 < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    rwa [Real.cos_pi] at this
  set F : ℝ → ℝ := fun y ↦ (1 + y * Complex.exp (θ * Complex.I)).arg -
    y * (y + Complex.exp (θ * Complex.I)).arg with hF
  have hF' (y : ℝ) (hy : 0 < y) : HasDerivAt F
      ((y + 1) * Real.sin θ / (1 + 2 * y * Real.cos θ + y ^ 2) -
        (y + Complex.exp (θ * Complex.I)).arg) y := by
    refine ((hasDerivAt_arg_one_add_mul_exp hy hs).sub
      ((hasDerivAt_id y).mul (hasDerivAt_arg_add_exp y hs))).congr_deriv ?_
    simp only [id]
    ring
  have hmono : MonotoneOn F (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y hy ↦ (hF' y (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;> rw [interior_Ici, mem_Ioi] at hy
    · exact (hF' y (zero_lt_one.trans hy)).differentiableAt.differentiableWithinAt
    rw [(hF' y (zero_lt_one.trans hy)).deriv, sub_nonneg]
    have hyc : 0 < y + Real.cos θ := by linarith
    refine (arg_add_exp_le hyc hs).trans (sub_nonneg.1 ?_)
    have hN : 0 < 1 + 2 * y * Real.cos θ + y ^ 2 := by
      nlinarith [sq_nonneg (y + Real.cos θ), Real.sin_sq_add_cos_sq θ, pow_pos hs 2]
    have hid : (y + 1) * Real.sin θ / (1 + 2 * y * Real.cos θ + y ^ 2) -
        Real.sin θ / (y + Real.cos θ) = Real.sin θ * (1 - Real.cos θ) * (y - 1) /
          ((1 + 2 * y * Real.cos θ + y ^ 2) * (y + Real.cos θ)) := by
      rw [div_sub_div _ _ hN.ne' hyc.ne']
      ring
    rw [hid]
    have : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
    have : 0 ≤ y - 1 := by linarith
    positivity
  have h := hmono self_mem_Ici hx hx
  have hF1 : F 1 = 0 := by simp [hF]
  rw [hF1] at h
  exact sub_nonneg.1 h

/-- `|r e^{it} - y|² = r² - 2 r y cos t + y²` for a real number `y`. -/
private theorem sq_norm_polarCoord_symm_sub (r t y : ℝ) :
    ‖Complex.polarCoord.symm (r, t) - y‖ ^ 2 = r ^ 2 - 2 * r * y * Real.cos t + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.polarCoord_symm_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_mul, add_zero, zero_add, sub_zero]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- For `x - 1 < r < x + 1` the circle `|u| = r` contains points `w = x + e^{iθ}` and
`v = 1 + x e^{iθ}`, `0 < θ < π`, and `x arg w ≤ arg v`. -/
private theorem exists_points_on_circle {x r : ℝ} (hx : 1 < x) (hr : 0 < r) (hr1 : x - 1 < r)
    (hr2 : r < x + 1) : ∃ w v : ℂ, ‖w‖ = r ∧ ‖v‖ = r ∧ w.re = (r ^ 2 + x ^ 2 - 1) / (2 * x) ∧
      v.re = (r ^ 2 - x ^ 2 + 1) / 2 ∧ 0 ≤ w.arg ∧ x * w.arg ≤ v.arg := by
  have : 0 < x := zero_lt_one.trans hx
  set C : ℝ := (r ^ 2 - 1 - x ^ 2) / (2 * x) with hC
  have hC1 : -1 < C := by
    rw [hC, lt_div_iff₀ (by positivity)]
    nlinarith
  have hC2 : C < 1 := by
    rw [hC, div_lt_iff₀ (by positivity)]
    nlinarith
  set θ := Real.arccos C
  have hθm : θ ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.2 hC2, (Real.arccos_le_pi C).lt_of_ne fun h ↦
      hC1.not_ge (Real.arccos_eq_pi.1 h)⟩
  have hcθ : Real.cos θ = C := Real.cos_arccos hC1.le hC2.le
  have hCx : 2 * x * C = r ^ 2 - 1 - x ^ 2 := by
    rw [hC]
    field_simp
  have hpyth := Real.sin_sq_add_cos_sq θ
  rw [hcθ] at hpyth
  set w : ℂ := x + Complex.exp (θ * Complex.I) with hw
  set v : ℂ := 1 + x * Complex.exp (θ * Complex.I) with hv
  have hwre : w.re = x + C := by simp [hw, Complex.exp_ofReal_mul_I_re, hcθ]
  have hvre : v.re = 1 + x * C := by simp [hv, Complex.exp_ofReal_mul_I_re, hcθ]
  have hwim : w.im = Real.sin θ := by simp [hw, Complex.exp_ofReal_mul_I_im]
  have hvim : v.im = x * Real.sin θ := by simp [hv, Complex.exp_ofReal_mul_I_im]
  refine ⟨w, v, ?_, ?_, ?_, ?_, ?_, mul_arg_le_arg hx.le hθm⟩
  · refine (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]
    linear_combination hpyth + hCx
  · refine (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hvre, hvim]
    linear_combination x ^ 2 * hpyth + hCx
  · rw [hwre, eq_div_iff (by positivity)]
    linear_combination hCx
  · rw [hvre]
    linear_combination hCx / 2
  · rw [Complex.arg_nonneg_iff, hwim]
    exact (Real.sin_pos_of_mem_Ioo hθm).le

/-- `cos (arg z) = re z / r` if `|z| = r > 0`. -/
private theorem cos_arg_of_norm_eq {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ = r) :
    Real.cos z.arg = z.re / r := by
  rw [Complex.cos_arg (norm_ne_zero_iff.1 (hz ▸ hr.ne')), hz]

/-- The arc of `|u| = r` in the disc `|u - x| < 1` lies between the arguments `±arg w`. -/
private theorem arc_subset_Ioo_arg {x r : ℝ} (hx : 0 < x) (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r)
    (hwre : w.re = (r ^ 2 + x ^ 2 - 1) / (2 * x)) (harg : 0 ≤ w.arg) :
    {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} ⊆
      Ioo (-w.arg) w.arg := by
  intro t ht
  have h1 := pow_lt_pow_left₀ ht.2 (norm_nonneg _) two_ne_zero
  rw [sq_norm_polarCoord_symm_sub, one_pow] at h1
  have h2 : Real.cos w.arg < Real.cos |t| := by
    rw [cos_arg_of_norm_eq hr hw, hwre, Real.cos_abs, div_lt_iff₀ hr, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 : |t| < w.arg := by
    by_contra h4
    exact h2.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi harg (abs_le.2 ⟨ht.1.1.le, ht.1.2.le⟩)
      (not_lt.1 h4))
  exact abs_lt.1 h3

/-- The arc of `|u| = r` between the arguments `±arg v` lies in the disc `|u - 1| < x`. -/
private theorem Ioo_arg_subset_arc {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr1 : x - 1 < r) {v : ℂ}
    (hv : ‖v‖ = r) (hvre : v.re = (r ^ 2 - x ^ 2 + 1) / 2) :
    Ioo (-v.arg) v.arg ⊆ {t ∈ Ioo (-Real.pi) Real.pi |
      ‖Complex.polarCoord.symm (r, t) - 1‖ < x ∧ x - 1 < r} := by
  intro t ht
  have h3 : |t| < v.arg := abs_lt.2 ht
  have hπ : v.arg ≤ Real.pi := Complex.arg_le_pi v
  refine ⟨abs_lt.1 (h3.trans_le hπ), ?_, hr1⟩
  have h2 : Real.cos v.arg < Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hπ h3
  rw [cos_arg_of_norm_eq hr hv, hvre, div_lt_iff₀ hr] at h2
  refine lt_of_pow_lt_pow_left₀ 2 hx.le ?_
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm, sq_norm_polarCoord_symm_sub]
  nlinarith

/-- The arcs of a circle `|u| = r` in the discs `|u - x| < 1` and `|u - 1| < x`: the length of the
first is at most `x⁻¹` times that of the second. -/
private theorem volume_arc_le {x r : ℝ} (hx : 1 < x) (hr : 0 < r) :
    volume {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} ≤
      ENNReal.ofReal x⁻¹ * volume {t ∈ Ioo (-Real.pi) Real.pi |
        ‖Complex.polarCoord.symm (r, t) - 1‖ < x ∧ x - 1 < r} := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rcases eq_empty_or_nonempty
    {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} with h | ⟨t₀, ht₀⟩
  · rw [h, measure_empty]
    exact zero_le
  have h0 := pow_lt_pow_left₀ ht₀.2 (norm_nonneg _) two_ne_zero
  rw [sq_norm_polarCoord_symm_sub, one_pow] at h0
  have hrx : (r - x) ^ 2 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t₀) (by positivity : 0 ≤ 2 * r * x)]
  have habs := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hrx)
  have hr1 : x - 1 < r := by linarith [habs.1]
  obtain ⟨w, v, hw, hv, hwre, hvre, hwarg, harg⟩ :=
    exists_points_on_circle hx hr hr1 (by linarith [habs.2])
  have harc : w.arg + w.arg ≤ x⁻¹ * (v.arg + v.arg) := by
    rw [inv_mul_eq_div, le_div_iff₀ hx0]
    linarith
  refine (measure_mono (arc_subset_Ioo_arg hx0 hr hw hwre hwarg)).trans
    (le_trans ?_ (mul_le_mul_right (measure_mono (Ioo_arg_subset_arc hx0 hr hr1 hv hvre)) _))
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (inv_nonneg.2 hx0.le)]
  simp only [sub_neg_eq_add]
  exact ENNReal.ofReal_le_ofReal harc

/-- Polar coordinates for a radial function on a subset of the plane. -/
private theorem lintegral_indicator_radial {S : Set ℂ} (hS : MeasurableSet S) {Φ : ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ u, S.indicator (fun u ↦ Φ ‖u‖) u =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * Φ r *
        volume {t ∈ Ioo (-Real.pi) Real.pi | Complex.polarCoord.symm (r, t) ∈ S} := by
  have hm : Measurable fun q : ℝ × ℝ ↦ Complex.polarCoord.symm q := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hf : Measurable (S.indicator fun u ↦ Φ ‖u‖) := (hΦ.comp measurable_norm).indicator hS
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        (hf.comp hm)).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hmr : Measurable fun t : ℝ ↦ Complex.polarCoord.symm (r, t) :=
    hm.comp measurable_prodMk_left
  have hpt (t : ℝ) : ENNReal.ofReal r • S.indicator (fun u ↦ Φ ‖u‖) (Complex.polarCoord.symm (r, t))
      = ((fun t ↦ Complex.polarCoord.symm (r, t)) ⁻¹' S).indicator
        (fun _ ↦ ENNReal.ofReal r * Φ r) t := by
    have hn : ‖Complex.polarCoord.symm (r, t)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases h : Complex.polarCoord.symm (r, t) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem
        (show t ∈ (fun t ↦ Complex.polarCoord.symm (r, t)) ⁻¹' S from h), hn, smul_eq_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem
        (show t ∉ (fun t ↦ Complex.polarCoord.symm (r, t)) ⁻¹' S from h), smul_zero]
  simp only [hpt]
  rw [lintegral_indicator_const (hmr hS), Measure.restrict_apply (hmr hS), inter_comm]
  rfl

/-- `∫_𝔻 F dA` is `π⁻¹` times the integral of `1_𝔻 F` for the Lebesgue measure. -/
private theorem lintegral_areaD_eq (F : ℂ → ℝ≥0∞) :
    ∫⁻ w, F w ∂areaD =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ w, (Metric.ball (0 : ℂ) 1).indicator F w := by
  rw [areaD, lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball]

/-- `∫ H(1 + x w) = x⁻² ∫ H` for `x > 0`, by the substitution `u = 1 + x w`. -/
private theorem lintegral_comp_one_add_mul {x : ℝ} (hx : 0 < x) {H : ℂ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w, H (1 + x * w) = ENNReal.ofReal (x ^ 2)⁻¹ * ∫⁻ u, H u := by
  have h1 : Measurable fun u ↦ H (1 + u) := hH.comp (measurable_const_add 1)
  have h2 := lintegral_map (μ := (volume : Measure ℂ)) h1 (measurable_const_smul x)
  rw [Measure.map_addHaar_smul volume hx.ne', lintegral_smul_measure, smul_eq_mul,
    Complex.finrank_real_complex, abs_of_pos (by positivity),
    lintegral_add_left_eq_self H (1 : ℂ)] at h2
  simpa only [Complex.real_smul] using h2.symm

/-- `∫_𝔻 Φ(|x + w|) dA(w) = π⁻¹ ∫_{|u - x| < 1} Φ(|u|)`, by the substitution `u = x + w`. -/
private theorem lintegral_areaD_norm_add (x : ℝ) (Φ : ℝ → ℝ≥0∞) :
    ∫⁻ w, Φ ‖x + w‖ ∂areaD = (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u, {u : ℂ | ‖u - x‖ < 1}.indicator (fun u ↦ Φ ‖u‖) u := by
  set S : Set ℂ := {u | ‖u - x‖ < 1} with hS
  rw [lintegral_areaD_eq, ← lintegral_add_left_eq_self (S.indicator fun u ↦ Φ ‖u‖) (x : ℂ)]
  congr 1
  refine lintegral_congr fun w ↦ ?_
  have h : (x : ℂ) + w ∈ S ↔ w ∈ Metric.ball (0 : ℂ) 1 := by
    simp [hS]
  by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hw, indicator_of_mem (h.2 hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.1 hw)]

/-- `∫_{x-1 < |1 + x w|, |w| < 1} Φ(|1 + x w|) dA(w) = π⁻¹ x⁻² ∫_{|u - 1| < x, |u| > x - 1} Φ(|u|)`,
by the substitution `u = 1 + x w`. -/
private theorem setLIntegral_areaD_norm_one_add_mul {x : ℝ} (hx : 0 < x) {Φ : ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ w in {w | x - 1 < ‖1 + x * w‖}, Φ ‖1 + x * w‖ ∂areaD =
      (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal (x ^ 2)⁻¹ *
        ∫⁻ u, {u : ℂ | ‖u - 1‖ < x ∧ x - 1 < ‖u‖}.indicator (fun u ↦ Φ ‖u‖) u) := by
  set T : Set ℂ := {u | ‖u - 1‖ < x ∧ x - 1 < ‖u‖} with hT
  have hTm : MeasurableSet T :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet.inter
      (measurableSet_lt measurable_const measurable_norm)
  have hm : MeasurableSet {w : ℂ | x - 1 < ‖1 + x * w‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← lintegral_indicator hm, lintegral_areaD_eq,
    ← lintegral_comp_one_add_mul hx ((show Measurable fun u : ℂ ↦ Φ ‖u‖ from
      hΦ.comp measurable_norm).indicator hTm)]
  congr 1
  refine lintegral_congr fun w ↦ ?_
  have h1 : ‖1 + (x : ℂ) * w - 1‖ = x * ‖w‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h2 : 1 + (x : ℂ) * w ∈ T ↔ w ∈ Metric.ball (0 : ℂ) 1 ∧ x - 1 < ‖1 + x * w‖ := by
    rw [hT, mem_ofPred_eq, h1, mem_ball_zero_iff, mul_lt_iff_lt_one_right hx]
  by_cases hT' : 1 + (x : ℂ) * w ∈ T
  · have h3 := h2.1 hT'
    have h4 : w ∈ {w : ℂ | x - 1 < ‖1 + x * w‖} := h3.2
    rw [indicator_of_mem h3.1, indicator_of_mem h4, indicator_of_mem hT']
  rw [indicator_of_notMem hT']
  by_cases hb : w ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hb,
      indicator_of_notMem (s := {w : ℂ | x - 1 < ‖1 + x * w‖}) fun h3 ↦ hT' (h2.2 ⟨hb, h3⟩)]
  · rw [indicator_of_notMem hb]

/-- The comparison in the plane: polar coordinates and `volume_arc_le` on each circle. -/
private theorem lintegral_indicator_norm_le {x : ℝ} (hx : 1 < x) {Φ : ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ u, {u : ℂ | ‖u - x‖ < 1}.indicator (fun u ↦ Φ ‖u‖) u ≤ ENNReal.ofReal x⁻¹ *
      ∫⁻ u, {u : ℂ | ‖u - 1‖ < x ∧ x - 1 < ‖u‖}.indicator (fun u ↦ Φ ‖u‖) u := by
  set S : Set ℂ := {u | ‖u - x‖ < 1}
  set T : Set ℂ := {u | ‖u - 1‖ < x ∧ x - 1 < ‖u‖} with hT
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hTm : MeasurableSet T :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet.inter
      (measurableSet_lt measurable_const measurable_norm)
  rw [lintegral_indicator_radial hSm hΦ, lintegral_indicator_radial hTm hΦ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [mul_left_comm (ENNReal.ofReal x⁻¹)]
  refine mul_le_mul_right ?_ _
  have hT' : {t ∈ Ioo (-Real.pi) Real.pi | Complex.polarCoord.symm (r, t) ∈ T} =
      {t ∈ Ioo (-Real.pi) Real.pi |
        ‖Complex.polarCoord.symm (r, t) - 1‖ < x ∧ x - 1 < r} := by
    ext t
    simp only [hT, mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hr]
  rw [hT']
  exact volume_arc_le hx hr

/-- The comparison of the areas in the proof of Lemma 4.1, for a radial function `Φ`: for `x > 1`,
`∫_𝔻 Φ(|x + w|) dA(w) ≤ x ∫_{x-1 < |1 + x w|, |w| < 1} Φ(|1 + x w|) dA(w)`. -/
theorem lintegral_areaD_le {x : ℝ} (hx : 1 < x) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ ‖x + w‖ ∂areaD ≤
      ENNReal.ofReal x * ∫⁻ w in {w | x - 1 < ‖1 + x * w‖}, Φ ‖1 + x * w‖ ∂areaD := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxx : ENNReal.ofReal x * ENNReal.ofReal (x ^ 2)⁻¹ = ENNReal.ofReal x⁻¹ := by
    rw [← ENNReal.ofReal_mul hx0.le]
    congr 1
    field_simp
  rw [lintegral_areaD_norm_add, setLIntegral_areaD_norm_one_add_mul hx0 hΦ,
    mul_left_comm (ENNReal.ofReal x), ← mul_assoc (ENNReal.ofReal x), hxx]
  exact mul_le_mul_right (lintegral_indicator_norm_le hx hΦ) _

/-- The integral means of `|z + c|^q` on the circle of radius `R > 0` are positive. -/
private theorem lintegral_circle_rpow_pos (q : ℝ) {R : ℝ} (hR : 0 < R) (c : ℂ) :
    0 < ∫⁻ z : Circle, ENNReal.ofReal (‖(R : ℂ) * z + c‖ ^ q) ∂haarC := by
  have hsub : {z : Circle | (R : ℂ) * z + c = 0}.Subsingleton := by
    intro z hz w hw
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    exact Circle.ext (mul_left_cancel₀ hR' (add_right_cancel (hz.trans hw.symm)))
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  have hae : ∀ᵐ z : Circle ∂haarC, 0 < ENNReal.ofReal (‖(R : ℂ) * z + c‖ ^ q) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsub.finite.measure_zero haarC)] with z hz
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) q)
  have hm : Measurable fun z : Circle ↦ ENNReal.ofReal (‖(R : ℂ) * z + c‖ ^ q) := by fun_prop
  refine (lintegral_pos_iff_support hm).2 (pos_iff_ne_zero.2 fun h0 ↦ ?_)
  have h1 : ∀ᵐ _z ∂haarC, False := by
    filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with z hz hz'
    exact hz' hz.ne'
  have : NeZero haarC := inferInstance
  exact this.out (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h1))

/-- Lemma 4.1 for `b = 1`. -/
private theorem discMean_lt_mul {q x : ℝ} (hq : -2 < q) (hx : 1 < x) (c : ℂ) :
    discMean q 1 x c < x * discMean q x 1 c := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  set M : ℝ → ℝ≥0∞ := fun R ↦ ∫⁻ z : Circle, ENNReal.ofReal (‖(R : ℂ) * z + c‖ ^ q) ∂haarC
    with hM
  have hMm : Measurable M :=
    Measurable.lintegral_prod_right (ν := haarC) (f := fun (R : ℝ) (z : Circle) ↦
      ENNReal.ofReal (‖(R : ℂ) * z + c‖ ^ q))
      (show Measurable fun y : ℝ × Circle ↦ ENNReal.ofReal (‖(y.1 : ℂ) * y.2 + c‖ ^ q) by
        fun_prop)
  have h1 : ENNReal.ofReal (discMean q x 1 c) = ∫⁻ w, M ‖1 + x * w‖ ∂areaD := by
    rw [ofReal_discMean hq hxC]
    simp only [add_comm (1 : ℂ), hM]
  have h2 : ENNReal.ofReal (discMean q 1 x c) = ∫⁻ w, M ‖x + w‖ ∂areaD := by
    rw [ofReal_discMean hq one_ne_zero]
    simp only [one_mul, add_comm (x : ℂ), hM]
  set S : Set ℂ := {w | x - 1 < ‖1 + x * w‖}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hfin : ∫⁻ w in S, M ‖1 + x * w‖ ∂areaD ≠ ∞ :=
    ne_top_of_le_ne_top (h1 ▸ ENNReal.ofReal_ne_top) (setLIntegral_le_lintegral _ _)
  have hcompl : 0 < ∫⁻ w in Sᶜ, M ‖1 + x * w‖ ∂areaD := by
    have hm : Measurable fun w : ℂ ↦ M ‖1 + x * w‖ := hMm.comp (by fun_prop)
    refine (setLIntegral_pos_iff hm).2 ?_
    set U : Set ℂ := {w | ‖1 + x * w‖ < x - 1}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    set w₀ : ℂ := -(x⁻¹ : ℝ) with hw₀
    have hw0 : 1 + (x : ℂ) * w₀ = 0 := by
      rw [hw₀]
      push_cast
      field_simp
      ring
    have hw1 : ‖w₀‖ < 1 := by
      rw [hw₀, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hx0.le)]
      exact inv_lt_one_of_one_lt₀ hx
    have hUpos : 0 < areaD U := by
      have h : 0 < volume (U ∩ Metric.ball (0 : ℂ) 1) :=
        (hU.inter Metric.isOpen_ball).measure_pos volume
          ⟨w₀, by simpa [U, hw0] using hx, by simpa using hw1⟩
      rw [areaD, smul_apply, Measure.restrict_apply hU.measurableSet, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) h.ne'
    have hne : ∀ᵐ w ∂areaD, w ≠ w₀ :=
      Measure.ae_smul_measure (ae_restrict_of_ae (volume.ae_ne w₀)) _
    refine hUpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hne] with w hw hwU
    have hwU' : ‖1 + (x : ℂ) * w‖ < x - 1 := hwU
    refine ⟨(lintegral_circle_rpow_pos q (norm_pos_iff.2 fun h ↦ hw ?_) c).ne', ?_⟩
    · exact mul_left_cancel₀ hxC (add_left_cancel (h.trans hw0.symm))
    · exact fun h : x - 1 < ‖1 + (x : ℂ) * w‖ ↦ lt_asymm h hwU'
  have hlt : ∫⁻ w in S, M ‖1 + x * w‖ ∂areaD < ∫⁻ w, M ‖1 + x * w‖ ∂areaD := by
    conv_rhs => rw [← lintegral_add_compl (fun w : ℂ ↦ M ‖1 + x * w‖) hSm]
    exact ENNReal.lt_add_right hfin hcompl.ne'
  have h3 : ENNReal.ofReal (discMean q 1 x c) < ENNReal.ofReal (x * discMean q x 1 c) := by
    rw [ENNReal.ofReal_mul hx0.le, h1, h2]
    exact (lintegral_areaD_le hx hMm).trans_lt (ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.2 hx0).ne' ENNReal.ofReal_ne_top hlt)
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1

/-- Homogeneity of `discMean`. -/
private theorem discMean_mul (q : ℝ) {b : ℝ} (hb : 0 < b) (a₁ a₂ c : ℂ) :
    discMean q (b * a₁) (b * a₂) (b * c) = b ^ q * discMean q a₁ a₂ c := by
  have h (z : Circle) (w : ℂ) : ‖(b : ℂ) * a₁ * w + b * a₂ * z + b * c‖ ^ q =
      b ^ q * ‖a₁ * w + a₂ * z + c‖ ^ q := by
    rw [show (b : ℂ) * a₁ * w + b * a₂ * z + b * c = b * (a₁ * w + a₂ * z + c) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le,
      Real.mul_rpow hb.le (norm_nonneg _)]
  simp only [discMean, h, integral_const_mul]

/-- **Lemma 4.1.** If `1 ≤ p < ∞` and `a > b > 0`, then
`a ∫_𝕋 ∫_𝔻 |a w + b z + c|^{p-2} dA(w) dm₁(z) > b ∫_𝕋 ∫_𝔻 |a z + b w + c|^{p-2} dA(w) dm₁(z)`
for every complex number `c`. -/
theorem lemma_4_1 (hp : 1 ≤ p) {a b : ℝ} (hb : 0 < b) (hab : b < a) (c : ℂ) :
    b * discMean (p - 2) b a c < a * discMean (p - 2) a b c := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha : (a : ℂ) = b * (a / b : ℝ) := by
    push_cast
    field_simp
  have hc : c = b * (c / b) := by field_simp
  have h := discMean_lt_mul (q := p - 2) (by linarith) ((one_lt_div hb).2 hab) (c / b)
  have h1 := discMean_mul (p - 2) hb 1 (a / b : ℝ) (c / b)
  have h2 := discMean_mul (p - 2) hb (a / b : ℝ) 1 (c / b)
  rw [mul_one, ← ha, ← hc] at h1 h2
  rw [h1, h2]
  calc b * (b ^ (p - 2) * discMean (p - 2) 1 (a / b : ℝ) (c / b))
      < b * (b ^ (p - 2) * (a / b * discMean (p - 2) (a / b : ℝ) 1 (c / b))) := by
        gcongr
    _ = a * (b ^ (p - 2) * discMean (p - 2) (a / b : ℝ) 1 (c / b)) := by
        field_simp

/-- Lemma 4.1 for the integrals of Theorem 1.2. -/
theorem mul_radialMean_lt [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c k‖ < ‖c j‖) :
    ‖c k‖ * radialMean (p - 2) c k < ‖c j‖ * radialMean (p - 2) c j := by
  have hq : -2 < p - 2 := by linarith
  have hj : c j ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  rcases eq_or_ne (c k) 0 with hk | hk
  · rw [hk, norm_zero, zero_mul]
    exact mul_pos (norm_pos_iff.2 hj) (radialMean_pos hq hj)
  have hjk : j ≠ k := fun e ↦ h.ne (by rw [e])
  have hD : (Finset.univ.erase k).erase j = (Finset.univ.erase j).erase k :=
    Finset.erase_right_comm
  have h1 := integrable_discMean_sum (k := k) hq hj
  have h2 := integrable_discMean_sum (k := j) hq hk
  rw [radialMean_eq_integral_discMean hq hj hjk, radialMean_eq_integral_discMean hq hk hjk.symm,
    ← sub_pos]
  rw [hD] at h2 ⊢
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (h1.const_mul _) (h2.const_mul _)]
  have hlt (z : ι → Circle) :
      ‖c k‖ * discMean (p - 2) (c k) (c j) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) <
        ‖c j‖ * discMean (p - 2) (c j) (c k)
          (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) := by
    rw [discMean_norm, discMean_norm _ (c j)]
    exact lemma_4_1 hp (norm_pos_iff.2 hk) h _
  refine (integral_pos_iff_support_of_nonneg (fun z ↦ (sub_pos.2 (hlt z)).le)
    ((h1.const_mul _).sub (h2.const_mul _))).2 ?_
  rw [show Function.support _ = univ from
    eq_univ_of_forall fun z ↦ (sub_pos.2 (hlt z)).ne', measure_univ]
  exact one_pos

end HilbertPoints
