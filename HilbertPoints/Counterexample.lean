/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert
public import HilbertPoints.Recursions
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Conjecture 3.1 is false

This module is not in the paper. For `p < 2` close to `2` there is `0 < b < 1` such that
`z₁ + z₂ + b z₃` is a Hilbert point in `H^p(𝕋³)`, so the nonzero coefficients of a `1`-homogeneous
Hilbert point do not always have the same modulus if `1 ≤ p < 2`. Theorem 1.4 (`p > 2`) and the case
`d = 2` are not affected.

With `I_j(b)` the integrals of Theorem 1.2 for `z₁ + z₂ + b z₃`, `I₁ = I₂`, and `I₃ > I₁` for small
`b`, while `I₃ < I₁` for a fixed `b` if `p` is close to `2`; hence `I₁ = I₂ = I₃` for some `b`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-! ### The disc and the circle -/

private lemma ae_norm_lt_one : ∀ᵐ w ∂areaD, ‖w‖ < 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  simpa using hw

private lemma ae_add_ne_zero {a : ℂ} (ha : a ≠ 0) (c : ℂ) : ∀ᵐ w ∂areaD, a * w + c ≠ 0 := by
  have h0 : areaD {-c / a} = 0 := by
    rw [areaD, smul_apply, smul_eq_mul]
    simp
  filter_upwards [compl_mem_ae_iff.2 h0] with w hw h
  refine hw ?_
  rw [mem_singleton_iff, eq_div_iff ha]
  linear_combination h

/-- The disc is invariant under rotations. -/
private lemma integral_areaD_rotation (u : Circle) (f : ℂ → ℝ) :
    ∫ w, f (u * w) ∂areaD = ∫ w, f w ∂areaD := by
  have h := (rotation u).measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have e : rotation u ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    rw [LinearIsometryEquiv.preimage_ball, map_zero]
  rw [e] at h
  simp only [areaD, integral_smul_measure]
  congr 1
  exact h.integral_comp (rotation u).toHomeomorph.measurableEmbedding f

/-- Jensen's formula on the circle. -/
private lemma integral_log_norm_coe_mul_add (v : Circle) (e : ℂ) :
    ∫ u : Circle, Real.log ‖(v : ℂ) * u + e‖ ∂haarC = Real.posLog ‖e‖ := by
  have h (u : Circle) : ‖(v : ℂ) * u + e‖ = ‖(u : ℂ) + e / v‖ := by
    have : (v : ℂ) * u + e = v * (u + e / v) := by
      have := Circle.coe_ne_zero v
      field_simp
    rw [this, norm_mul, Circle.norm_coe, one_mul]
  simp only [h]
  have hm : Measurable fun u : Circle ↦ Real.log ‖(u : ℂ) + e / v‖ := by fun_prop
  rw [recursions_integral_haarC (h := fun u : ℂ ↦ Real.log ‖u + e / v‖)
    hm.aestronglyMeasurable, circleAverage_log_norm_add_const_eq_posLog, norm_div,
    Circle.norm_coe, div_one]

/-! ### Integrals on the product of the torus and the disc -/

/-- `|a w + g(z)|^q` is integrable on `𝕋³ × 𝔻` for `q > -2`, `a ≠ 0`, `g` bounded. -/
private lemma integrable_norm_add_rpow {q : ℝ} (hq : -2 < q) {a : ℂ} (ha : a ≠ 0)
    {g : (Fin 3 → Circle) → ℂ} (hg : Measurable g) {R : ℝ} (hR : ∀ z, ‖g z‖ ≤ R) :
    Integrable (fun x : (Fin 3 → Circle) × ℂ ↦ ‖a * x.2 + g x.1‖ ^ q)
      ((haarT (Fin 3)).prod areaD) := by
  obtain ⟨C, hC⟩ := exists_lintegral_areaD_le hq ha R
  have hm : Measurable fun x : (Fin 3 → Circle) × ℂ ↦ ‖a * x.2 + g x.1‖ ^ q := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ by positivity),
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ hC (g z) (hR z)) ?_
  simp

/-- The coefficients `(1, 1, b)`. -/
private abbrev cb (b : ℝ) : Fin 3 → ℂ := ![1, 1, (b : ℂ)]

/-- The sum of the terms of `z₁ + z₂ + b z₃` other than the `j`-th one. -/
private abbrev rest (b : ℝ) (j : Fin 3) (z : Fin 3 → Circle) : ℂ :=
  ∑ i ∈ Finset.univ.erase j, cb b i * z i

private lemma rest_zero (b : ℝ) (z : Fin 3 → Circle) : rest b 0 z = z 1 + b * z 2 := by
  rw [rest, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
  simp [cb]
  ring

private lemma rest_two (b : ℝ) (z : Fin 3 → Circle) : rest b 2 z = z 0 + z 1 := by
  rw [rest, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
  simp [cb]

private lemma measurable_rest (b : ℝ) (j : Fin 3) : Measurable (rest b j) := by
  unfold rest
  fun_prop

private lemma norm_rest_le (b : ℝ) (j : Fin 3) (z : Fin 3 → Circle) :
    ‖rest b j z‖ ≤ ∑ i, ‖cb b i‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Circle.norm_coe, mul_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _

private lemma integrable_rest_rpow {q b : ℝ} (hq : -2 < q) {j : Fin 3} (hj : cb b j ≠ 0) :
    Integrable (fun x : (Fin 3 → Circle) × ℂ ↦ ‖cb b j * x.2 + rest b j x.1‖ ^ q)
      ((haarT (Fin 3)).prod areaD) :=
  integrable_norm_add_rpow hq hj (measurable_rest b j) (norm_rest_le b j)

private lemma radialMean_eq_prod {q b : ℝ} (hq : -2 < q) {j : Fin 3} (hj : cb b j ≠ 0) :
    radialMean q (cb b) j = ∫ x, ‖cb b j * x.2 + rest b j x.1‖ ^ q
      ∂(haarT (Fin 3)).prod areaD := by
  rw [radialMean_eq_integral_areaD hq hj, integral_prod _ (integrable_rest_rpow hq hj)]

private lemma cb_ne_zero (b : ℝ) : cb b ≠ 0 := fun h ↦ by
  simpa [cb] using congrFun h 0

private lemma cb_two_ne_zero {b : ℝ} (hb : 0 < b) : cb b 2 ≠ 0 := by
  simpa [cb] using hb.ne'

private lemma cb_zero_ne_zero (b : ℝ) : cb b 0 ≠ 0 := by simp [cb]

private lemma radialMean_one_eq_zero (q b : ℝ) :
    radialMean q (cb b) 1 = radialMean q (cb b) 0 :=
  radialMean_eq_of_norm_eq (by simp [cb])

/-! ### `I₃ > I₁` for small `b` -/

private lemma lin_cb_zero (z : Fin 3 → Circle) : lin (cb 0) z = z 0 + z 1 := by
  simp [lin, linForm, cb, Fin.sum_univ_three]

/-- The value of `I₁` at `b = 0`. -/
private lemma rieszCoeff_cb_zero {p : ℝ} (hp : 1 ≤ p) :
    rieszCoeff p (cb 0) 0 =
      ((Real.Gamma (p + 1) / (2 * Real.Gamma (p / 2 + 1) ^ 2) : ℝ) : ℂ) := by
  have h01 : rieszCoeff p (cb 0) 1 = rieszCoeff p (cb 0) 0 := by
    rw [rieszCoeff_eq hp, rieszCoeff_eq hp, radialMean_one_eq_zero]
    simp [cb]
  have hint (j : Fin 3) : Integrable (fun z ↦ dualFun p (lin (cb 0)) z *
      conj (mono (Finsupp.single j 1) z)) (haarT (Fin 3)) :=
    integrable_mul_conj_mono (isRieszProj_lin hp (cb 0)).integrable _
  have hsum : rieszCoeff p (cb 0) 0 + rieszCoeff p (cb 0) 1 =
      ((∫ z, ‖(z 0 : ℂ) + z 1‖ ^ p ∂haarT (Fin 3) : ℝ) : ℂ) := by
    rw [rieszCoeff, rieszCoeff, coeff, coeff, ← integral_add (hint 0) (hint 1),
      ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [mono_single, zpow_one, ← mul_add, ← map_add, ← lin_cb_zero, dualFun]
    rw [mul_assoc, Complex.mul_conj']
    rcases eq_or_ne (lin (cb 0) z) 0 with h | h
    · simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add (norm_pos_iff.2 h)]
      norm_num
  rw [h01, recursions_integral_norm_add_rpow (by linarith) (by decide : (0 : Fin 3) ≠ 1)] at hsum
  rw [show rieszCoeff p (cb 0) 0 = (rieszCoeff p (cb 0) 0 + rieszCoeff p (cb 0) 0) / 2 by ring,
    hsum]
  push_cast
  ring

private lemma continuous_cb : Continuous cb := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  exacts [continuous_const, continuous_const, Complex.continuous_ofReal]

private lemma radialMean_eq_re_rieszCoeff {p b : ℝ} (hp : 1 ≤ p) (j : Fin 3) {t : ℝ}
    (ht : cb b j = t) (ht0 : t ≠ 0) :
    radialMean (p - 2) (cb b) j = (rieszCoeff p (cb b) j).re / (p / 2 * t) := by
  have hp0 : p ≠ 0 := by linarith
  have h : rieszCoeff p (cb b) j = ((p / 2 * t * radialMean (p - 2) (cb b) j : ℝ) : ℂ) := by
    rw [rieszCoeff_eq hp, ht]
    push_cast
    ring
  rw [h, Complex.ofReal_re, mul_div_cancel_left₀]
  exact mul_ne_zero (div_ne_zero hp0 two_ne_zero) ht0

private lemma continuous_re_rieszCoeff {p : ℝ} (hp : 1 ≤ p) (j : Fin 3) :
    Continuous fun b : ℝ ↦ (rieszCoeff p (cb b) j).re := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  exact Complex.continuous_re.continuousAt.comp
    ((continuousAt_rieszCoeff hp (cb_ne_zero b) j).comp continuous_cb.continuousAt)

/-- The limit of `I₁` as `b → 0`. -/
private lemma tendsto_radialMean_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun b : ℝ ↦ radialMean (p - 2) (cb b) 0) (𝓝[>] 0)
      (𝓝 (Real.Gamma p / Real.Gamma (p / 2 + 1) ^ 2)) := by
  have h (b : ℝ) : radialMean (p - 2) (cb b) 0 = (rieszCoeff p (cb b) 0).re / (p / 2 * 1) :=
    radialMean_eq_re_rieszCoeff hp.le 0 (by simp [cb]) one_ne_zero
  have e : (rieszCoeff p (cb 0) 0).re / (p / 2 * 1) =
      Real.Gamma p / Real.Gamma (p / 2 + 1) ^ 2 := by
    rw [rieszCoeff_cb_zero hp.le, Complex.ofReal_re, Real.Gamma_add_one (by linarith : p ≠ 0)]
    have : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    have : p ≠ 0 := by linarith
    field_simp
  simp only [h]
  rw [← e]
  exact (((continuous_re_rieszCoeff hp.le 0).div_const _).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-- The lower bound `I₃(b) ≥ ∫ (|z₁ + z₂| + b)^{p-2}`. -/
private lemma integral_le_radialMean_two {p b : ℝ} (hp : 1 < p) (hp2 : p < 2) (hb : 0 < b) :
    ∫ z : Fin 3 → Circle, (‖(z 0 : ℂ) + z 1‖ + b) ^ (p - 2) ∂haarT (Fin 3) ≤
      radialMean (p - 2) (cb b) 2 := by
  have hq : -2 < p - 2 := by linarith
  have hj := cb_two_ne_zero hb
  have hi := integrable_rest_rpow hq hj
  rw [radialMean_eq_prod hq hj, integral_prod _ hi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ by positivity)
    hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae] with z hz
  have hle : ∀ᵐ w ∂areaD, (‖(z 0 : ℂ) + z 1‖ + b) ^ (p - 2) ≤
      ‖cb b 2 * w + rest b 2 z‖ ^ (p - 2) := by
    filter_upwards [ae_norm_lt_one, ae_add_ne_zero hj (rest b 2 z)] with w hw h0
    refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h0) ?_ (by linarith)
    have hc : cb b 2 = b := by simp [cb]
    rw [rest_two, hc, add_comm ‖_‖]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul, Complex.norm_of_nonneg hb.le]
    exact mul_le_of_le_one_right hb.le hw.le
  have := integral_mono_ae (integrable_const _) hz hle
  simpa using this

/-- The limit of the lower bound of `I₃` as `b → 0`. -/
private lemma tendsto_integral_add_rpow {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    Tendsto (fun b : ℝ ↦ ∫ z : Fin 3 → Circle, (‖(z 0 : ℂ) + z 1‖ + b) ^ (p - 2)
      ∂haarT (Fin 3)) (𝓝[>] 0) (𝓝 (Real.Gamma (p - 1) / Real.Gamma (p / 2) ^ 2)) := by
  have e : Real.Gamma (p - 1) / Real.Gamma (p / 2) ^ 2 =
      ∫ z : Fin 3 → Circle, ‖(z 0 : ℂ) + z 1‖ ^ (p - 2) ∂haarT (Fin 3) := by
    rw [recursions_integral_norm_add_rpow (by linarith) (by decide : (0 : Fin 3) ≠ 1),
      show p - 2 + 1 = p - 1 by ring, show (p - 2) / 2 + 1 = p / 2 by ring]
  have hpos : 0 < Real.Gamma (p - 1) / Real.Gamma (p / 2) ^ 2 := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p - 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p / 2)
    positivity
  have hi : Integrable (fun z : Fin 3 → Circle ↦ ‖(z 0 : ℂ) + z 1‖ ^ (p - 2)) (haarT (Fin 3)) :=
    Integrable.of_integral_ne_zero (by rw [← e]; exact hpos.ne')
  have hne : ∀ᵐ z ∂haarT (Fin 3), (z 0 : ℂ) + z 1 ≠ 0 := by
    filter_upwards [ae_lin_ne_zero (cb_ne_zero 0)] with z hz
    rwa [lin_cb_zero] at hz
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun b ↦ ?_) ?_ hi ?_
  · exact (by fun_prop : Measurable fun z : Fin 3 → Circle ↦
      (‖(z 0 : ℂ) + z 1‖ + b) ^ (p - 2)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : (0 : ℝ) < b := hb
    filter_upwards [hne] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hz) (by linarith) (by linarith)
  · filter_upwards [hne] with z hz
    have : ContinuousAt (fun b : ℝ ↦ (‖(z 0 : ℂ) + z 1‖ + b) ^ (p - 2)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by simpa using hz))
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds

/-- For `1 < p < 2` and small `b > 0`, `I₃ > I₁` for the polynomial `z₁ + z₂ + b z₃`. -/
theorem eventually_radialMean_zero_lt {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ b : ℝ in 𝓝[>] 0,
      radialMean (p - 2) ![1, 1, (b : ℂ)] 0 < radialMean (p - 2) ![1, 1, (b : ℂ)] 2 := by
  have hlt : Real.Gamma p / Real.Gamma (p / 2 + 1) ^ 2 <
      Real.Gamma (p - 1) / Real.Gamma (p / 2) ^ 2 := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p - 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p / 2)
    have e1 : Real.Gamma p = (p - 1) * Real.Gamma (p - 1) := by
      rw [← Real.Gamma_add_one (by linarith : p - 1 ≠ 0), sub_add_cancel]
    rw [e1, Real.Gamma_add_one (by linarith : p / 2 ≠ 0), div_lt_div_iff₀ (by positivity)
      (by positivity)]
    have h4 : p - 1 < (p / 2) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hp2) (sub_pos.2 hp2)]
    have hpos : 0 < Real.Gamma (p - 1) * Real.Gamma (p / 2) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right h4 hpos]
  obtain ⟨m, h1, h2⟩ := exists_between hlt
  filter_upwards [(tendsto_radialMean_zero hp).eventually_lt_const h1,
    (tendsto_integral_add_rpow hp hp2).eventually_const_lt h2, self_mem_nhdsWithin] with b h3 h4 hb
  exact h3.trans (h4.trans_le (integral_le_radialMean_two hp hp2 hb))

private lemma norm_add_le_norm_one_add {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖w + b‖ ≤ ‖1 + b * w‖ := by
  have key : ‖1 + b * w‖ ^ 2 - ‖w + b‖ ^ 2 = (1 - b ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have h1 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have h2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  nlinarith [mul_nonneg h1 h2]

private lemma continuous_posLog_norm {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun w ↦ Real.posLog ‖f w‖ :=
  Real.continuous_posLog.comp hf.norm

/-- A function bounded on the disc and continuous is integrable for the area measure. -/
private lemma integrable_posLog_norm {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ ≤ R) :
    Integrable (fun w ↦ Real.posLog ‖f w‖) areaD := by
  refine Integrable.of_bound (continuous_posLog_norm hf).aestronglyMeasurable
    (Real.posLog R) ?_
  filter_upwards [ae_norm_lt_one] with w hw
  rw [Real.norm_of_nonneg Real.posLog_nonneg]
  exact Real.posLog_le_posLog ((neg_one_lt_zero.le).trans (norm_nonneg _)) (hR w hw)

/-- Lemma 3.1 with the logarithm: `∫_𝔻 log⁺|w + b| dA(w) < ∫_𝔻 log⁺|1 + b w| dA(w)` for
`0 < b < 1`. -/
theorem integral_posLog_lt {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∫ w : ℂ, Real.posLog ‖w + b‖ ∂areaD < ∫ w : ℂ, Real.posLog ‖1 + b * w‖ ∂areaD := by
  have hb0 := hb.1
  have hf : Continuous fun w : ℂ ↦ w + (b : ℂ) := by fun_prop
  have hg : Continuous fun w : ℂ ↦ 1 + (b : ℂ) * w := by fun_prop
  have hif := integrable_posLog_norm hf (R := 1 + b) fun w hw ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hb0.le]
    linarith
  have hig := integrable_posLog_norm hg (R := 1 + b) fun w hw ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hb0.le]
    exact add_le_add_right (mul_le_of_le_one_right hb0.le hw.le) _
  rw [← sub_pos, ← integral_sub hig hif]
  have h0 : 0 ≤ᵐ[areaD] fun w : ℂ ↦
      Real.posLog ‖1 + b * w‖ - Real.posLog ‖w + b‖ := by
    filter_upwards [ae_norm_lt_one] with w hw
    exact sub_nonneg.2 (Real.posLog_le_posLog ((neg_one_lt_zero.le).trans (norm_nonneg _))
      (norm_add_le_norm_one_add hb hw))
  rw [integral_pos_iff_support_of_nonneg_ae h0 (hig.sub hif)]
  set U : Set ℂ := Metric.ball 0 1 ∩
    {w | Real.posLog ‖w + b‖ < Real.posLog ‖1 + b * w‖}
  have hUo : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt (continuous_posLog_norm hf) (continuous_posLog_norm hg))
  have hhalf : (1 / 2 : ℂ) ∈ U := by
    have e1 : ‖(1 / 2 : ℂ) + b‖ = 1 / 2 + b := by
      rw [show (1 / 2 : ℂ) + b = ((1 / 2 + b : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by linarith)]
    have e2 : ‖1 + (b : ℂ) * (1 / 2)‖ = 1 + b / 2 := by
      rw [show 1 + (b : ℂ) * (1 / 2) = ((1 + b / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by linarith)]
    refine ⟨by norm_num, ?_⟩
    rw [mem_ofPred_eq, e1, e2, Real.posLog_eq_log (x := 1 + b / 2)
      (by rw [abs_of_pos (by linarith)]; linarith), Real.posLog_def]
    have h1 : 0 < Real.log (1 + b / 2) := Real.log_pos (by linarith)
    exact max_lt h1 (Real.log_lt_log (by linarith) (by linarith [hb.2]))
  have hUpos : 0 < areaD U := by
    have hsub : U ⊆ Metric.ball 0 1 := inter_subset_left
    rw [areaD, smul_apply, Measure.restrict_apply hUo.measurableSet,
      inter_eq_self_of_subset_left hsub, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (hUo.measure_pos volume ⟨_, hhalf⟩).ne'
  exact hUpos.trans_le (measure_mono fun w hw ↦ sub_ne_zero.2 hw.2.ne')

/-! ### The limit `p → 2` -/

private lemma abs_log_le_rpow {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ 4 * (x ^ (-(1 / 2) : ℝ) + x) := by
  have h0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := by positivity
  rcases le_or_gt 1 x with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_self hx.le]
  · rw [abs_of_nonpos (Real.log_nonpos hx.le h.le)]
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(1 / 2) : ℝ))
    rw [Real.log_rpow hx] at this
    linarith

/-- The bound for the difference quotients of `q ↦ x^q` at `0`. -/
private lemma abs_rpow_sub_one_div_le {x q : ℝ} (hx : 0 < x) (hq : -(1 / 4) ≤ q) (hq0 : q < 0) :
    |(x ^ q - 1) / q| ≤ 4 * (x ^ (-(1 / 2) : ℝ) + x) := by
  have h0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := by positivity
  have hxq : x ^ q = Real.exp (q * Real.log x) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  rcases le_or_gt 1 x with h | h
  · have := Real.log_nonneg h
    have h1 : x ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h hq0.le
    rw [abs_of_nonneg (div_nonneg_of_nonpos (by linarith) hq0.le), div_le_iff_of_neg hq0]
    have h2 := Real.add_one_le_exp (q * Real.log x)
    rw [← hxq] at h2
    have h3 : Real.log x ≤ 4 * (x ^ (-(1 / 2) : ℝ) + x) := by
      linarith [Real.log_le_self hx.le]
    nlinarith [mul_le_mul_of_nonpos_left h3 hq0.le]
  · have := Real.log_nonpos hx.le h.le
    have h1 : 1 ≤ x ^ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h.le hq0.le
    rw [abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by linarith) hq0.le), ← neg_div,
      neg_sub, div_le_iff_of_neg hq0]
    -- `x ^ q - 1 ≤ (q log x) x ^ q`
    have h2 : x ^ q - 1 ≤ q * Real.log x * x ^ q := by
      have := Real.add_one_le_exp (-(q * Real.log x))
      rw [Real.exp_neg, ← hxq] at this
      have hpos : 0 < x ^ q := by positivity
      have := mul_le_mul_of_nonneg_right this hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    have h3 : x ^ q ≤ x ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx h.le hq
    have h4 : -Real.log x ≤ 4 * x ^ (-(1 / 4) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(1 / 4) : ℝ))
      rw [Real.log_rpow hx] at this
      linarith
    have h5 : x ^ (-(1 / 4) : ℝ) * x ^ (-(1 / 4) : ℝ) = x ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hx]
      norm_num
    have h6 : -Real.log x * x ^ q ≤ 4 * x ^ (-(1 / 2) : ℝ) := by
      have := mul_le_mul h4 h3 (by positivity) (by positivity)
      rwa [mul_assoc, h5] at this
    have h7 : -Real.log x * x ^ q ≤ 4 * (x ^ (-(1 / 2) : ℝ) + x) := by linarith
    nlinarith [mul_le_mul_of_nonpos_left h7 hq0.le]

private lemma ae_prod_norm_pos {b : ℝ} {j : Fin 3} (hj : cb b j ≠ 0) :
    ∀ᵐ x ∂(haarT (Fin 3)).prod areaD, 0 < ‖cb b j * x.2 + rest b j x.1‖ := by
  have hm : Measurable fun x : (Fin 3 → Circle) × ℂ ↦ cb b j * x.2 + rest b j x.1 :=
    (measurable_snd.const_mul _).add ((measurable_rest b j).comp measurable_fst)
  simp only [norm_pos_iff]
  rw [Measure.ae_prod_iff_ae_ae]
  · exact Eventually.of_forall fun z ↦ ae_add_ne_zero hj (rest b j z)
  · exact (hm (measurableSet_singleton 0)).compl

private lemma integrable_dominator {b : ℝ} {j : Fin 3} (hj : cb b j ≠ 0) :
    Integrable (fun x : (Fin 3 → Circle) × ℂ ↦
      4 * (‖cb b j * x.2 + rest b j x.1‖ ^ (-(1 / 2) : ℝ) + ‖cb b j * x.2 + rest b j x.1‖))
      ((haarT (Fin 3)).prod areaD) := by
  refine ((integrable_rest_rpow (by norm_num) hj).add ?_).const_mul 4
  have h := integrable_rest_rpow (q := 1) (b := b) (by norm_num) hj
  simpa only [Real.rpow_one] using h

private lemma integrable_log_rest {b : ℝ} {j : Fin 3} (hj : cb b j ≠ 0) :
    Integrable (fun x : (Fin 3 → Circle) × ℂ ↦ Real.log ‖cb b j * x.2 + rest b j x.1‖)
      ((haarT (Fin 3)).prod areaD) := by
  have hm : Measurable fun x : (Fin 3 → Circle) × ℂ ↦ cb b j * x.2 + rest b j x.1 :=
    (measurable_snd.const_mul _).add ((measurable_rest b j).comp measurable_fst)
  refine (integrable_dominator hj).mono' (Real.measurable_log.comp hm.norm).aestronglyMeasurable ?_
  filter_upwards [ae_prod_norm_pos hj] with x hx
  exact abs_log_le_rpow hx

/-- `(I_j - 1) / (p - 2)` tends to the integral of the logarithm. -/
private lemma tendsto_radialMean_sub_one {b : ℝ} {j : Fin 3} (hj : cb b j ≠ 0) :
    Tendsto (fun p : ℝ ↦ (radialMean (p - 2) (cb b) j - 1) / (p - 2)) (𝓝[<] 2)
      (𝓝 (∫ x, Real.log ‖cb b j * x.2 + rest b j x.1‖ ∂(haarT (Fin 3)).prod areaD)) := by
  have hev : ∀ᶠ p : ℝ in 𝓝[<] 2, p ∈ Ioo (7 / 4 : ℝ) 2 := Ioo_mem_nhdsLT (by norm_num)
  have e : (fun p : ℝ ↦ (radialMean (p - 2) (cb b) j - 1) / (p - 2)) =ᶠ[𝓝[<] 2]
      fun p ↦ ∫ x, (‖cb b j * x.2 + rest b j x.1‖ ^ (p - 2) - 1) / (p - 2)
        ∂(haarT (Fin 3)).prod areaD := by
    filter_upwards [hev] with p hp
    have hq : -2 < p - 2 := by linarith [hp.1]
    rw [integral_div, integral_sub (integrable_rest_rpow hq hj) (integrable_const _),
      radialMean_eq_prod hq hj]
    simp
  refine Tendsto.congr' e.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun p ↦ ?_) ?_
    (integrable_dominator hj) ?_
  · have hm : Measurable fun x : (Fin 3 → Circle) × ℂ ↦ cb b j * x.2 + rest b j x.1 :=
      (measurable_snd.const_mul _).add ((measurable_rest b j).comp measurable_fst)
    exact (((hm.norm.pow_const (p - 2)).sub_const 1).div_const _).aestronglyMeasurable
  · filter_upwards [hev] with p hp
    filter_upwards [ae_prod_norm_pos hj] with x hx
    exact abs_rpow_sub_one_div_le hx (by linarith [hp.1]) (by linarith [hp.2])
  · filter_upwards [ae_prod_norm_pos hj] with x hx
    have hd : HasDerivAt (fun p : ℝ ↦ ‖cb b j * x.2 + rest b j x.1‖ ^ (p - 2))
        (Real.log ‖cb b j * x.2 + rest b j x.1‖) 2 := by
      have := ((hasDerivAt_id (2 : ℝ)).sub_const 2).const_rpow hx
      simpa using this
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy)).congr fun p ↦ ?_
    rw [slope_def_field, sub_self, Real.rpow_zero]

/-- Averaging in the second variable: the torus measure is invariant. -/
private lemma integral_eq_integral_mulSingle {F : (Fin 3 → Circle) → ℝ}
    (hF : Integrable F (haarT (Fin 3))) :
    ∫ z, F z ∂haarT (Fin 3) =
      ∫ z, (∫ u, F (Pi.mulSingle 1 u * z) ∂haarC) ∂haarT (Fin 3) := by
  have : haarC.IsHaarMeasure := by unfold haarC; infer_instance
  have : IsProbabilityMeasure haarC := ⟨by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  let f : Circle × (Fin 3 → Circle) →* (Fin 3 → Circle) :=
    (MonoidHom.mulSingle (fun _ : Fin 3 ↦ Circle) 1).coprod (MonoidHom.id _)
  have hf (x : Circle × (Fin 3 → Circle)) : f x = Pi.mulSingle 1 x.1 * x.2 := rfl
  have hmp : MeasurePreserving f (haarC.prod (haarT (Fin 3))) (haarT (Fin 3)) := by
    refine MonoidHom.measurePreserving ?_ (fun z ↦ ⟨(1, z), by simp [hf]⟩) (by simp)
    exact ((continuous_mulSingle (A := fun _ : Fin 3 ↦ Circle) 1).comp continuous_fst).mul
      continuous_snd
  have hi := hmp.integrable_comp_of_integrable hF
  have h : ∫ x, F (f x) ∂haarC.prod (haarT (Fin 3)) = ∫ z, F z ∂haarT (Fin 3) := by
    have hs : AEStronglyMeasurable F (Measure.map f (haarC.prod (haarT (Fin 3)))) := by
      rw [hmp.map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hs, hmp.map_eq]
  rw [← h, integral_prod_symm (fun x ↦ F (f x)) hi]
  rfl

/-- The integral of `log |a w + z₂ + d z_k|` over `𝕋³ × 𝔻`, by Jensen's formula. -/
private lemma integral_log_eq_integral_posLog (a d : ℂ) {k : Fin 3} (hk : k ≠ 1)
    (hi : Integrable (fun x : (Fin 3 → Circle) × ℂ ↦
      Real.log ‖a * x.2 + ((x.1 1 : ℂ) + d * x.1 k)‖) ((haarT (Fin 3)).prod areaD)) :
    ∫ x, Real.log ‖a * x.2 + ((x.1 1 : ℂ) + d * x.1 k)‖ ∂(haarT (Fin 3)).prod areaD =
      ∫ w, Real.posLog ‖a * w + d‖ ∂areaD := by
  have hbd : Integrable (fun x : (Fin 3 → Circle) × ℂ ↦ Real.posLog ‖a * x.2 + d * x.1 k‖)
      ((haarT (Fin 3)).prod areaD) := by
    have hm : Measurable fun x : (Fin 3 → Circle) × ℂ ↦ a * x.2 + d * x.1 k := by fun_prop
    refine Integrable.of_bound (Real.continuous_posLog.measurable.comp
      hm.norm).aestronglyMeasurable (Real.posLog (‖a‖ + ‖d‖)) ?_
    have : ∀ᵐ x ∂(haarT (Fin 3)).prod areaD, ‖x.2‖ < 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_norm_lt_one
    filter_upwards [this] with x hx
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine Real.posLog_le_posLog ((neg_one_lt_zero.le).trans (norm_nonneg _))
      ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
    exact add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) hx.le) _
  have hw : ∀ᵐ w ∂areaD, ∫ z, Real.log ‖a * w + ((z 1 : ℂ) + d * z k)‖ ∂haarT (Fin 3) =
      ∫ z, Real.posLog ‖a * w + d * z k‖ ∂haarT (Fin 3) := by
    filter_upwards [hi.prod_left_ae] with w hw
    rw [integral_eq_integral_mulSingle hw]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_log_norm_coe_mul_add (z 1) (a * w + d * z k)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hk, one_mul,
      Circle.coe_mul]
    ring_nf
  have hrot (z : Fin 3 → Circle) : ∫ w, Real.posLog ‖a * w + d * z k‖ ∂areaD =
      ∫ w, Real.posLog ‖a * w + d‖ ∂areaD := by
    rw [← integral_areaD_rotation (z k)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [show a * ((z k : ℂ) * w) + d * z k = z k * (a * w + d) by ring, norm_mul,
      Circle.norm_coe, one_mul]
  rw [integral_prod_symm _ hi, integral_congr_ae hw, ← integral_prod_symm _ hbd,
    integral_prod _ hbd]
  simp [hrot]

private lemma integral_log_rest_two {b : ℝ} (hb : 0 < b) :
    ∫ x, Real.log ‖cb b 2 * x.2 + rest b 2 x.1‖ ∂(haarT (Fin 3)).prod areaD =
      ∫ w, Real.posLog ‖1 + b * w‖ ∂areaD := by
  have e : (fun x : (Fin 3 → Circle) × ℂ ↦ Real.log ‖cb b 2 * x.2 + rest b 2 x.1‖) =
      fun x ↦ Real.log ‖(b : ℂ) * x.2 + ((x.1 1 : ℂ) + 1 * x.1 0)‖ := by
    funext x
    rw [rest_two, show cb b 2 = b by simp [cb]]
    ring_nf
  have hi := integrable_log_rest (cb_two_ne_zero hb)
  rw [e] at hi ⊢
  rw [integral_log_eq_integral_posLog _ _ (by decide) hi]
  simp only [add_comm]

private lemma integral_log_rest_zero (b : ℝ) :
    ∫ x, Real.log ‖cb b 0 * x.2 + rest b 0 x.1‖ ∂(haarT (Fin 3)).prod areaD =
      ∫ w, Real.posLog ‖w + b‖ ∂areaD := by
  have e : (fun x : (Fin 3 → Circle) × ℂ ↦ Real.log ‖cb b 0 * x.2 + rest b 0 x.1‖) =
      fun x ↦ Real.log ‖1 * x.2 + ((x.1 1 : ℂ) + b * x.1 2)‖ := by
    funext x
    rw [rest_zero, show cb b 0 = 1 by simp [cb]]
  have hi := integrable_log_rest (cb_zero_ne_zero b)
  rw [e] at hi ⊢
  rw [integral_log_eq_integral_posLog _ _ (by decide) hi]
  simp only [one_mul]

/-- For fixed `0 < b < 1` and `p < 2` close to `2`, `I₃ < I₁` for the polynomial
`z₁ + z₂ + b z₃`. -/
theorem eventually_radialMean_two_lt {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ p : ℝ in 𝓝[<] 2,
      radialMean (p - 2) ![1, 1, (b : ℂ)] 2 < radialMean (p - 2) ![1, 1, (b : ℂ)] 0 := by
  have h2 := tendsto_radialMean_sub_one (cb_two_ne_zero hb.1)
  have h0 := tendsto_radialMean_sub_one (cb_zero_ne_zero b)
  rw [integral_log_rest_two hb.1] at h2
  rw [integral_log_rest_zero] at h0
  have hpos := (h2.sub h0).eventually_const_lt (sub_pos.2 (integral_posLog_lt hb))
  filter_upwards [hpos, self_mem_nhdsWithin] with p hp (hp2 : p < 2)
  rw [← sub_div, lt_div_iff_of_neg (by linarith), zero_mul] at hp
  change radialMean (p - 2) (cb b) 2 < radialMean (p - 2) (cb b) 0
  linarith

/-- For every `p < 2` close to `2` there is `0 < b < 1` such that `z₁ + z₂ + b z₃` is a Hilbert
point in `H^p(𝕋³)`. -/
theorem eventually_exists_isHilbertPoint :
    ∀ᶠ p : ℝ in 𝓝[<] 2, ∃ b ∈ Ioo (0 : ℝ) 1, IsHilbertPoint (.ofReal p) (lin ![1, 1, (b : ℂ)]) := by
  have hev : ∀ᶠ p : ℝ in 𝓝[<] 2, p ∈ Ioo (1 : ℝ) 2 := Ioo_mem_nhdsLT one_lt_two
  filter_upwards [hev, eventually_radialMean_two_lt (b := 1 / 2) (by norm_num)]
    with p hp hhalf
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨b₀, hlt, hb₀⟩ :=
    ((eventually_radialMean_zero_lt hp.1 hp.2).and hsmall).exists
  set h : ℝ → ℝ := fun b ↦
    (rieszCoeff p (cb b) 2).re / (p / 2 * b) - (rieszCoeff p (cb b) 0).re / (p / 2 * 1) with hh
  have he (b : ℝ) (hb : 0 < b) :
      h b = radialMean (p - 2) (cb b) 2 - radialMean (p - 2) (cb b) 0 := by
    rw [hh, radialMean_eq_re_rieszCoeff hp.1.le 2 (t := b) (by simp [cb]) hb.ne',
      radialMean_eq_re_rieszCoeff hp.1.le 0 (t := 1) (by simp [cb]) one_ne_zero]
  have hcont : ContinuousOn h (Icc b₀ (1 / 2)) := by
    refine ((continuous_re_rieszCoeff hp.1.le 2).continuousOn.div
      (by fun_prop) fun b hb ↦ ?_).sub
      ((continuous_re_rieszCoeff hp.1.le 0).div_const _).continuousOn
    have : 0 < b := hb₀.1.trans_le hb.1
    have : 0 < p := by linarith [hp.1]
    positivity
  have h0 : 0 ∈ Icc (h (1 / 2)) (h b₀) := by
    rw [he _ (by norm_num), he _ hb₀.1]
    exact ⟨(sub_neg.2 hhalf).le, (sub_pos.2 hlt).le⟩
  obtain ⟨b, hb, hzero⟩ := intermediate_value_Icc' hb₀.2.le hcont h0
  have hbpos : 0 < b := hb₀.1.trans_le hb.1
  refine ⟨b, ⟨hbpos, by linarith [hb.2]⟩, ?_⟩
  rw [he b hbpos, sub_eq_zero] at hzero
  have hall (i : Fin 3) : radialMean (p - 2) (cb b) i = radialMean (p - 2) (cb b) 0 := by
    fin_cases i
    exacts [rfl, radialMean_one_eq_zero _ _, hzero]
  exact (isHilbertPoint_lin_iff hp.1.le (cb_ne_zero b)).2 fun i j _ _ ↦
    (hall i).trans (hall j).symm

/-- **Conjecture 3.1 of the paper is false.** -/
theorem not_conjecture31 : ¬ Conjecture31 := by
  intro hconj
  have hev : ∀ᶠ p : ℝ in 𝓝[<] 2, p ∈ Ioo (1 : ℝ) 2 := Ioo_mem_nhdsLT one_lt_two
  obtain ⟨p, ⟨b, hb, hH⟩, hp⟩ := (eventually_exists_isHilbertPoint.and hev).exists
  have h := hconj 3 p hp.1.le hp.2 _ hH 2 0 (by simpa using hb.1.ne') (by simp)
  have h' : ‖(b : ℂ)‖ = ‖(1 : ℂ)‖ := h
  rw [Complex.norm_of_nonneg hb.1.le, norm_one] at h'
  exact hb.2.ne h'

end HilbertPoints
