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

/-- `haarC` is a Haar measure. -/
private theorem isHaarMeasure_haarC'' : haarC.IsHaarMeasure := by
  unfold haarC
  infer_instance

attribute [local instance] isHaarMeasure_haarC''

/-- The function `F_θ(x) = arg(1 + x e^{iθ}) - x arg(x + e^{iθ})` of the proof of Lemma 4.1 is
nonnegative for `x ≥ 1`, `0 < θ < π`. -/
theorem mul_arg_le_arg {x θ : ℝ} (hx : 1 ≤ x) (hθ : θ ∈ Ioo 0 Real.pi) :
    x * (x + Complex.exp (θ * Complex.I)).arg ≤ (1 + x * Complex.exp (θ * Complex.I)).arg := by
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  set e := Complex.exp (θ * Complex.I) with he
  set w : ℂ := x + e with hw
  set v : ℂ := 1 + x * e with hv
  have hwim : w.im = Real.sin θ := by simp [hw, he, Complex.exp_ofReal_mul_I_im]
  have hvim : v.im = x * Real.sin θ := by simp [hv, he, Complex.exp_ofReal_mul_I_im]
  have hw0 : w ≠ 0 := fun h ↦ hsθ.ne' (by rw [← hwim, h, Complex.zero_im])
  have hvw : v = e * conj w := by
    have h1 : e * conj e = 1 := by
      rw [Complex.mul_conj', he, Complex.norm_exp_ofReal_mul_I]
      simp
    rw [hv, hw, map_add, Complex.conj_ofReal, mul_add, h1]
    ring
  have hnorm : ‖v‖ = ‖w‖ := by
    rw [hvw, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  set β := w.arg with hβ
  set α := v.arg with hα
  have hβ0 : 0 ≤ β := Complex.arg_nonneg_iff.2 (hwim ▸ hsθ.le)
  have hβπ : β < Real.pi :=
    Complex.arg_lt_pi_iff.2 (Or.inr (by rw [hwim]; exact hsθ.ne'))
  have hsβ : Real.sin β = Real.sin θ / ‖w‖ := by rw [hβ, Complex.sin_arg, hwim]
  have hsα : Real.sin α = x * Real.sin β := by
    rw [hsβ, hα, Complex.sin_arg, hvim, hnorm, mul_div_assoc]
  have hsβpos : 0 < Real.sin β := hsβ ▸ div_pos hsθ (norm_pos_iff.2 hw0)
  have hβpos : 0 < β := hβ0.lt_of_ne fun h ↦ by simp [← h] at hsβpos
  have hαβ : α = θ - β := by
    have h1 : v = (‖w‖ : ℂ) * (Complex.cos (θ - β : ℝ) + Complex.sin (θ - β : ℝ) * Complex.I) := by
      have h2 : conj w = (‖w‖ : ℂ) * Complex.exp (-(β * Complex.I)) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg]
      rw [hvw, h2, ← Complex.exp_mul_I, he, mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hα, h1, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hw0)]
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hle : β ≤ α := by
    have h1 : 0 ≤ Real.sin α - Real.sin β := by
      rw [hsα]
      nlinarith
    rw [Real.sin_sub_sin] at h1
    have h2 : 0 < Real.cos ((α + β) / 2) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> rw [hαβ] <;>
        linarith [hθ.1, hθ.2, Real.pi_pos]
    have h3 : 0 ≤ Real.sin ((α - β) / 2) := by
      have := nonneg_of_mul_nonneg_left h1 h2
      linarith
    by_contra h4
    have h5 : Real.sin ((α - β) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by rw [hαβ]; linarith [hθ.1])
    linarith
  have hαpos : 0 < α := hβpos.trans_le hle
  have hαπ : α ≤ Real.pi := Complex.arg_le_pi v
  have hcon := strictConcaveOn_sin_Icc.concaveOn.2
    (show α ∈ Icc 0 Real.pi from ⟨hαpos.le, hαπ⟩)
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show 0 ≤ β / α by positivity)
    (sub_nonneg.2 ((div_le_one hαpos).2 hle)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, div_mul_cancel₀ β hαpos.ne'] at hcon
  rw [hsα, ← mul_assoc] at hcon
  have h6 : β / α * x ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hsβpos
  rw [div_mul_eq_mul_div, div_le_one hαpos, mul_comm] at h6
  exact h6

/-- The arcs of a circle `|u| = r` in the discs `|u - x| < 1` and `|u - 1| < x`. -/
private theorem volume_arc_le {x r : ℝ} (hx : 1 < x) (hr : 0 < r) :
    volume {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} ≤
      ENNReal.ofReal x⁻¹ * volume {t ∈ Ioo (-Real.pi) Real.pi |
        ‖Complex.polarCoord.symm (r, t) - 1‖ < x ∧ x - 1 < r} := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsq (t y : ℝ) : ‖Complex.polarCoord.symm (r, t) - y‖ ^ 2 =
      r ^ 2 - 2 * r * y * Real.cos t + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.polarCoord_symm_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_mul, add_zero, zero_add, sub_zero]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  rcases eq_empty_or_nonempty
    {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} with h | ⟨t₀, ht₀⟩
  · rw [h, measure_empty]
    exact zero_le
  have h0 := pow_lt_pow_left₀ ht₀.2 (norm_nonneg _) two_ne_zero
  rw [hsq, one_pow] at h0
  have hrx : (r - x) ^ 2 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t₀) (by positivity : 0 ≤ 2 * r * x)]
  have habs := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hrx)
  have hr1 : x - 1 < r := by linarith [habs.1]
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
  have harg := mul_arg_le_arg hx.le hθm
  set w : ℂ := x + Complex.exp (θ * Complex.I) with hw
  set v : ℂ := 1 + x * Complex.exp (θ * Complex.I) with hv
  have hwre : w.re = x + C := by simp [hw, Complex.exp_ofReal_mul_I_re, hcθ]
  have hvre : v.re = 1 + x * C := by simp [hv, Complex.exp_ofReal_mul_I_re, hcθ]
  have hCx : 2 * x * C = r ^ 2 - 1 - x ^ 2 := by
    rw [hC]
    field_simp
  have hpyth := Real.sin_sq_add_cos_sq θ
  rw [hcθ] at hpyth
  have hwn : ‖w‖ = r := by
    refine (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hwre]
    have : w.im = Real.sin θ := by simp [hw, Complex.exp_ofReal_mul_I_im]
    rw [this]
    linear_combination hpyth + hCx
  have hvn : ‖v‖ = r := by
    refine (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hvre]
    have : v.im = x * Real.sin θ := by simp [hv, Complex.exp_ofReal_mul_I_im]
    rw [this]
    linear_combination x ^ 2 * hpyth + hCx
  have hcos (z : ℂ) (hz : ‖z‖ = r) : Real.cos z.arg = z.re / r := by
    rw [Complex.cos_arg (norm_ne_zero_iff.1 (hz ▸ hr.ne')), hz]
  have hA : {t ∈ Ioo (-Real.pi) Real.pi | ‖Complex.polarCoord.symm (r, t) - x‖ < 1} ⊆
      Ioo (-w.arg) w.arg := by
    intro t ht
    have h1 := pow_lt_pow_left₀ ht.2 (norm_nonneg _) two_ne_zero
    rw [hsq, one_pow] at h1
    have h2 : Real.cos w.arg < Real.cos |t| := by
      rw [hcos w hwn, hwre, Real.cos_abs, div_lt_iff₀ hr]
      refine lt_of_mul_lt_mul_left (a := 2 * x) ?_ (by positivity)
      nlinarith
    have h3 : |t| < w.arg := by
      by_contra h4
      exact h2.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi
        (Complex.arg_nonneg_iff.2 (by
          simpa [hw, Complex.exp_ofReal_mul_I_im] using (Real.sin_pos_of_mem_Ioo hθm).le))
        (abs_le.2 ⟨ht.1.1.le, ht.1.2.le⟩) (not_lt.1 h4))
    exact abs_lt.1 h3
  have hB : Ioo (-v.arg) v.arg ⊆ {t ∈ Ioo (-Real.pi) Real.pi |
      ‖Complex.polarCoord.symm (r, t) - 1‖ < x ∧ x - 1 < r} := by
    intro t ht
    have h3 : |t| < v.arg := abs_lt.2 ht
    have hπ : v.arg ≤ Real.pi := Complex.arg_le_pi v
    refine ⟨abs_lt.1 (h3.trans_le hπ), ?_, hr1⟩
    have h2 : Real.cos v.arg < Real.cos t := by
      rw [← Real.cos_abs t]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hπ h3
    rw [hcos v hvn, hvre, div_lt_iff₀ hr] at h2
    refine lt_of_pow_lt_pow_left₀ 2 hx0.le ?_
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm, hsq]
    nlinarith
  have harc : w.arg + w.arg ≤ x⁻¹ * (v.arg + v.arg) := by
    rw [inv_mul_eq_div, le_div_iff₀ hx0]
    linarith
  refine (measure_mono hA).trans (le_trans ?_ (mul_le_mul_right (measure_mono hB) _))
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

/-- The integral over the disc. -/
private theorem lintegral_areaD_eq (F : ℂ → ℝ≥0∞) :
    ∫⁻ w, F w ∂areaD =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ w, (Metric.ball (0 : ℂ) 1).indicator F w := by
  rw [areaD, lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball]

/-- The substitution `u = 1 + x w`. -/
private theorem lintegral_comp_one_add_mul {x : ℝ} (hx : 0 < x) {H : ℂ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w, H (1 + x * w) = ENNReal.ofReal (x ^ 2)⁻¹ * ∫⁻ u, H u := by
  have h1 : Measurable fun u ↦ H (1 + u) := hH.comp (measurable_const_add 1)
  have h2 := lintegral_map (μ := (volume : Measure ℂ)) h1 (measurable_const_smul x)
  rw [Measure.map_addHaar_smul volume hx.ne', lintegral_smul_measure, smul_eq_mul,
    Complex.finrank_real_complex, abs_of_pos (by positivity),
    lintegral_add_left_eq_self H (1 : ℂ)] at h2
  simpa only [Complex.real_smul] using h2.symm

/-- The comparison of the areas in the proof of Lemma 4.1, for a radial function `Φ`: for `x > 1`,
`∫_𝔻 Φ(|x + w|) dA(w) ≤ x ∫_{x-1 < |1 + x w|, |w| < 1} Φ(|1 + x w|) dA(w)`. -/
theorem lintegral_areaD_le {x : ℝ} (hx : 1 < x) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ ‖x + w‖ ∂areaD ≤
      ENNReal.ofReal x * ∫⁻ w in {w | x - 1 < ‖1 + x * w‖}, Φ ‖1 + x * w‖ ∂areaD := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  set S : Set ℂ := {u | ‖u - x‖ < 1} with hS
  set T : Set ℂ := {u | ‖u - 1‖ < x ∧ x - 1 < ‖u‖} with hT
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hTm : MeasurableSet T :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet.inter
      (measurableSet_lt measurable_const measurable_norm)
  have hL : ∫⁻ w, Φ ‖x + w‖ ∂areaD =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u, S.indicator (fun u ↦ Φ ‖u‖) u := by
    rw [lintegral_areaD_eq, ← lintegral_add_left_eq_self (S.indicator fun u ↦ Φ ‖u‖) (x : ℂ)]
    congr 1
    refine lintegral_congr fun w ↦ ?_
    have h : (x : ℂ) + w ∈ S ↔ w ∈ Metric.ball (0 : ℂ) 1 := by
      simp [hS]
    by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hw, indicator_of_mem (h.2 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.1 hw)]
  have hR : ∫⁻ w in {w | x - 1 < ‖1 + x * w‖}, Φ ‖1 + x * w‖ ∂areaD =
      (ENNReal.ofReal Real.pi)⁻¹ *
        (ENNReal.ofReal (x ^ 2)⁻¹ * ∫⁻ u, T.indicator (fun u ↦ Φ ‖u‖) u) := by
    have hm : MeasurableSet {w : ℂ | x - 1 < ‖1 + x * w‖} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← lintegral_indicator hm, lintegral_areaD_eq,
      ← lintegral_comp_one_add_mul hx0 ((show Measurable fun u : ℂ ↦ Φ ‖u‖ from
        hΦ.comp measurable_norm).indicator hTm)]
    congr 1
    refine lintegral_congr fun w ↦ ?_
    have h1 : ‖1 + (x : ℂ) * w - 1‖ = x * ‖w‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have h2 : 1 + (x : ℂ) * w ∈ T ↔ w ∈ Metric.ball (0 : ℂ) 1 ∧ x - 1 < ‖1 + x * w‖ := by
      rw [hT, mem_ofPred_eq, h1, mem_ball_zero_iff, mul_lt_iff_lt_one_right hx0]
    by_cases hT' : 1 + (x : ℂ) * w ∈ T
    · have h3 := h2.1 hT'
      have h4 : w ∈ {w : ℂ | x - 1 < ‖1 + x * w‖} := h3.2
      rw [indicator_of_mem h3.1, indicator_of_mem h4, indicator_of_mem hT']
    rw [indicator_of_notMem hT']
    by_cases hb : w ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hb,
        indicator_of_notMem (s := {w : ℂ | x - 1 < ‖1 + x * w‖}) fun h3 ↦ hT' (h2.2 ⟨hb, h3⟩)]
    · rw [indicator_of_notMem hb]
  have hmain : ∫⁻ u, S.indicator (fun u ↦ Φ ‖u‖) u ≤
      ENNReal.ofReal x⁻¹ * ∫⁻ u, T.indicator (fun u ↦ Φ ‖u‖) u := by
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
  have hxx : ENNReal.ofReal x * ENNReal.ofReal (x ^ 2)⁻¹ = ENNReal.ofReal x⁻¹ := by
    rw [← ENNReal.ofReal_mul hx0.le]
    congr 1
    field_simp
  rw [hL, hR, mul_left_comm (ENNReal.ofReal x), ← mul_assoc (ENNReal.ofReal x), hxx]
  exact mul_le_mul_right hmain _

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
