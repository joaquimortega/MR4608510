/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Basic

/-!
# The integrals of Theorem 1.2 as integrals over the disc

The integrals `∫₀¹ ∫ |φ_j(z, r)|^q dm_d(z) 2r dr` are integrals over the disc with respect to the
variable `w = r z_j`; they converge for `q > -2` if `c_j ≠ 0`, and depend only on the moduli of the
coefficients.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {q : ℝ}

/-- The circle has mass one. -/
instance : IsProbabilityMeasure haarC :=
  ⟨by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩

/-- The disc has mass one. -/
instance : IsProbabilityMeasure areaD :=
  ⟨by
    have h : (ENNReal.ofReal Real.pi) ≠ 0 := by simp [Real.pi_pos]
    rw [areaD, smul_apply, Measure.restrict_apply_univ, Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul]
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal] at h ⊢
    exact ENNReal.inv_mul_cancel h ENNReal.coe_ne_top⟩

/-- The integral over the circle as an integral over the angle. -/
private theorem lintegral_exp_Ioo {F : Circle → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (Circle.exp θ) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, F z ∂haarC := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hc : Continuous (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) :=
    AddCircle.continuous_toCircle
  have hexp (θ : ℝ) : AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  have hmap : Measure.map (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle)
      AddCircle.haarAddCircle = haarC := by
    have : IsProbabilityMeasure (Measure.map
        (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) AddCircle.haarAddCircle) :=
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
    have : (Measure.map (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle)
        AddCircle.haarAddCircle).IsMulLeftInvariant := by
      refine ⟨fun a ↦ ?_⟩
      obtain ⟨b, hb⟩ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').surjective a
      rw [AddCircle.homeomorphCircle_apply] at hb
      rw [Measure.map_map (measurable_const_mul a) hc.measurable]
      have h : (a * ·) ∘ (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) =
          AddCircle.toCircle ∘ (b + ·) := by
        funext x
        simp [← hb, AddCircle.toCircle_add]
      rw [h, ← Measure.map_map hc.measurable (measurable_const_add b), map_add_left_eq_self]
    rw [haarC, Measure.haarMeasure_unique (Measure.map _ _)
      (⊤ : TopologicalSpace.PositiveCompacts Circle), TopologicalSpace.PositiveCompacts.coe_top,
      measure_univ, one_smul]
  have h := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x ↦ F (AddCircle.toCircle x))
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  simp only [hexp] at h
  rw [restrict_Ioo_eq_restrict_Ioc, h, AddCircle.volume_eq_smul_haarAddCircle,
    lintegral_smul_measure, smul_eq_mul, ← hmap, lintegral_map hF hc.measurable]

/-- Polar coordinates in the disc, for the integral of nonnegative functions. -/
theorem lintegral_areaD {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂areaD =
      ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z : Circle, F (r * z) ∂haarC) * ENNReal.ofReal (2 * r) := by
  have hpi := Real.pi_pos
  have hpt (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) 1).indicator F (Complex.polarCoord.symm p) =
        (Iio (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal r * F (r * Circle.exp p.2)) p.1 := by
    have h0 : (0 : ℝ) < p.1 := hp.1
    have he : Complex.polarCoord.symm p = p.1 * Circle.exp p.2 := by
      rw [Complex.polarCoord_symm_apply, Circle.coe_exp, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    have hmem : (p.1 : ℂ) * Circle.exp p.2 ∈ Metric.ball (0 : ℂ) 1 ↔ p.1 ∈ Iio (1 : ℝ) := by
      simp [abs_of_pos h0]
    rw [he, smul_eq_mul]
    by_cases h1 : p.1 ∈ Iio (1 : ℝ)
    · rw [indicator_of_mem h1, indicator_of_mem (hmem.2 h1)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (mt hmem.1 h1), mul_zero]
  have hm : Measurable fun p : ℝ × ℝ ↦
      (Iio (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal r * F (r * Circle.exp p.2)) p.1 := by
    have h : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * F (p.1 * Circle.exp p.2) := by
      fun_prop
    exact h.indicator (measurable_fst measurableSet_Iio)
  have key : ∫⁻ w in Metric.ball (0 : ℂ) 1, F w =
      ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (r * Circle.exp θ) := by
    rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
      setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm.aemeasurable, ← restrict_Ioo_eq_restrict_Ioc,
      show Ioo (0 : ℝ) 1 = Iio 1 ∩ Ioi 0 by rw [inter_comm, Ioi_inter_Iio],
      ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun r ↦ ?_
    by_cases h1 : r ∈ Iio (1 : ℝ)
    · simp only [indicator_of_mem h1]
      rw [lintegral_const_mul]
      fun_prop
    · simp only [indicator_of_notMem h1, lintegral_zero]
  have hc (r : ℝ) : ∫⁻ θ in Ioo (-Real.pi) Real.pi, F (r * Circle.exp θ) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ z : Circle, F (r * z) ∂haarC :=
    lintegral_exp_Ioo (F := fun z : Circle ↦ F (r * z)) (by fun_prop)
  have h2 : (ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 2 := by
    rw [ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal 2), ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp [hpi]) ENNReal.ofReal_ne_top, one_mul, ENNReal.ofReal_ofNat]
  rw [areaD, lintegral_smul_measure, key, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp [hpi])]
  refine lintegral_congr fun r ↦ ?_
  rw [show ENNReal.ofReal (2 * r) = 2 * ENNReal.ofReal r by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat], hc]
  calc _ = ((ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi)) *
        (ENNReal.ofReal r * ∫⁻ z : Circle, F (r * z) ∂haarC) := by ring
    _ = _ := by rw [h2]; ring

/-- Polar coordinates in the disc. -/
theorem integral_areaD {F : ℂ → ℝ} (hF : Integrable F areaD) :
    ∫ w, F w ∂areaD = ∫ r in (0 : ℝ)..1, (∫ z : Circle, F (r * z) ∂haarC) * (2 * r) := by
  have hν : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), ENNReal.ofReal (2 * r) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  set ν := (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (2 * r) with hνd
  have hΦ : MeasurePreserving (fun x : ℝ × Circle ↦ (x.1 : ℂ) * x.2) (ν.prod haarC) areaD := by
    have hm : Measurable fun x : ℝ × Circle ↦ (x.1 : ℂ) * x.2 := by fun_prop
    refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
    have hi : Measurable (s.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hs
    have hg : Measurable fun x : ℝ × Circle ↦ s.indicator (1 : ℂ → ℝ≥0∞) ((x.1 : ℂ) * x.2) :=
      hi.comp hm
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hi hm,
      lintegral_areaD hi, lintegral_prod _ hg.aemeasurable, hνd,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
        hg.lintegral_prod_right'.aemeasurable]
    exact lintegral_congr fun r ↦ mul_comm _ _
  have hF' : Integrable (fun x : ℝ × Circle ↦ F (x.1 * x.2)) (ν.prod haarC) :=
    hΦ.integrable_comp_of_integrable hF
  have hasm : AEStronglyMeasurable F (Measure.map (fun x : ℝ × Circle ↦ (x.1 : ℂ) * x.2)
      (ν.prod haarC)) := by
    rw [hΦ.map_eq]
    exact hF.aestronglyMeasurable
  have h1 := integral_map hΦ.measurable.aemeasurable hasm
  rw [hΦ.map_eq] at h1
  rw [h1, integral_prod _ hF', hνd, integral_withDensity_eq_integral_toReal_smul (by fun_prop) hν,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have : 0 ≤ 2 * r := by linarith [hr.1]
  dsimp only
  rw [ENNReal.toReal_ofReal this, smul_eq_mul, mul_comm]

/-- `|u|^q` is integrable on the disc for `q > -2`. -/
private theorem lintegral_areaD_norm_rpow_ne_top (hq : -2 < q) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ ^ q) ∂areaD ≠ ∞ := by
  have hint : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (q + 1)) (Ioc 0 1) := by
    refine Integrable.const_mul ?_ 2
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q + 1)).1
  rw [lintegral_areaD (by fun_prop)]
  have h : ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z : Circle, ENNReal.ofReal (‖(r : ℂ) * z‖ ^ q) ∂haarC) *
      ENNReal.ofReal (2 * r) = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * r ^ (q + 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have h0 : 0 < r := hr.1
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le,
      lintegral_const, measure_univ]
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add h0, Real.rpow_one]
    ring_nf
  rw [h]
  exact hint.lintegral_lt_top.ne

/-- For `q > -2` and `a ≠ 0`, the integrals `∫_𝔻 |a w + c|^q dA(w)` converge and are bounded for
`c` in a bounded set. -/
theorem exists_lintegral_areaD_le (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (R : ℝ) :
    ∃ C : ℝ, ∀ c : ℂ, ‖c‖ ≤ R →
      ∫⁻ w, ENNReal.ofReal (‖a * w + c‖ ^ q) ∂areaD ≤ ENNReal.ofReal C := by
  rcases le_or_gt 0 q with h0 | h0
  · refine ⟨(‖a‖ + |R|) ^ q, fun c hc ↦ ?_⟩
    have hb : ∀ᵐ w ∂areaD, ENNReal.ofReal (‖a * w + c‖ ^ q) ≤
        ENNReal.ofReal ((‖a‖ + |R|) ^ q) := by
      have hae : ∀ᵐ w ∂areaD, ‖w‖ ≤ 1 := by
        refine Measure.ae_smul_measure ?_ _
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        exact (mem_ball_zero_iff.1 hw).le
      filter_upwards [hae] with w hw
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ h0)
      refine (norm_add_le _ _).trans (add_le_add ?_ (hc.trans (le_abs_self R)))
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hw
    exact (lintegral_mono_ae hb).trans (by simp)
  · set I := ∫⁻ u, ENNReal.ofReal (‖u‖ ^ q) ∂areaD with hI
    have hIt : I ≠ ∞ := lintegral_areaD_norm_rpow_ne_top hq
    refine ⟨‖a‖ ^ q * (1 + I.toReal), fun c _ ↦ ?_⟩
    have hpt (w : ℂ) : ENNReal.ofReal (‖a * w + c‖ ^ q) = ENNReal.ofReal (‖a‖ ^ q) *
        ENNReal.ofReal (‖w + c / a‖ ^ q) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        ← norm_mul, mul_add, mul_div_cancel₀ _ ha]
    have h1 : ∫⁻ w, ENNReal.ofReal (‖w + c / a‖ ^ q) ∂areaD ≤ 1 + I := by
      set G : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) 1).indicator
        fun u ↦ ENNReal.ofReal (‖u‖ ^ q) with hG
      have hle (u : ℂ) : ENNReal.ofReal (‖u‖ ^ q) ≤ 1 + G u := by
        by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
        · rw [hG, indicator_of_mem hu]
          exact le_add_self
        · refine le_add_right (ENNReal.ofReal_le_one.2 ?_)
          exact Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hu) h0.le
      have h2 : ∫⁻ w, G (w + c / a) ∂areaD ≤ I := by
        have h3 : ∫⁻ w, G (w + c / a) ∂volume.restrict (Metric.ball 0 1) ≤
            ∫⁻ u in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖u‖ ^ q) := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_add_right_eq_self G, hG, lintegral_indicator measurableSet_ball]
        rw [hI, areaD, lintegral_smul_measure, lintegral_smul_measure]
        simp only [smul_eq_mul]
        gcongr
      calc _ ≤ ∫⁻ w, (1 + G (w + c / a)) ∂areaD := lintegral_mono fun w ↦ hle _
        _ = 1 + ∫⁻ w, G (w + c / a) ∂areaD := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ 1 + I := by gcongr
    calc _ = ENNReal.ofReal (‖a‖ ^ q) * ∫⁻ w, ENNReal.ofReal (‖w + c / a‖ ^ q) ∂areaD := by
          simp_rw [hpt]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (‖a‖ ^ q) * (1 + I) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
          ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hIt]

/-- Every complex number is its modulus times a unimodular number. -/
private theorem exists_eq_norm_mul_circle (a : ℂ) : ∃ u : Circle, a = ‖a‖ * u := by
  refine ⟨Circle.exp a.arg, ?_⟩
  rw [Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I a).symm

/-- `haarC` is a Haar measure. -/
private theorem isHaarMeasure_haarC : haarC.IsHaarMeasure := by
  unfold haarC
  infer_instance

attribute [local instance] isHaarMeasure_haarC

/-- Rotations preserve the measure of the disc. -/
private theorem measurePreserving_rotation_areaD (u : Circle) :
    MeasurePreserving (fun w : ℂ ↦ (u : ℂ) * w) areaD areaD := by
  have h : MeasurePreserving (fun w : ℂ ↦ (u : ℂ) * w) volume volume :=
    (rotation u).measurePreserving
  have h2 := h.restrict_preimage (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  have h3 : (fun w : ℂ ↦ (u : ℂ) * w) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext w
    simp
  rw [h3] at h2
  exact h2.smul_measure _

/-- Rotations are measurable embeddings. -/
private theorem measurableEmbedding_rotation (u : Circle) :
    MeasurableEmbedding fun w : ℂ ↦ (u : ℂ) * w :=
  (Homeomorph.mulLeft₀ (u : ℂ) (Circle.coe_ne_zero u)).measurableEmbedding

/-- `(x, w) ↦ |a w + C x|^q` is integrable for bounded `C` and `q > -2`, `a ≠ 0`. -/
private theorem integrable_norm_mul_add_rpow {X : Type*} [MeasurableSpace X] (hq : -2 < q)
    {a : ℂ} (ha : a ≠ 0) {C : X → ℂ} (hC : Measurable C) {R : ℝ} (hR : ∀ x, ‖C x‖ ≤ R)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable (fun x : X × ℂ ↦ ‖a * x.2 + C x.1‖ ^ q) (μ.prod areaD) := by
  have hm : Measurable fun x : X × ℂ ↦ ‖a * x.2 + C x.1‖ ^ q := by fun_prop
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)).2 ?_⟩
  obtain ⟨K, hK⟩ := exists_lintegral_areaD_le hq ha R
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono fun x ↦ hK _ (hR x)).trans_lt ?_
  simp

/-- `(z, w) ↦ |a w + b z + c|^q` is integrable on `𝕋 × 𝔻` for `q > -2`, `a ≠ 0`. -/
theorem integrable_discMean (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    Integrable (fun x : Circle × ℂ ↦ ‖a * x.2 + b * x.1 + c‖ ^ q) (haarC.prod areaD) := by
  exact (integrable_norm_mul_add_rpow hq ha (C := fun z : Circle ↦ b * z + c) (by fun_prop)
    (R := ‖b‖ + ‖c‖) (fun z ↦ (norm_add_le _ _).trans (by simp)) haarC).congr
    (.of_forall fun x ↦ by simp only [add_assoc])

/-- `∫_𝕋 ∫_𝔻 |a w + b z + c|^q dA(w) dm₁(z)` depends only on `|a|`, `|b|`, `|c|`. -/
theorem discMean_norm (q : ℝ) (a b c : ℂ) : discMean q a b c = discMean q ‖a‖ ‖b‖ ‖c‖ := by
  obtain ⟨ua, hua⟩ := exists_eq_norm_mul_circle a
  obtain ⟨ub, hub⟩ := exists_eq_norm_mul_circle b
  obtain ⟨uc, huc⟩ := exists_eq_norm_mul_circle c
  have hpt (z : Circle) (w : ℂ) : ‖a * w + b * z + c‖ =
      ‖(‖a‖ : ℂ) * ((ua * uc⁻¹ : Circle) * w) + ‖b‖ * ((ub * uc⁻¹ * z : Circle) : ℂ) + ‖c‖‖ := by
    have h : a * w + b * z + c = (uc : ℂ) *
        ((‖a‖ : ℂ) * ((ua * uc⁻¹ : Circle) * w) + ‖b‖ * ((ub * uc⁻¹ * z : Circle) : ℂ) + ‖c‖) := by
      have := Circle.coe_ne_zero uc
      conv_lhs => rw [hua, hub, huc]
      simp only [Circle.coe_mul, Circle.coe_inv]
      field_simp
    rw [h, norm_mul, Circle.norm_coe, one_mul]
  unfold discMean
  simp_rw [hpt]
  have h1 (z : Circle) : ∫ w, ‖(‖a‖ : ℂ) * ((ua * uc⁻¹ : Circle) * w) +
        ‖b‖ * ((ub * uc⁻¹ * z : Circle) : ℂ) + ‖c‖‖ ^ q ∂areaD =
      ∫ w, ‖(‖a‖ : ℂ) * w + ‖b‖ * ((ub * uc⁻¹ * z : Circle) : ℂ) + ‖c‖‖ ^ q ∂areaD :=
    (measurePreserving_rotation_areaD _).integral_comp (measurableEmbedding_rotation _)
      fun w ↦ ‖(‖a‖ : ℂ) * w + ‖b‖ * ((ub * uc⁻¹ * z : Circle) : ℂ) + ‖c‖‖ ^ q
  simp_rw [h1]
  exact integral_mul_left_eq_self (μ := haarC)
    (fun z : Circle ↦ ∫ w, ‖(‖a‖ : ℂ) * w + ‖b‖ * (z : ℂ) + ‖c‖‖ ^ q ∂areaD) (ub * uc⁻¹)

/-- (3.8): interchange of the integrals and rotation invariance. -/
theorem eq_3_8 (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    discMean q a b c = ∫ w, (∫ z : Circle, ‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q ∂haarC) ∂areaD := by
  have h1 (z : Circle) : ∫ w, ‖a * w + b * z + c‖ ^ q ∂areaD =
      ∫ w, ‖(a * w + b) * z + c‖ ^ q ∂areaD := by
    rw [← (measurePreserving_rotation_areaD z).integral_comp (measurableEmbedding_rotation z)]
    exact integral_congr_ae (.of_forall fun w ↦ by ring_nf)
  have hint : Integrable (fun x : Circle × ℂ ↦ ‖(a * x.2 + b) * x.1 + c‖ ^ q)
      (haarC.prod areaD) := by
    refine (integrable_norm_mul_add_rpow hq ha (C := fun z : Circle ↦ b + c * (z : ℂ)⁻¹)
      (by fun_prop) (R := ‖b‖ + ‖c‖) (fun z ↦ (norm_add_le _ _).trans (by simp)) haarC).congr
      (.of_forall fun x ↦ ?_)
    have h : (a * x.2 + b) * x.1 + c = (x.1 : ℂ) * (a * x.2 + (b + c * (x.1 : ℂ)⁻¹)) := by
      have := Circle.coe_ne_zero x.1
      field_simp
      ring
    dsimp only
    rw [h, norm_mul, Circle.norm_coe, one_mul]
  unfold discMean
  simp_rw [h1]
  rw [integral_integral_swap (f := fun (z : Circle) w ↦ ‖(a * w + b) * z + c‖ ^ q) hint]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  obtain ⟨u, hu⟩ := exists_eq_norm_mul_circle (a * w + b)
  dsimp only
  rw [← integral_mul_left_eq_self (μ := haarC)
    (fun z : Circle ↦ ‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q) u]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Circle.coe_mul, ← mul_assoc, ← hu]

/-- (3.8) for the integral of nonnegative functions. -/
theorem ofReal_discMean (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ENNReal.ofReal (discMean q a b c) =
      ∫⁻ w, (∫⁻ z : Circle, ENNReal.ofReal (‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q) ∂haarC) ∂areaD := by
  have hint := integrable_discMean hq ha b c
  have hm : Measurable fun x : Circle × ℂ ↦ ENNReal.ofReal (‖a * x.2 + b * x.1 + c‖ ^ q) := by
    fun_prop
  have h0 : discMean q a b c = ∫ x, ‖a * x.2 + b * x.1 + c‖ ^ q ∂haarC.prod areaD :=
    (integral_prod _ hint).symm
  rw [h0, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity),
    lintegral_prod _ hm.aemeasurable]
  have h1 (z : Circle) : ∫⁻ w, ENNReal.ofReal (‖a * w + b * z + c‖ ^ q) ∂areaD =
      ∫⁻ w, ENNReal.ofReal (‖(a * w + b) * z + c‖ ^ q) ∂areaD := by
    rw [← (measurePreserving_rotation_areaD z).lintegral_comp
      (f := fun w ↦ ENNReal.ofReal (‖a * w + b * z + c‖ ^ q)) (by fun_prop)]
    exact lintegral_congr fun w ↦ by ring_nf
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun w ↦ ?_
  obtain ⟨u, hu⟩ := exists_eq_norm_mul_circle (a * w + b)
  rw [← lintegral_mul_left_eq_self (μ := haarC)
    (fun z : Circle ↦ ENNReal.ofReal (‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q)) u]
  refine lintegral_congr fun z ↦ ?_
  simp only [Circle.coe_mul, ← mul_assoc, ← hu]

/-- `φ_j(z, r) = c_j r z_j + ∑_{i ≠ j} c_i z_i`. -/
private theorem linAt_eq [DecidableEq ι] (c : ι → ℂ) (j : ι) (r : ℝ) (z : ι → Circle) :
    linAt c j r z = c j * (r * z j) + ∑ i ∈ Finset.univ.erase j, c i * z i := by
  rw [linAt, linForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

omit [Fintype ι] in
/-- A sum that does not contain the variable `z_j` does not change when `z_j` is rotated. -/
private theorem sum_mul_mulSingle [DecidableEq ι] (c : ι → ℂ) {s : Finset ι} {j : ι}
    (hj : j ∉ s) (z : ι → Circle) (u : Circle) :
    ∑ i ∈ s, c i * ((z * Pi.mulSingle j u : ι → Circle) i : ℂ) = ∑ i ∈ s, c i * z i := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hi hj), mul_one]

/-- The sum over the variables different from `j` does not depend on `z_j`. -/
private theorem sum_erase_mul_mulSingle [DecidableEq ι] (c : ι → ℂ) (j : ι) (z : ι → Circle)
    (u : Circle) : ∑ i ∈ Finset.univ.erase j, c i * ((z * Pi.mulSingle j u : ι → Circle) i : ℂ) =
      ∑ i ∈ Finset.univ.erase j, c i * z i :=
  sum_mul_mulSingle c (Finset.notMem_erase j _) z u

omit [Fintype ι] in
/-- `(z, u) ↦ z δ_j(u)` maps `m ⊗ m₁` to `m`. -/
private theorem measurePreserving_mul_mulSingle [Countable ι] [DecidableEq ι] (j : ι) :
    MeasurePreserving (fun p : (ι → Circle) × Circle ↦ p.1 * Pi.mulSingle j p.2)
      ((haarT ι).prod haarC) (haarT ι) := by
  have h1 : MeasurePreserving (fun p : Circle × (ι → Circle) ↦ (p.1, p.2 * Pi.mulSingle j p.1))
      (haarC.prod (haarT ι)) (haarC.prod (haarT ι)) :=
    (MeasurePreserving.id _).skew_product (g := fun w z ↦ z * Pi.mulSingle j w)
      (measurable_snd.mul ((continuous_mulSingle j).measurable.comp measurable_fst))
      (.of_forall fun w ↦ map_mul_right_eq_self (haarT ι) _)
  exact (measurePreserving_snd.comp h1).comp Measure.measurePreserving_swap

omit [Fintype ι] in
/-- The average over `r z_j`, `r` with the weight `2r`, is the average over the disc. -/
private theorem lintegral_torus_disc [Countable ι] [DecidableEq ι] (j : ι)
    {F : ℂ → (ι → Circle) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hinv : ∀ w z u, F w (z * Pi.mulSingle j u) = F w z) :
    ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z, F (r * z j) z ∂haarT ι) * ENNReal.ofReal (2 * r) =
      ∫⁻ z, ∫⁻ w, F w z ∂areaD ∂haarT ι := by
  have h1 (r : ℝ) : ∫⁻ z, F (r * z j) z ∂haarT ι =
      ∫⁻ z, ∫⁻ u : Circle, F (r * u) z ∂haarC ∂haarT ι := by
    have hm : Measurable fun z : ι → Circle ↦ F (r * z j) z :=
      hF.comp (f := fun z : ι → Circle ↦ (((r : ℂ) * z j), z)) (by fun_prop)
    rw [← (measurePreserving_mul_mulSingle j).lintegral_comp hm,
      lintegral_prod]
    · refine lintegral_congr fun z ↦ ?_
      rw [← lintegral_mul_left_eq_self (μ := haarC) (fun u : Circle ↦ F (r * u) z) (z j)]
      refine lintegral_congr fun u ↦ ?_
      rw [hinv, Pi.mul_apply, Pi.mulSingle_eq_same]
    · exact (hm.comp (measurePreserving_mul_mulSingle j).measurable).aemeasurable
  have hm2 : Measurable fun p : ℝ × (ι → Circle) ↦ ∫⁻ u : Circle, F (p.1 * u) p.2 ∂haarC :=
    Measurable.lintegral_prod_right'
      (f := fun x : (ℝ × (ι → Circle)) × Circle ↦ F (x.1.1 * x.2) x.1.2)
      (hF.comp (f := fun x : (ℝ × (ι → Circle)) × Circle ↦ (((x.1.1 : ℂ) * x.2), x.1.2))
        (by fun_prop))
  simp_rw [h1]
  have h2 (r : ℝ) : (∫⁻ z, ∫⁻ u : Circle, F (r * u) z ∂haarC ∂haarT ι) * ENNReal.ofReal (2 * r) =
      ∫⁻ z, (∫⁻ u : Circle, F (r * u) z ∂haarC) * ENNReal.ofReal (2 * r) ∂haarT ι :=
    (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [h2]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun z ↦ (lintegral_areaD
      (hF.comp (f := fun w : ℂ ↦ (w, z)) (by fun_prop))).symm
  · exact (hm2.mul (by fun_prop : Measurable fun p : ℝ × (ι → Circle) ↦
      ENNReal.ofReal (2 * p.1))).aemeasurable

/-- `(z, w) ↦ |c_j w + ∑_{i ≠ j} c_i z_i|^q` is integrable on `𝕋^d × 𝔻`. -/
private theorem integrable_norm_add_rest [DecidableEq ι] (hq : -2 < q) {c : ι → ℂ} {j : ι}
    (hj : c j ≠ 0) :
    Integrable (fun x : (ι → Circle) × ℂ ↦
      ‖c j * x.2 + ∑ i ∈ Finset.univ.erase j, c i * x.1 i‖ ^ q) ((haarT ι).prod areaD) :=
  integrable_norm_mul_add_rpow hq hj
    (C := fun z : ι → Circle ↦ ∑ i ∈ Finset.univ.erase j, c i * z i) (by fun_prop)
    (R := ∑ i ∈ Finset.univ.erase j, ‖c i‖)
    (fun z ↦ (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp)) (haarT ι)

/-- Convergence of the integrals of Theorem 1.2: `|φ_j(z, r)|^q` is integrable for `q > -2` if
`c_j ≠ 0`. (If `c_j = 0`, `q = -1`, it need not be: `φ(z) = z₁ + z₂` on `𝕋³` and `j = 3`.) -/
theorem integrable_norm_linAt_rpow [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    Integrable (fun x : ℝ × (ι → Circle) ↦ ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1))
      ((volume.restrict (Ioc 0 1)).prod (haarT ι)) := by
  have hm : Measurable fun x : ℝ × (ι → Circle) ↦ ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1) := by
    simp_rw [linAt_eq]
    fun_prop
  have h0 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι),
      0 ≤ ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1) := by
    refine Measure.quasiMeasurePreserving_fst.ae
      (p := fun r : ℝ ↦ r ∈ Ioc (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioc) |>.mono
      fun x hx ↦ ?_
    have : 0 ≤ x.1 := hx.1.le
    positivity
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 ?_⟩
  have hint := integrable_norm_add_rest hq hj
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h1 : ∫⁻ r in Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (‖linAt c j r z‖ ^ q * (2 * r))
        ∂haarT ι =
      ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z, ENNReal.ofReal
        (‖c j * (r * z j) + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q) ∂haarT ι) *
        ENNReal.ofReal (2 * r) := by
    refine lintegral_congr fun r ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [linAt_eq, ENNReal.ofReal_mul (by positivity)]
  rw [h1, lintegral_torus_disc j
    (F := fun w z ↦ ENNReal.ofReal (‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q))
    (by fun_prop) (fun w z u ↦ by rw [sum_erase_mul_mulSingle])]
  have h2 := hint.lintegral_lt_top
  rwa [lintegral_prod _ (by fun_prop)] at h2

/-- The integral of Theorem 1.2 as an integral over the disc, with the other variables fixed. -/
theorem radialMean_eq_integral_areaD [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    radialMean q c j =
      ∫ z, (∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD) ∂haarT ι := by
  have hint := integrable_norm_linAt_rpow hq hj
  have hint2 := integrable_norm_add_rest hq hj
  have h1 : radialMean q c j =
      ∫ x, ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1)
        ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι) := by
    rw [integral_prod _ hint, radialMean, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (.of_forall fun r ↦ (integral_mul_const _ _).symm)
  have h2 : ∫ z, (∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD) ∂haarT ι =
      ∫ x, ‖c j * x.2 + ∑ i ∈ Finset.univ.erase j, c i * x.1 i‖ ^ q ∂(haarT ι).prod areaD :=
    (integral_prod _ hint2).symm
  have h0 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι),
      0 ≤ ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1) := by
    refine Measure.quasiMeasurePreserving_fst.ae
      (p := fun r : ℝ ↦ r ∈ Ioc (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioc) |>.mono
      fun x hx ↦ ?_
    have : 0 ≤ x.1 := hx.1.le
    positivity
  rw [h1, h2, integral_eq_lintegral_of_nonneg_ae h0 hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity)
      hint2.aestronglyMeasurable]
  congr 1
  rw [lintegral_prod _ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    lintegral_prod _ hint2.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← lintegral_torus_disc j
      (F := fun w z ↦ ENNReal.ofReal (‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q))
      (by fun_prop) (fun w z u ↦ by rw [sum_erase_mul_mulSingle])]
  refine lintegral_congr fun r ↦ ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [linAt_eq, ENNReal.ofReal_mul (by positivity)]

/-- The integral of Theorem 1.2 in terms of `discMean`, with all variables but two fixed. -/
theorem radialMean_eq_integral_discMean [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j k : ι} (hj : c j ≠ 0)
    (hjk : j ≠ k) :
    radialMean q c j =
      ∫ z, discMean q (c j) (c k) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) ∂haarT ι := by
  set D : (ι → Circle) → ℂ := fun z ↦ ∑ i ∈ (Finset.univ.erase j).erase k, c i * z i
  have hsum (z : ι → Circle) : ∑ i ∈ Finset.univ.erase j, c i * z i = c k * z k + D z :=
    (Finset.add_sum_erase _ (fun i ↦ c i * (z i : ℂ))
      (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)).symm
  set G : (ι → Circle) → ℝ :=
    fun z ↦ ∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD
  have hGi : Integrable G (haarT ι) := (integrable_norm_add_rest hq hj).integral_prod_left
  have hmp := measurePreserving_mul_mulSingle (ι := ι) k
  have hGc : Integrable (fun p : (ι → Circle) × Circle ↦ G (p.1 * Pi.mulSingle k p.2))
      ((haarT ι).prod haarC) := hmp.integrable_comp_of_integrable hGi
  have h1 : ∫ z, G z ∂haarT ι = ∫ z, ∫ u, G (z * Pi.mulSingle k u) ∂haarC ∂haarT ι := by
    have h := integral_map (μ := (haarT ι).prod haarC) hmp.measurable.aemeasurable (f := G)
      (by rw [hmp.map_eq]; exact hGi.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    rw [h]
    exact integral_prod _ hGc
  rw [radialMean_eq_integral_areaD hq hj, h1]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [discMean, ← integral_mul_left_eq_self (μ := haarC)
    (fun u : Circle ↦ ∫ w, ‖c j * w + c k * u + D z‖ ^ q ∂areaD) (z k)]
  refine integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun w ↦ ?_))
  have hk : k ∉ (Finset.univ.erase j).erase k := Finset.notMem_erase k _
  have hD' : D (z * Pi.mulSingle k u) = D z := sum_mul_mulSingle c hk z u
  dsimp only
  rw [hsum, hD', Pi.mul_apply, Pi.mulSingle_eq_same, add_assoc]

/-- The integrand in `radialMean_eq_integral_discMean` is integrable. -/
theorem integrable_discMean_sum [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j k : ι} (hj : c j ≠ 0) :
    Integrable (fun z : ι → Circle ↦
      discMean q (c j) (c k) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i)) (haarT ι) := by
  have h := integrable_norm_mul_add_rpow hq hj (C := fun x : (ι → Circle) × Circle ↦
    c k * x.2 + ∑ i ∈ (Finset.univ.erase j).erase k, c i * x.1 i) (by fun_prop)
    (R := ‖c k‖ + ∑ i ∈ (Finset.univ.erase j).erase k, ‖c i‖)
    (fun x ↦ (norm_add_le _ _).trans (add_le_add (by simp)
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp))))
    ((haarT ι).prod haarC)
  refine h.integral_prod_left.integral_prod_left.congr (.of_forall fun z ↦ ?_)
  exact integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun w ↦ by
    simp only [add_assoc]))

/-- The integrals of Theorem 1.2 depend only on the moduli of the coefficients. -/
theorem radialMean_congr [DecidableEq ι] {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) (j : ι) :
    radialMean q c j = radialMean q c' j := by
  have hu : ∀ i, ∃ u : Circle, c' i = c i * u := by
    intro i
    obtain ⟨u, hu⟩ := exists_eq_norm_mul_circle (c i)
    obtain ⟨v, hv⟩ := exists_eq_norm_mul_circle (c' i)
    refine ⟨u⁻¹ * v, ?_⟩
    have := Circle.coe_ne_zero u
    rw [hv, ← h i]
    conv_rhs => arg 1; rw [hu]
    rw [Circle.coe_mul, Circle.coe_inv]
    field_simp
  choose u hu using hu
  have hlin (r : ℝ) (z : ι → Circle) : linAt c' j r z = linAt c j r (u * z) := by
    rw [linAt_eq, linAt_eq, hu j]
    congr 1
    · simp only [Pi.mul_apply, Circle.coe_mul]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu i, Pi.mul_apply, Circle.coe_mul, mul_assoc]
  unfold radialMean
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  congr 1
  simp_rw [hlin]
  exact (integral_mul_left_eq_self (μ := haarT ι) (fun z ↦ ‖linAt c j r z‖ ^ q) u).symm

/-- The integrals of Theorem 1.2 are symmetric in the variables. -/
theorem radialMean_comp_equiv [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (c : ι → ℂ)
    (j : κ) : radialMean q (c ∘ e) j = radialMean q c (e j) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Circle) e) (haarT κ) (haarT ι) := by
    rw [haarT_eq_pi κ, haarT_eq_pi ι]
    exact measurePreserving_piCongrLeft (fun _ : ι ↦ Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts Circle)) e
  have happ (z : κ → Circle) (i : κ) :
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Circle) e z (e i) = z i :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have hlin (r : ℝ) (z : κ → Circle) : linAt (c ∘ e) j r z =
      linAt c (e j) r (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Circle) e z) := by
    unfold linAt linForm
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    by_cases hi : i = j
    · subst hi
      simp [happ]
    · rw [Function.update_of_ne hi, Function.update_of_ne (e.injective.ne hi), happ]
      rfl
  unfold radialMean
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  congr 1
  simp_rw [hlin]
  exact hmp.integral_comp' (fun z ↦ ‖linAt c (e j) r z‖ ^ q)

/-- Coefficients with the same modulus have the same integrals. -/
theorem radialMean_eq_of_norm_eq [DecidableEq ι] {c : ι → ℂ} {j k : ι} (h : ‖c j‖ = ‖c k‖) :
    radialMean q c j = radialMean q c k := by
  have h1 := radialMean_comp_equiv (q := q) (Equiv.swap j k) c k
  rw [Equiv.swap_apply_right] at h1
  rw [← h1]
  rw [radialMean_congr (c := c ∘ Equiv.swap j k) (c' := c) (fun i ↦ ?_) k]
  rw [Function.comp_apply]
  rcases eq_or_ne i j with rfl | hj
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne i k with rfl | hk
  · rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hj hk]

/-- The integrals of Theorem 1.2 are positive if `c_j ≠ 0`. -/
theorem radialMean_pos [DecidableEq ι] (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    0 < radialMean q c j := by
  have hint : Integrable (fun z : ι → Circle ↦
      ∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD) (haarT ι) :=
    (integrable_norm_add_rest hq hj).integral_prod_left
  have hpos (z : ι → Circle) :
      0 < ∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD := by
    set C := ∑ i ∈ Finset.univ.erase j, c i * z i
    have hi : Integrable (fun w ↦ ‖c j * w + C‖ ^ q) areaD := by
      have hm : Measurable fun w : ℂ ↦ ‖c j * w + C‖ ^ q := by fun_prop
      refine ⟨hm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)).2 ?_⟩
      obtain ⟨K, hK⟩ := exists_lintegral_areaD_le hq hj ‖C‖
      exact (hK C le_rfl).trans_lt ENNReal.ofReal_lt_top
    rw [integral_pos_iff_support_of_nonneg (fun w ↦ by positivity) hi]
    have h1 : areaD {-C / c j} = 0 := by
      rw [areaD, smul_apply, measure_singleton, smul_zero]
    have hsub : ({-C / c j}ᶜ : Set ℂ) ⊆ Function.support fun w ↦ ‖c j * w + C‖ ^ q := by
      intro w hw
      have h0 : c j * w + C ≠ 0 := fun h0 ↦ hw <| by
        rw [mem_singleton_iff, eq_div_iff hj]
        linear_combination h0
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) q).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), h1, tsub_zero,
      measure_univ]
    exact zero_lt_one
  rw [radialMean_eq_integral_areaD hq hj,
    integral_pos_iff_support_of_nonneg (fun z ↦ (hpos z).le) hint]
  have h : Function.support (fun z : ι → Circle ↦
      ∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD) = univ :=
    eq_univ_of_forall fun z ↦ (hpos z).ne'
  rw [h, measure_univ]
  exact zero_lt_one

end HilbertPoints
