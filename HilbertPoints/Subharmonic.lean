/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.DiscMeans
import AnalysisToolkit.CirclePolynomials.Hardy

/-!
# Comparison of the integrals of Theorem 1.2

Lemmas 3.1 and 3.3.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The integral means of the subharmonic function `|z + c|^q`, `q > 0`, increase with the
radius. -/
theorem integral_haarC_mono {q R S : ℝ} (hq : 0 < q) (hR : 0 ≤ R) (hRS : R ≤ S) (c : ℂ) :
    ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC ≤ ∫ z : Circle, ‖(S : ℂ) * z + c‖ ^ q ∂haarC := by
  have key (r : ℝ) : ∫ z : Circle, ‖(r : ℂ) * z + c‖ ^ q ∂haarC =
      Real.circleAverage (fun z ↦ ‖z + c‖ ^ q) 0 r := by
    rw [AnalysisToolkit.integral_circle_eq_circleAverage haarC fun z : ℂ ↦ ‖(r : ℂ) * z + c‖ ^ q]
    simp only [Real.circleAverage_def, circleMap_zero, Complex.ofReal_one, one_mul]
  rw [key, key]
  have h := AnalysisToolkit.monotoneOn_circleAverage_norm_rpow (R := S + 1) (p := q)
    (f := fun z ↦ z + c) hq (differentiable_id.add_const c).differentiableOn
  exact h ⟨hR, by linarith⟩ ⟨hR.trans hRS, by linarith⟩ hRS

/-- The integral means of `|z + c|^q` are continuous in the radius. -/
private theorem continuous_means {q : ℝ} (hq : 0 < q) (c : ℂ) :
    Continuous fun R : ℝ ↦ ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC := by
  have h : Continuous (Function.uncurry fun (R : ℝ) (z : Circle) ↦ ‖(R : ℂ) * z + c‖ ^ q) :=
    (by fun_prop : Continuous fun x : ℝ × Circle ↦ ‖(x.1 : ℂ) * x.2 + c‖).rpow_const
      fun _ ↦ Or.inr hq.le
  have := continuous_parametric_integral_of_continuous (μ := haarC) h isCompact_univ
  simpa only [Measure.restrict_univ] using this

/-- A continuous function on `𝕋` with mean `1` that is not constant has `∫ |g|² > 1`, since
`∫ |g|² = 1 + ∫ |g - 1|²`. -/
private theorem one_lt_integral_sq_norm {g : Circle → ℂ} (hg : Continuous g)
    (hmean : ∫ z, g z ∂haarC = 1) {ζ : Circle} (hζ : g ζ ≠ 1) : 1 < ∫ z, ‖g z‖ ^ 2 ∂haarC := by
  have hint : Integrable g haarC := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun z : Circle ↦ ‖g z - 1‖ ^ 2) haarC :=
    ((hg.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpt (z : Circle) : ‖g z‖ ^ 2 = ‖g z - 1‖ ^ 2 + 2 * (g z).re - 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hre : ∫ z, (g z).re ∂haarC = 1 := (integral_re hint).trans (by rw [hmean]; simp)
  have hr : Integrable (fun z : Circle ↦ 2 * (g z).re) haarC := hint.re.const_mul 2
  have hs : Integrable (fun z : Circle ↦ ‖g z - 1‖ ^ 2 + 2 * (g z).re) haarC := hint2.add hr
  have hval : ∫ z, ‖g z‖ ^ 2 ∂haarC = ∫ z, ‖g z - 1‖ ^ 2 ∂haarC + 1 := by
    simp_rw [hpt]
    rw [integral_sub hs (integrable_const 1), integral_add hint2 hr, integral_const_mul, hre,
      integral_const, probReal_univ, one_smul]
    ring
  have hpos : 0 < ∫ z, ‖g z - 1‖ ^ 2 ∂haarC :=
    ((hg.sub continuous_const).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun _ ↦ sq_nonneg _)
      (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ)))
  rw [hval]
  linarith

/-- For `0 < R < |c|` the function `|R z + c|^q` on `𝕋` is `|c|^q |g|²`, where
`g(z) = (1 + R z / c)^{q/2}` is continuous, has mean `1` and is not identically `1`. -/
private theorem exists_binomial_sqrt {q R : ℝ} (hq : 0 < q) (hR : 0 < R) {c : ℂ}
    (hRc : R < ‖c‖) : ∃ g : Circle → ℂ, Continuous g ∧ ∫ z, g z ∂haarC = 1 ∧ (∃ ζ, g ζ ≠ 1) ∧
      ∀ z : Circle, ‖(R : ℂ) * z + c‖ ^ q = ‖c‖ ^ q * ‖g z‖ ^ 2 := by
  have hc0 : 0 < ‖c‖ := hR.trans hRc
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  set t : ℝ := R / ‖c‖ with ht
  have ht0 : 0 < t := div_pos hR hc0
  have ht1 : t < 1 := (div_lt_one hc0).2 hRc
  set g : ℂ → ℂ := fun z ↦ (1 + R / c * z) ^ ((q / 2 : ℝ) : ℂ) with hg
  have hsmall (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 + R / c * z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (mul_le_of_le_one_right ht0.le hz).trans_lt ht1
  have hdiff (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ g z :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + R / c * z) z).cpow_const (hsmall z hz)
  have hcont : Continuous fun z : Circle ↦ g z :=
    continuous_iff_continuousAt.2 fun z ↦
      ContinuousAt.comp (g := g) (hdiff z (Circle.norm_coe z).le).continuousAt
        continuous_subtypeVal.continuousAt
  have hmean : ∫ z : Circle, g z ∂haarC = 1 := by
    rw [AnalysisToolkit.integral_circle_eq_circleAverage haarC g, DiffContOnCl.circleAverage]
    · simp [hg]
    · refine DifferentiableOn.diffContOnCl fun z hz ↦ (hdiff z ?_).differentiableWithinAt
      rw [abs_one, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
      exact hz
  have hne : ∃ ζ : Circle, g ζ ≠ 1 := by
    have hζ : ‖c / (‖c‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le, div_self hc0.ne']
    refine ⟨⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.2 hζ⟩, ?_⟩
    have h1 : 1 + (R : ℂ) / c * (c / (‖c‖ : ℂ)) = ((1 + t : ℝ) : ℂ) := by
      rw [ht]
      push_cast
      field_simp
    have h2 : g (c / (‖c‖ : ℂ)) = (((1 + t) ^ (q / 2) : ℝ) : ℂ) := by
      simp only [hg, h1]
      exact (Complex.ofReal_cpow (by positivity) _).symm
    change g (c / (‖c‖ : ℂ)) ≠ 1
    rw [h2]
    exact_mod_cast (Real.one_lt_rpow (x := 1 + t) (by linarith) (half_pos hq)).ne'
  refine ⟨fun z ↦ g z, hcont, hmean, hne, fun z ↦ ?_⟩
  have h1 : (R : ℂ) * z + c = c * (1 + R / c * z) := by
    field_simp
    ring
  have h2 : ‖g z‖ ^ 2 = ‖1 + R / c * z‖ ^ q := by
    rw [hg]
    simp only [Complex.norm_cpow_real]
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h1, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← h2]

/-- The strict mean value inequality for a radius smaller than `|c|`. -/
private theorem norm_rpow_lt_means {q R : ℝ} (hq : 0 < q) (hR : 0 < R) {c : ℂ} (hRc : R < ‖c‖) :
    ‖c‖ ^ q < ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC := by
  obtain ⟨g, hcont, hmean, ⟨ζ, hζ⟩, hpt⟩ := exists_binomial_sqrt hq hR hRc
  simp_rw [hpt]
  rw [integral_const_mul]
  exact lt_mul_of_one_lt_right (Real.rpow_pos_of_pos (hR.trans hRc) q)
    (one_lt_integral_sq_norm hcont hmean hζ)

/-- The disc charges the open sets that meet it. -/
private theorem areaD_pos_of_isOpen {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (hw1 : ‖w‖ < 1) : 0 < areaD U := by
  have h : 0 < volume (U ∩ Metric.ball (0 : ℂ) 1) :=
    (hU.inter Metric.isOpen_ball).measure_pos volume ⟨w, hw, by simpa using hw1⟩
  rw [areaD, smul_apply, Measure.restrict_apply hU.measurableSet, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) h.ne'

/-- Almost every point of the disc has norm smaller than one and is not a given point. -/
private theorem ae_areaD (w₀ : ℂ) : ∀ᵐ w ∂areaD, ‖w‖ < 1 ∧ w ≠ w₀ := by
  filter_upwards [ae_norm_lt_one_areaD, ae_mul_add_ne_zero_areaD one_ne_zero (-w₀)] with w hw h
  exact ⟨hw, fun e ↦ h (by rw [e, one_mul, add_neg_cancel])⟩

/-- The strict mean value inequality for `|z + c|^q`, `q > 0`, on a circle centred at `0`. -/
theorem norm_rpow_lt_integral_haarC {q R : ℝ} (hq : 0 < q) (hR : 0 < R) (c : ℂ) :
    ‖c‖ ^ q < ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h (z : Circle) : ‖(R : ℂ) * z + 0‖ ^ q = R ^ q := by
      rw [add_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    simp only [h, integral_const, probReal_univ, one_smul, norm_zero, Real.zero_rpow hq.ne']
    exact Real.rpow_pos_of_pos hR q
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : 0 < min R (‖c‖ / 2) := lt_min hR (by positivity)
  exact (norm_rpow_lt_means hq h1 ((min_le_right _ _).trans_lt (by linarith))).trans_le
    (integral_haarC_mono hq h1.le (min_le_left _ _) c)

/-- (3.9): `|a w + b| < |a + b w|` in the unit disc, for `a > b > 0`. -/
theorem norm_mul_add_lt {a b : ℝ} (hb : 0 < b) (hab : b < a) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖a * w + b‖ < ‖a + b * w‖ := by
  have h1 : ‖w‖ ^ 2 < 1 := by
    have := norm_nonneg w
    nlinarith
  have ha : b ^ 2 < a ^ 2 := by nlinarith
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
  nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 h1)]

/-- **Lemma 3.1.** If `2 < p < ∞` and `a > b > 0`, then
`∫_𝕋 ∫_𝔻 |a w + b z + c|^{p-2} dA(w) dm₁(z) < ∫_𝕋 ∫_𝔻 |a z + b w + c|^{p-2} dA(w) dm₁(z)`
for every complex number `c`. -/
theorem lemma_3_1 (hp : 2 < p) {a b : ℝ} (hb : 0 < b) (hab : b < a) (c : ℂ) :
    discMean (p - 2) a b c < discMean (p - 2) b a c := by
  have hq : 0 < p - 2 := by linarith
  have ha : 0 < a := hb.trans hab
  set M : ℝ → ℝ := fun R ↦ ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ (p - 2) ∂haarC with hM
  have hMc : Continuous M := continuous_means hq c
  have hrep (u v : ℝ) (hu : 0 < u) :
      discMean (p - 2) u v c = ∫ w, M ‖(u : ℂ) * w + v‖ ∂areaD :=
    eq_3_8 (by linarith) (by exact_mod_cast hu.ne') _ _
  have hint (u v : ℝ) : Integrable (fun w ↦ M ‖(u : ℂ) * w + v‖) areaD := by
    refine Integrable.of_bound (hMc.comp (by fun_prop)).aestronglyMeasurable (M (|u| + |v|)) ?_
    filter_upwards [ae_areaD 0] with w hw
    have h0 : 0 ≤ M ‖(u : ℂ) * w + v‖ := integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg h0]
    refine integral_haarC_mono hq (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) c
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg u) hw.1.le
    · simp
  rw [hrep a b ha, hrep b a hb, ← sub_pos, ← integral_sub (hint b a) (hint a b)]
  set F : ℂ → ℝ := fun w ↦ M ‖(b : ℂ) * w + a‖ - M ‖(a : ℂ) * w + b‖ with hF
  have hFc : Continuous F :=
    (hMc.comp (by fun_prop : Continuous fun w : ℂ ↦ ‖(b : ℂ) * w + a‖)).sub
      (hMc.comp (by fun_prop : Continuous fun w : ℂ ↦ ‖(a : ℂ) * w + b‖))
  have hnn : 0 ≤ᵐ[areaD] F := by
    filter_upwards [ae_areaD 0] with w hw
    refine sub_nonneg.2 (integral_haarC_mono hq (norm_nonneg _) ?_ c)
    rw [add_comm (b * w : ℂ)]
    exact (norm_mul_add_lt hb hab hw.1).le
  refine (integral_pos_iff_support_of_nonneg_ae hnn ((hint b a).sub (hint a b))).2 ?_
  set w₀ : ℂ := -(b / a : ℝ) with hw₀
  have hw1 : ‖w₀‖ < 1 := by
    rw [hw₀, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one ha).2 hab
  have hpos : 0 < F w₀ := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h0 : (a : ℂ) * w₀ + b = 0 := by
      rw [hw₀]
      push_cast
      field_simp
      ring
    have h1 : 0 < ‖(b : ℂ) * w₀ + a‖ := by
      have := norm_mul_add_lt hb hab hw1
      rw [h0, norm_zero, add_comm] at this
      exact this
    have h2 : M 0 = ‖c‖ ^ (p - 2) := by
      simp [hM]
    rw [hF]
    simp only [h0, norm_zero, h2, sub_pos]
    exact norm_rpow_lt_integral_haarC hq h1 c
  refine (areaD_pos_of_isOpen (isOpen_lt continuous_const hFc) hpos hw1).trans_le
    (measure_mono fun w hw ↦ ?_)
  exact (show 0 < F w from hw).ne'

/-- Lemma 3.1 for the integrals of Theorem 1.2: the larger coefficient has the smaller integral,
`p > 2`. -/
theorem radialMean_lt [DecidableEq ι]
    (hp : 2 < p) {c : ι → ℂ} {j k : ι} (hk : c k ≠ 0) (h : ‖c k‖ < ‖c j‖) :
    radialMean (p - 2) c j < radialMean (p - 2) c k := by
  have hq : -2 < p - 2 := by linarith
  have hj : c j ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hjk : j ≠ k := fun e ↦ h.ne (by rw [e])
  have hD : (Finset.univ.erase k).erase j = (Finset.univ.erase j).erase k :=
    Finset.erase_right_comm
  have h1 := integrable_discMean_sum (k := k) hq hj
  have h2 := integrable_discMean_sum (k := j) hq hk
  rw [radialMean_eq_integral_discMean hq hj hjk, radialMean_eq_integral_discMean hq hk hjk.symm,
    ← sub_pos]
  rw [hD] at h2 ⊢
  rw [← integral_sub h2 h1]
  have hlt (z : ι → Circle) :
      discMean (p - 2) (c j) (c k) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) <
        discMean (p - 2) (c k) (c j) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) := by
    rw [discMean_norm, discMean_norm _ (c k)]
    exact lemma_3_1 hp (norm_pos_iff.2 hk) h _
  refine (integral_pos_iff_support_of_nonneg (fun z ↦ (sub_pos.2 (hlt z)).le) (h2.sub h1)).2 ?_
  rw [show Function.support _ = univ from
    eq_univ_of_forall fun z ↦ (sub_pos.2 (hlt z)).ne', measure_univ]
  exact one_pos

/-- **Lemma 3.3.** If `1 ≤ p < 2` and `φ(z) = a z₁ + b z₂` with `a > b > 0`, then
`∫₀¹ ∫ |φ₁(z, r)|^{p-2} dm₂(z) 2r dr > ∫₀¹ ∫ |φ₂(z, r)|^{p-2} dm₂(z) 2r dr`. -/
theorem lemma_3_3 (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    radialMean (p - 2) ![(a : ℂ), b] 1 < radialMean (p - 2) ![(a : ℂ), b] 0 := by
  have hq : -2 < p - 2 := by linarith
  have hq0 : p - 2 < 0 := by linarith
  have ha : 0 < a := hb.trans hab
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hrad (j k : Fin 2) (hjk : j ≠ k) (hj : ![(a : ℂ), b] j ≠ 0) :
      radialMean (p - 2) ![(a : ℂ), b] j =
        ∫ w, ‖![(a : ℂ), b] j * w + ![(a : ℂ), b] k‖ ^ (p - 2) ∂areaD := by
    have h0 : (Finset.univ.erase j).erase k = ∅ :=
      (by decide : ∀ j k : Fin 2, j ≠ k → (Finset.univ.erase j).erase k = ∅) j k hjk
    rw [radialMean_eq_integral_discMean hq hj hjk]
    simp only [h0, Finset.sum_empty, integral_const, probReal_univ, one_smul]
    rw [eq_3_8 hq hj]
    simp
  rw [hrad 1 0 (by decide) (by simpa using hbC), hrad 0 1 (by decide) (by simpa using haC)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hint : Integrable (fun w : ℂ ↦ ‖(a : ℂ) * w + b‖ ^ (p - 2)) areaD := by
    obtain ⟨C, hC⟩ := exists_lintegral_areaD_le hq haC b
    refine (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun w ↦ by positivity)).1 ?_
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC b ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hae : ∀ᵐ w ∂areaD, ‖(b : ℂ) * w + a‖ ^ (p - 2) < ‖(a : ℂ) * w + b‖ ^ (p - 2) := by
    filter_upwards [ae_areaD (-(b / a : ℂ))] with w hw
    have h0 : (a : ℂ) * w + b ≠ 0 := by
      intro h
      refine hw.2 ?_
      field_simp
      linear_combination h
    have h1 := norm_mul_add_lt hb hab hw.1
    rw [add_comm (a : ℂ)] at h1
    exact Real.rpow_lt_rpow_of_neg (norm_pos_iff.2 h0) h1 hq0
  have hint' : Integrable (fun w : ℂ ↦ ‖(b : ℂ) * w + a‖ ^ (p - 2)) areaD := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hae] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact hw.le
  rw [← sub_pos, ← integral_sub hint hint']
  have hnn : 0 ≤ᵐ[areaD] fun w : ℂ ↦
      ‖(a : ℂ) * w + b‖ ^ (p - 2) - ‖(b : ℂ) * w + a‖ ^ (p - 2) :=
    hae.mono fun w hw ↦ (sub_pos.2 hw).le
  refine (integral_pos_iff_support_of_nonneg_ae hnn (hint.sub hint')).2 ?_
  refine one_pos.trans_eq (measure_univ.symm.trans (measure_congr ?_))
  exact (eventuallyEqSet_univ.2 (hae.mono fun w hw ↦ (sub_pos.2 hw).ne')).symm

end HilbertPoints
