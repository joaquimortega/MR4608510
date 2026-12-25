/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.EvenPowers
public import HilbertPoints.LinearFormula

/-!
# The central limit theorem for Steinhaus variables

The limit of `‖d^{-1/2} (z_1 + ⋯ + z_d)‖_p` at the end of the proof of Theorem 5.2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {p : ℝ}

private theorem isHaarMeasure_haarC : haarC.IsHaarMeasure := by
  unfold haarC
  infer_instance

private theorem isProbabilityMeasure_haarC : IsProbabilityMeasure haarC := ⟨by
  rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self⟩

attribute [local instance] isHaarMeasure_haarC isProbabilityMeasure_haarC

/-- The mean of `|Re (u w)|^p` over `u ∈ 𝕋` is `κ_p |w|^p`. -/
private theorem integral_abs_re_mul_rpow (hp : 0 < p) (w : ℂ) :
    ∫ u : Circle, |((u : ℂ) * w).re| ^ p ∂haarC =
      (∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC) * ‖w‖ ^ p := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.zero_rpow hp.ne']
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  obtain ⟨v, hv⟩ : ∃ v : Circle, w = (‖w‖ : ℂ) * v := by
    refine ⟨⟨w / ‖w‖, ?_⟩, ?_⟩
    · simp [Submonoid.unitSphere, hn]
    · change w = (‖w‖ : ℂ) * (w / ‖w‖)
      rw [mul_div_cancel₀]
      exact_mod_cast hn
  have h : ∀ u : Circle, |((u : ℂ) * w).re| ^ p = |((u * v : Circle) : ℂ).re| ^ p * ‖w‖ ^ p := by
    intro u
    have : (u : ℂ) * w = (‖w‖ : ℂ) * ((u * v : Circle) : ℂ) := by
      conv_lhs => rw [hv]
      push_cast
      ring
    rw [this, Complex.re_ofReal_mul, abs_mul, abs_norm,
      Real.mul_rpow (norm_nonneg _) (abs_nonneg _), mul_comm]
  simp_rw [h]
  rw [integral_mul_const,
    integral_mul_right_eq_self (μ := haarC) (fun u : Circle ↦ |(u : ℂ).re| ^ p) v]

/-- The projection on the real axis of a rotation invariant random variable `X`:
`E |Re X|^p = κ_p E |X|^p`, where `κ_p = ∫ |Re u|^p dm₁(u)`. -/
theorem integral_abs_re_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hp : 0 < p) {X : Ω → ℂ} (hX : AEMeasurable X μ) (hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ)
    (hrot : ∀ u : Circle, μ.map (fun ω ↦ (u : ℂ) * X ω) = μ.map X) :
    ∫ ω, |(X ω).re| ^ p ∂μ = (∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC) * ∫ ω, ‖X ω‖ ^ p ∂μ := by
  set ν := μ.map X
  have hc : Continuous fun w : ℂ ↦ |w.re| ^ p :=
    (Complex.continuous_re.abs).rpow_const fun _ ↦ Or.inr hp.le
  have hn : Continuous fun w : ℂ ↦ ‖w‖ ^ p := continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
  have hmap : ∀ g : ℂ → ℝ, Continuous g → ∫ w, g w ∂ν = ∫ ω, g (X ω) ∂μ := fun g hg ↦
    integral_map hX hg.aestronglyMeasurable
  have hintν : Integrable (fun w : ℂ ↦ ‖w‖ ^ p) ν :=
    (integrable_map_measure hn.aestronglyMeasurable hX).2 hint
  have hrotν : ∀ u : Circle, ∫ w, |((u : ℂ) * w).re| ^ p ∂ν = ∫ w, |w.re| ^ p ∂ν := by
    intro u
    have hu : AEMeasurable (fun ω ↦ (u : ℂ) * X ω) μ := hX.const_mul _
    calc ∫ w, |((u : ℂ) * w).re| ^ p ∂ν = ∫ ω, |((u : ℂ) * X ω).re| ^ p ∂μ :=
          hmap (fun w ↦ |((u : ℂ) * w).re| ^ p) (hc.comp (continuous_const_mul _))
      _ = ∫ w, |w.re| ^ p ∂μ.map (fun ω ↦ (u : ℂ) * X ω) :=
          (integral_map hu hc.aestronglyMeasurable).symm
      _ = ∫ w, |w.re| ^ p ∂ν := by rw [hrot u]
  have hprod : Integrable (Function.uncurry fun (u : Circle) (w : ℂ) ↦ |((u : ℂ) * w).re| ^ p)
      (haarC.prod ν) := by
    refine (hintν.comp_snd haarC).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hc.comp ((continuous_subtypeVal.comp continuous_fst).mul
        continuous_snd)).aestronglyMeasurable
    · rw [Function.uncurry, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
      exact (Complex.abs_re_le_norm _).trans (by simp)
  calc ∫ ω, |(X ω).re| ^ p ∂μ = ∫ w, |w.re| ^ p ∂ν := (hmap _ hc).symm
    _ = ∫ u : Circle, ∫ w, |((u : ℂ) * w).re| ^ p ∂ν ∂haarC := by
        simp_rw [hrotν]
        simp
    _ = ∫ w, ∫ u : Circle, |((u : ℂ) * w).re| ^ p ∂haarC ∂ν := integral_integral_swap hprod
    _ = _ := by
        simp_rw [integral_abs_re_mul_rpow hp]
        rw [integral_const_mul, hmap _ hn]

/-- The rotation invariant density `e^{-|w|²/2} dA(w)` of the complex Gaussian (up to `2π`). -/
private def gaussC : Measure ℂ :=
  volume.withDensity fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 2))

private theorem integral_gaussC (g : ℂ → ℝ) :
    ∫ w, g w ∂gaussC = ∫ w : ℂ, Real.exp (-‖w‖ ^ 2 / 2) * g w := by
  rw [gaussC, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem integral_norm_rpow_gaussC (hp : 0 < p) :
    ∫ w, ‖w‖ ^ p ∂gaussC = 2 * Real.pi * (2 ^ (p / 2) * Real.Gamma (1 + p / 2)) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := 1 / 2)
    one_le_two (by linarith) (by norm_num)
  have e : ∀ w : ℂ, Real.exp (-‖w‖ ^ 2 / 2) * ‖w‖ ^ p =
      ‖w‖ ^ p * Real.exp (-(1 / 2) * ‖w‖ ^ (2 : ℝ)) := fun w ↦ by
    rw [Real.rpow_two, mul_comm]
    ring_nf
  rw [integral_gaussC]
  simp_rw [e]
  rw [h, show (p + 2) / 2 = 1 + p / 2 by ring,
    show -(p + 2) / 2 = -(p / 2 + 1) by ring, one_div, Real.inv_rpow zero_le_two,
    Real.rpow_neg zero_le_two, inv_inv, Real.rpow_add two_pos, Real.rpow_one]
  ring

private theorem integral_abs_re_rpow_gaussC :
    ∫ w, |w.re| ^ p ∂gaussC = 2 * Real.pi * ∫ x, |x| ^ p ∂gaussianReal 0 1 := by
  have h1 : ∫ w, |w.re| ^ p ∂gaussC =
      ∫ x : ℝ × ℝ, (Real.exp (-x.1 ^ 2 / 2) * |x.1| ^ p) * Real.exp (-x.2 ^ 2 / 2) := by
    rw [integral_gaussC, ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [Complex.measurableEquivRealProd_apply]
    rw [mul_right_comm, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have h2 : ∫ y : ℝ, Real.exp (-y ^ 2 / 2) = √(2 * Real.pi) := by
    have := integral_gaussian (1 / 2)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
    rw [← this]
    congr 1 with y
    ring_nf
  have h3 : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) * |x| ^ p =
      √(2 * Real.pi) * ∫ x, |x| ^ p ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have : √(2 * Real.pi) ≠ 0 := by positivity
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    field_simp
  rw [h1, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * |x| ^ p)
      (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)), h2, h3, mul_right_comm,
    Real.mul_self_sqrt (by positivity)]

private theorem map_rotation_gaussC (u : Circle) : gaussC.map (fun w ↦ (u : ℂ) * w) = gaussC := by
  have hm : Measurable fun w : ℂ ↦ (u : ℂ) * w := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hρ : Measurable fun w : ℂ ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 2)) := by fun_prop
  rw [lintegral_map hg hm, gaussC, lintegral_withDensity_eq_lintegral_mul _ hρ (hg.fun_comp hm),
    lintegral_withDensity_eq_lintegral_mul _ hρ hg]
  have h := (rotation u).measurePreserving.lintegral_comp (hρ.mul hg)
  rw [← h]
  exact lintegral_congr fun w ↦ by simp [rotation_apply]

/-- The absolute moments of the normal law, `E |N|^p = 2^{p/2} κ_p Γ(1 + p/2)`. -/
theorem integral_abs_rpow_gaussianReal (hp : 0 < p) :
    ∫ x, |x| ^ p ∂gaussianReal 0 1 =
      2 ^ (p / 2) * (∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC) * Real.Gamma (1 + p / 2) := by
  have hpos : 0 < ∫ w, ‖w‖ ^ p ∂gaussC := by
    rw [integral_norm_rpow_gaussC hp]
    have := Real.Gamma_pos_of_pos (show 0 < 1 + p / 2 by linarith)
    positivity
  have : IsFiniteMeasure gaussC := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    have h : Integrable fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2 / 2) := by
      have h0 := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 1 / 2)
        one_le_two (by norm_num) (by norm_num)
      refine Integrable.of_integral_ne_zero ?_
      have e : ∀ w : ℂ, Real.exp (-‖w‖ ^ 2 / 2) =
          ‖w‖ ^ (0 : ℝ) * Real.exp (-(1 / 2) * ‖w‖ ^ (2 : ℝ)) := fun w ↦ by
        rw [Real.rpow_two, Real.rpow_zero, one_mul]
        ring_nf
      simp_rw [e]
      rw [h0]
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (0 + 2) / 2 by norm_num)
      positivity
    exact h.hasFiniteIntegral
  have h := integral_abs_re_rpow (μ := gaussC) hp (X := id) aemeasurable_id
    (Integrable.of_integral_ne_zero hpos.ne') fun u ↦ by
      rw [Measure.map_id]
      exact map_rotation_gaussC u
  simp only [id] at h
  rw [integral_abs_re_rpow_gaussC, integral_norm_rpow_gaussC hp] at h
  refine mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) ?_
  rw [h]
  ring

/-- Convergence in law together with a uniform bound of the moments of order `2m` gives the
convergence of the absolute moments of order `p < 2m`. -/
private theorem tendsto_integral_abs_rpow_of_moment_le {ν : ℕ → ProbabilityMeasure ℝ}
    {ν₀ : ProbabilityMeasure ℝ} (h : Tendsto ν atTop (𝓝 ν₀)) {m : ℕ} (hp : 0 < p)
    (hpm : p < 2 * m) {C : ℝ}
    (hint : ∀ n, Integrable (fun x ↦ x ^ (2 * m)) (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, x ^ (2 * m) ∂(ν n : Measure ℝ) ≤ C)
    (hint₀ : Integrable (fun x ↦ x ^ (2 * m)) (ν₀ : Measure ℝ))
    (hC₀ : ∫ x, x ^ (2 * m) ∂(ν₀ : Measure ℝ) ≤ C) :
    Tendsto (fun n ↦ ∫ x, |x| ^ p ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ p ∂(ν₀ : Measure ℝ))) := by
  have key : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable (fun x ↦ x ^ (2 * m)) μ →
      ∫ x, x ^ (2 * m) ∂μ ≤ C → ∀ K : ℝ, 0 < K →
      dist (∫ x, |x| ^ p ∂μ) (∫ x, (min |x| K) ^ p ∂μ) ≤ K ^ (p - 2 * m) * C := by
    intro μ _ hi hle K hK
    have hmin : Integrable (fun x : ℝ ↦ (min |x| K) ^ p) μ := by
      refine Integrable.of_bound ?_ (K ^ p) (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_abs.min continuous_const).rpow_const
          fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      · have h0 : 0 ≤ min |x| K := le_min (abs_nonneg _) hK.le
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
        exact Real.rpow_le_rpow h0 (min_le_right _ _) hp.le
    have hb : ∀ x : ℝ, 0 ≤ |x| ^ p - (min |x| K) ^ p ∧
        |x| ^ p - (min |x| K) ^ p ≤ K ^ (p - 2 * m) * x ^ (2 * m) := by
      intro x
      have hx2 : 0 ≤ x ^ (2 * m) := (even_two_mul m).pow_nonneg x
      rcases le_total |x| K with hx | hx
      · rw [min_eq_left hx, sub_self]
        exact ⟨le_rfl, mul_nonneg (Real.rpow_nonneg hK.le _) hx2⟩
      rw [min_eq_right hx]
      have hx0 : 0 < |x| := hK.trans_le hx
      refine ⟨sub_nonneg.2 (Real.rpow_le_rpow hK.le hx hp.le), ?_⟩
      refine (sub_le_self _ (Real.rpow_nonneg hK.le _)).trans ?_
      have e : |x| ^ p = |x| ^ (p - 2 * m) * x ^ (2 * m) := by
        rw [← (even_two_mul m).pow_abs x, ← Real.rpow_natCast |x|, ← Real.rpow_add hx0]
        push_cast
        ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hK hx (by linarith)) hx2
    have hpint : Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
      have hc : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p - (min |x| K) ^ p) μ :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).sub
          ((continuous_abs.min continuous_const).rpow_const
            fun _ ↦ Or.inr hp.le)).aestronglyMeasurable
      have hd : Integrable (fun x : ℝ ↦ |x| ^ p - (min |x| K) ^ p) μ :=
        (hi.const_mul (K ^ (p - 2 * m))).mono' hc (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (hb x).1]
          exact (hb x).2)
      exact (hd.add hmin).congr (ae_of_all _ fun x ↦ by simp)
    rw [Real.dist_eq, ← integral_sub hpint hmin, abs_of_nonneg
      (integral_nonneg fun x ↦ (hb x).1)]
    calc ∫ x, |x| ^ p - (min |x| K) ^ p ∂μ ≤ ∫ x, K ^ (p - 2 * m) * x ^ (2 * m) ∂μ :=
          MeasureTheory.integral_mono (hpint.sub hmin) (hi.const_mul _) fun x ↦ (hb x).2
      _ ≤ K ^ (p - 2 * m) * C := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hK.le _)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun K : ℝ ↦ K ^ (p - 2 * m) * C) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 * m - p by linarith)).mul_const C
    simpa only [neg_sub, zero_mul] using this
  obtain ⟨K, hK, hK0⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).and
    (eventually_gt_atTop 0)).exists
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (min |x| K) ^ p)
    ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hp.le) (K ^ p) fun x ↦ by
      have h0 : 0 ≤ min |x| K := le_min (abs_nonneg _) hK0.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
      exact Real.rpow_le_rpow h0 (min_le_right _ _) hp.le
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h g
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := key (ν n) (hint n) (hC n) K hK0
  have h2 := key ν₀ hint₀ hC₀ K hK0
  rw [dist_comm] at h2
  have h3 : dist (∫ x, (min |x| K) ^ p ∂(ν n : Measure ℝ))
      (∫ x, (min |x| K) ^ p ∂(ν₀ : Measure ℝ)) < ε / 3 := hN n hn
  refine (dist_triangle4 _ (∫ x, (min |x| K) ^ p ∂(ν n : Measure ℝ))
    (∫ x, (min |x| K) ^ p ∂(ν₀ : Measure ℝ)) _).trans_lt ?_
  linarith

/-- The variables `√2 Re z_k` have mean `0`. -/
private theorem integral_sqrt_two_mul_re : ∫ u : Circle, √2 * (u : ℂ).re ∂haarC = 0 := by
  have h : ∫ u : Circle, (u : ℂ) ∂haarC = 0 := by
    have := integral_coe_zpow_haarMeasure 1
    simpa [haarC] using this
  have hi : Integrable (fun u : Circle ↦ (u : ℂ)) haarC :=
    (by fun_prop : Continuous fun u : Circle ↦ (u : ℂ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex, h, Complex.zero_re] at h2
  rw [integral_const_mul, h2, mul_zero]

/-- The variables `√2 Re z_k` have variance `1`. -/
private theorem integral_sqrt_two_mul_re_sq :
    ∫ u : Circle, (√2 * (u : ℂ).re) ^ 2 ∂haarC = 1 := by
  have h : ∫ u : Circle, (u : ℂ) ^ 2 ∂haarC = 0 := by
    have := integral_coe_zpow_haarMeasure 2
    simpa [haarC, zpow_ofNat] using this
  have hi : Integrable (fun u : Circle ↦ (u : ℂ) ^ 2) haarC :=
    (by fun_prop : Continuous fun u : Circle ↦ (u : ℂ) ^ 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex, h, Complex.zero_re] at h2
  have e : ∀ u : Circle, (√2 * (u : ℂ).re) ^ 2 = 1 + ((u : ℂ) ^ 2).re := fun u ↦ by
    have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [mul_pow, Real.sq_sqrt zero_le_two, sq (u : ℂ), Complex.mul_re]
    linear_combination hu
  simp_rw [e]
  have hi' : Integrable (fun u : Circle ↦ ((u : ℂ) ^ 2).re) haarC := hi.re
  rw [integral_add (integrable_const _) hi', h2]
  simp

/-- The real part of `d^{-1/2} (z_1 + ⋯ + z_d)`, times `√2`. -/
private def reSum (d : ℕ) (z : Fin d → Circle) : ℝ :=
  √2 * (lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z).re

private theorem continuous_lin_const {ι : Type*} [Fintype ι] (c : ι → ℂ) : Continuous (lin c) := by
  unfold lin linForm
  fun_prop

private theorem continuous_reSum (d : ℕ) : Continuous (reSum d) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_lin_const _))

private theorem integrable_comp_reSum (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun z ↦ g (reSum d z)) (haarT (Fin d)) :=
  (hg.comp (continuous_reSum d)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The moments of even order of the normalized real parts are bounded. -/
private theorem integral_reSum_pow_le (d m : ℕ) :
    ∫ z, reSum d z ^ (2 * m) ∂haarT (Fin d) ≤ 2 ^ m * m.factorial := by
  set c : Fin d → ℂ := fun _ ↦ ((√d)⁻¹ : ℂ) with hc
  have h1 : norm2 c ≤ 1 := by
    rw [norm2, Real.sqrt_le_one]
    simp only [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_le_one
  have h2 : ∀ z, reSum d z ^ (2 * m) ≤ 2 ^ m * ‖lin c z‖ ^ (2 * m) := by
    intro z
    have e : reSum d z ^ (2 * m) = 2 ^ m * ((lin c z).re ^ 2) ^ m := by
      rw [reSum, pow_mul, mul_pow, Real.sq_sqrt zero_le_two, mul_pow]
    rw [e, pow_mul ‖lin c z‖]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have h3 : Integrable (fun z ↦ 2 ^ m * ‖lin c z‖ ^ (2 * m)) (haarT (Fin d)) :=
    (continuous_const.mul ((continuous_lin_const c).norm.pow _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc ∫ z, reSum d z ^ (2 * m) ∂haarT (Fin d)
      ≤ ∫ z, 2 ^ m * ‖lin c z‖ ^ (2 * m) ∂haarT (Fin d) :=
        MeasureTheory.integral_mono (integrable_comp_reSum d (continuous_pow _)) h3 h2
    _ = 2 ^ m * ∫ z, ‖lin c z‖ ^ (2 * m) ∂haarT (Fin d) := integral_const_mul _ _
    _ ≤ 2 ^ m * m.factorial := by
        refine mul_le_mul_of_nonneg_left ((integral_norm_lin_pow_le c m).trans ?_) (by positivity)
        refine mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ ?_ h1)
        exact Real.sqrt_nonneg _

/-- The first `d` coordinates of a sequence of independent Steinhaus variables. -/
private theorem measurePreserving_finCoords (d : ℕ) :
    MeasurePreserving (fun (ω : ℕ → Circle) (i : Fin d) ↦ ω i)
      (Measure.infinitePi fun _ ↦ haarC) (haarT (Fin d)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ haarC) Fin.val_injective,
    Measure.infinitePi_eq_pi, haarT_eq_pi]
  rfl

/-- The central limit theorem for the normalized sums of the variables `√2 Re z_k`. -/
private theorem tendsto_map_reSum :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun d : ℕ ↦ ⟨(haarT (Fin d)).map (reSum d),
        inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  set P : Measure (ℕ → Circle) := Measure.infinitePi fun _ ↦ haarC
  set X : ℕ → (ℕ → Circle) → ℝ := fun k ω ↦ √2 * (ω k : ℂ).re with hX
  have hg : Continuous fun u : Circle ↦ √2 * (u : ℂ).re :=
    continuous_const.mul (Complex.continuous_re.comp continuous_subtypeVal)
  have heval : ∀ k, MeasurePreserving (fun ω : ℕ → Circle ↦ ω k) P haarC := fun k ↦
    measurePreserving_eval_infinitePi _ k
  have hcomp : ∀ (k : ℕ) (g : Circle → ℝ), Continuous g → ∫ ω, g (ω k) ∂P = ∫ u, g u ∂haarC := by
    intro k g hg
    rw [← (heval k).map_eq, integral_map (heval k).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have h0 : P[X 0] = 0 := by
    rw [← integral_sqrt_two_mul_re]
    exact hcomp 0 _ hg
  have h1 : P[X 0 ^ 2] = 1 := by
    rw [← integral_sqrt_two_mul_re_sq]
    exact hcomp 0 (fun u ↦ (√2 * (u : ℂ).re) ^ 2) (hg.pow 2)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ haarC) (X := fun _ u ↦ √2 * (u : ℂ).re)
      fun _ ↦ hg.measurable
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    have h : ∀ i, IdentDistrib (fun ω : ℕ → Circle ↦ ω i) id P haarC := fun i ↦
      ⟨(heval i).measurable.aemeasurable, aemeasurable_id, by rw [(heval i).map_eq,
        Measure.map_id]⟩
    exact ((h k).trans (h 0).symm).comp hg.measurable
  have h := (tendstoInDistribution_inv_sqrt_mul_sum (Y := id) (P' := gaussianReal 0 1)
    HasLaw.id h0 h1 hindep hident).tendsto
  have e : ∀ d : ℕ, P.map (fun ω ↦ (√d)⁻¹ * ∑ k ∈ Finset.range d, X k ω) =
      (haarT (Fin d)).map (reSum d) := by
    intro d
    rw [← (measurePreserving_finCoords d).map_eq,
      Measure.map_map (continuous_reSum d).measurable (measurePreserving_finCoords d).measurable]
    congr 1 with ω
    simp only [Function.comp, reSum, lin, linForm, hX, ← Finset.mul_sum, Complex.re_ofReal_mul,
      ← Complex.ofReal_inv, Complex.re_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℂ).re)]
    ring
  simp only [e, Measure.map_id] at h
  exact h

/-- The central limit theorem for `d^{-1/2} (z_1 + ⋯ + z_d)`, with convergence of the absolute
moments of the real parts. -/
theorem tendsto_integral_abs_re_rpow (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ ∫ z, |√2 * (lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z).re| ^ p ∂haarT (Fin d))
      atTop (𝓝 (∫ x, |x| ^ p ∂gaussianReal 0 1)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt p
  have hpm : p < 2 * m := by linarith
  have hgint : Integrable (fun x : ℝ ↦ x ^ (2 * m)) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal ((2 * m : ℕ) : NNReal)).integrable_norm_pow').congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [id, Real.norm_eq_abs]
    exact (even_two_mul m).pow_abs x
  have hc : Continuous fun x : ℝ ↦ |x| ^ p := continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have h := tendsto_integral_abs_rpow_of_moment_le (p := p) (m := m) tendsto_map_reSum hp hpm
    (C := max (2 ^ m * m.factorial) (∫ x, x ^ (2 * m) ∂gaussianReal 0 1))
    (fun d ↦ (integrable_map_measure (continuous_pow _).aestronglyMeasurable
      (continuous_reSum d).aemeasurable).2 (integrable_comp_reSum d (continuous_pow _)))
    (fun d ↦ by
      change ∫ x, x ^ (2 * m) ∂(haarT (Fin d)).map (reSum d) ≤ _
      rw [integral_map (continuous_reSum d).aemeasurable (continuous_pow _).aestronglyMeasurable]
      exact (integral_reSum_pow_le d m).trans (le_max_left _ _))
    hgint (le_max_right _ _)
  refine h.congr fun d ↦ ?_
  change ∫ x, |x| ^ p ∂(haarT (Fin d)).map (reSum d) = _
  rw [integral_map (continuous_reSum d).aemeasurable hc.aestronglyMeasurable]
  rfl

/-- `E |d^{-1/2} (z_1 + ⋯ + z_d)|^p → Γ(1 + p/2)` as `d → ∞`, for independent Steinhaus
variables. -/
theorem tendsto_integral_norm_rpow (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ ∫ z, ‖lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z‖ ^ p ∂haarT (Fin d)) atTop
      (𝓝 (Real.Gamma (1 + p / 2))) := by
  set κ := ∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC with hκ
  have hκ0 : 0 < κ := by
    have hc : Continuous fun u : Circle ↦ |(u : ℂ).re| ^ p :=
      ((Complex.continuous_re.comp continuous_subtypeVal).abs).rpow_const fun _ ↦ Or.inr hp.le
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun u ↦ Real.rpow_nonneg (abs_nonneg _) _) (x := 1) (by simp)
  have h2 : (0 : ℝ) < 2 ^ (p / 2) * κ := mul_pos (Real.rpow_pos_of_pos two_pos _) hκ0
  have e : ∀ d : ℕ, ∫ z, |√2 * (lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z).re| ^ p ∂haarT (Fin d) =
      (2 ^ (p / 2) * κ) *
        ∫ z, ‖lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z‖ ^ p ∂haarT (Fin d) := by
    intro d
    set c : Fin d → ℂ := fun _ ↦ ((√d)⁻¹ : ℂ)
    have hint : Integrable (fun z ↦ ‖lin c z‖ ^ p) (haarT (Fin d)) :=
      ((continuous_lin_const c).norm.rpow_const fun _ ↦
        Or.inr hp.le).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hrot : ∀ u : Circle, (haarT (Fin d)).map (fun z ↦ (u : ℂ) * lin c z) =
        (haarT (Fin d)).map (lin c) := by
      intro u
      have h : (fun z ↦ (u : ℂ) * lin c z) = lin c ∘ ((fun _ ↦ u) * ·) := by
        funext z
        simp only [Function.comp, lin, linForm, Pi.mul_apply, Circle.coe_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h, ← Measure.map_map (continuous_lin_const c).measurable (by fun_prop),
        map_mul_left_eq_self]
    have h := integral_abs_re_rpow hp (continuous_lin_const c).aemeasurable hint hrot
    have hs : ∀ z, |√2 * (lin c z).re| ^ p = 2 ^ (p / 2) * |(lin c z).re| ^ p := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
    simp_rw [hs]
    rw [integral_const_mul, h, ← hκ, mul_assoc]
  have h := (tendsto_integral_abs_re_rpow hp).div_const (2 ^ (p / 2) * κ)
  simp_rw [e, mul_div_cancel_left₀ _ h2.ne'] at h
  rwa [integral_abs_rpow_gaussianReal hp, ← hκ, mul_div_cancel_left₀ _ h2.ne'] at h

end HilbertPoints
