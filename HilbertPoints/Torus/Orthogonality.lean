/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Shapiro's characterization of orthogonality in `L^p`

Copied from `IdempotentHardy/Duality.lean` (MR4386412), same author.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

section Weight

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {f h : X → ℂ}

/-- The pointwise bound `| |a|^{r-2} a b̄ | ≤ (|a| + |b|)^r` for `r ≥ 1`. -/
private theorem norm_weight_mul_conj_le {r : ℝ} (hr : 1 ≤ r) (a b : ℂ) :
    ‖((‖a‖ ^ (r - 2) : ℝ) : ℂ) * a * conj b‖ ≤ (‖a‖ + ‖b‖) ^ r := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Real.rpow_nonneg (norm_nonneg b) r
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : ‖a‖ ^ (r - 2) * ‖a‖ = ‖a‖ ^ (r - 1) := by
    rw [← Real.rpow_add_one ha'.ne']
    ring_nf
  have h2 : (‖a‖ + ‖b‖) ^ r = (‖a‖ + ‖b‖) ^ (r - 1) * (‖a‖ + ‖b‖) := by
    rw [← Real.rpow_add_one (by positivity : ‖a‖ + ‖b‖ ≠ 0), sub_add_cancel]
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), h1, h2]
  refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
    (by linarith)) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)

/-- `(|f| + |h|)^p` is integrable for `f, h` in `L^p`, `1 ≤ p < ∞`. -/
private theorem integrable_norm_add_rpow (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p μ)
    (hh : MemLp h p μ) : Integrable (fun x ↦ (‖f x‖ + ‖h x‖) ^ p.toReal) μ := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have := (hf.norm.add hh.norm).integrable_norm_rpow h0 hpt
  refine this.congr (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]

/-- The real exponent of `1 ≤ p < ∞` is at least `1`. -/
private theorem one_le_toReal (hp : 1 ≤ p) (hpt : p ≠ ∞) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hpt hp

/-- `|f|^{p-2} f h̄` is integrable for `f, h` in `L^p`, `1 ≤ p < ∞`. -/
private theorem integrable_weight_mul_conj (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p μ)
    (hh : MemLp h p μ) :
    Integrable (fun x ↦ ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x)) μ := by
  refine (integrable_norm_add_rpow hp hpt hf hh).mono' ?_
    (.of_forall fun x ↦ norm_weight_mul_conj_le (one_le_toReal hp hpt) _ _)
  refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable ?_).mul hf.aestronglyMeasurable).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
  exact (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable

/-- Hölder's inequality in the form used in Shapiro's theorem. -/
private theorem integral_rpow_le_of_le_integral_mul {r : ℝ} (hr : 1 ≤ r) {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (haL : MemLp a (ENNReal.ofReal r) μ)
    (hbL : MemLp b (ENNReal.ofReal r) μ)
    (hle : ∫ x, a x ^ r ∂μ ≤ ∫ x, a x ^ (r - 1) * b x ∂μ) (hr1 : r ≠ 1) :
    ∫ x, a x ^ r ∂μ ≤ ∫ x, b x ^ r ∂μ := by
  have hr' : 1 < r := lt_of_le_of_ne hr hr1.symm
  set s := r.conjExponent
  have hrs : r.HolderConjugate s := Real.HolderConjugate.conjExponent hr'
  have hmul : (r - 1) * s = r := hrs.sub_one_mul_conj
  have haL' : MemLp (fun x ↦ a x ^ (r - 1)) (ENNReal.ofReal s) μ := by
    have := haL.norm_rpow_div (q := ENNReal.ofReal (r - 1))
      (Or.inr (by simpa using hr')) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith),
      show r / (r - 1) = s from rfl] at this
    simpa only [Real.norm_of_nonneg (ha _)] using this
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hrs.symm
    (.of_forall fun x ↦ Real.rpow_nonneg (ha x) _) (.of_forall hb) haL' hbL
  have e : ∀ x, (a x ^ (r - 1)) ^ s = a x ^ r := fun x ↦ by
    rw [← Real.rpow_mul (ha x), hmul]
  simp only [e] at hH
  set A := ∫ x, a x ^ r ∂μ
  set B := ∫ x, b x ^ r ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ Real.rpow_nonneg (ha x) _
  have hB0 : 0 ≤ B := integral_nonneg fun x ↦ Real.rpow_nonneg (hb x) _
  rcases hA0.eq_or_lt with h0 | h0
  · rwa [← h0]
  have h1 : A ^ (1 / s) * A ^ (1 / r) ≤ A ^ (1 / s) * B ^ (1 / r) := by
    rw [← Real.rpow_add h0, one_div, one_div, hrs.symm.inv_add_inv_eq_one, Real.rpow_one]
    simpa only [one_div] using hle.trans hH
  have h2 := le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos h0 _)
  exact (Real.rpow_le_rpow_iff hA0 hB0 (by positivity)).1 h2

/-- The sufficiency part of Shapiro's theorem. It needs no condition for `p = 1`. -/
private theorem eLpNorm_le_of_integral_weight_eq_zero (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p μ) (hh : MemLp h p μ)
    (h0 : ∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x) ∂μ = 0) :
    eLpNorm f p μ ≤ eLpNorm (f + h) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := one_le_toReal hp hpt
  have hg : MemLp (f + h) p μ := hf.add hh
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hpt, hg.eLpNorm_eq_integral_rpow_norm hp0 hpt]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun x ↦ by positivity) ?_ (by positivity))
  set r := p.toReal with hrdef
  have hI1 := integrable_weight_mul_conj hp hpt hf hf
  have hI2 := integrable_weight_mul_conj hp hpt hf hh
  have hI3 := integrable_weight_mul_conj hp hpt hf hg
  rw [← hrdef] at hI1 hI2 hI3
  have key : ∫ x, ((‖f x‖ ^ (r - 2) : ℝ) : ℂ) * f x * conj ((f + h) x) ∂μ =
      ((∫ x, ‖f x‖ ^ r ∂μ : ℝ) : ℂ) := by
    simp only [Pi.add_apply, map_add, mul_add]
    rw [integral_add hI1 hI2, h0, add_zero, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rcases eq_or_ne (f x) 0 with hx | hx
    · simp [hx, Real.zero_rpow (by linarith : r ≠ 0)]
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add (norm_pos_iff.2 hx)]
    norm_num
  have hbound : ∀ x, ‖((‖f x‖ ^ (r - 2) : ℝ) : ℂ) * f x * conj ((f + h) x)‖ ≤
      ‖f x‖ ^ (r - 1) * ‖(f + h) x‖ := fun x ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    rcases eq_or_ne (f x) 0 with hx | hx
    · simpa [hx] using Real.rpow_nonneg le_rfl (r - 1)
    rw [← Real.rpow_add_one (norm_pos_iff.2 hx).ne']
    ring_nf
    exact le_rfl
  have hint : Integrable (fun x ↦ ‖f x‖ ^ (r - 1) * ‖(f + h) x‖) μ := by
    refine (integrable_norm_add_rpow hp hpt hf hg).mono'
      ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable.mul
        hg.aestronglyMeasurable.norm)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← hrdef]
    calc ‖f x‖ ^ (r - 1) * ‖(f + h) x‖
        ≤ (‖f x‖ + ‖(f + h) x‖) ^ (r - 1) * (‖f x‖ + ‖(f + h) x‖) := by
          exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _)
            (le_add_of_nonneg_right (norm_nonneg _)) (by linarith))
            (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)
      _ = (‖f x‖ + ‖(f + h) x‖) ^ r := by
          rw [← Real.rpow_add_one' (by positivity) (by linarith), sub_add_cancel]
  have hle : ∫ x, ‖f x‖ ^ r ∂μ ≤ ∫ x, ‖f x‖ ^ (r - 1) * ‖(f + h) x‖ ∂μ := by
    have h1 := norm_integral_le_of_norm_le hint (.of_forall hbound)
    rw [key, Complex.norm_real] at h1
    exact (le_abs_self _).trans h1
  by_cases hr1 : r = 1
  · simpa [hr1] using hle
  have e : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hpt
  exact integral_rpow_le_of_le_integral_mul hr (fun x ↦ norm_nonneg _) (fun x ↦ norm_nonneg _)
    (e ▸ hf.norm) (e ▸ hg.norm) hle hr1

/-- The derivative of `t ↦ |a + t b|^r` at `0`. -/
private theorem hasDerivAt_norm_add_mul_rpow {r : ℝ} (hr : 1 ≤ r) (a b : ℂ) (h : r = 1 → a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖a + t * b‖ ^ r)
      (r * (((‖a‖ ^ (r - 2) : ℝ) : ℂ) * a * conj b).re) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const b).const_add a
  have hre : (((‖a‖ ^ (r - 2) : ℝ) : ℂ) * a * conj b).re =
      ‖a‖ ^ (r - 2) * inner ℝ a b := by
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.inner]
    congr 1
    simp [Complex.mul_re]
    ring
  rw [hre]
  rcases eq_or_ne a 0 with rfl | ha
  · have hr' : 1 < r := lt_of_le_of_ne hr fun e ↦ h e.symm rfl
    have h1 := (hasFDerivAt_norm_rpow (0 : ℂ) hr').comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
    simpa [Function.comp_def] using h1
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h2 := (hlin.norm_sq).rpow_const (p := r / 2) (Or.inl (by simpa using ha))
  have e : ∀ x : ℝ, 0 ≤ x → ∀ s : ℝ, (x ^ 2) ^ s = x ^ (2 * s) := fun x hx s ↦ by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Nat.cast_ofNat]
  have h3 : (fun t : ℝ ↦ ‖a + t * b‖ ^ r) = fun t : ℝ ↦ (‖a + t * b‖ ^ 2) ^ (r / 2) := by
    funext t
    rw [e _ (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  rw [h3]
  refine h2.congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [e _ ha'.le, show 2 * (r / 2 - 1) = r - 2 by ring]
  ring

/-- The function `x ↦ x^r`, `r ≥ 1`, is Lipschitz on `[0, M]` with constant `r M^{r-1}`. -/
private theorem abs_rpow_sub_rpow_le {r M x y : ℝ} (hr : 1 ≤ r) (hx : x ∈ Icc 0 M)
    (hy : y ∈ Icc 0 M) : |x ^ r - y ^ r| ≤ r * M ^ (r - 1) * |x - y| := by
  have := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ t ^ r) (f' := fun t ↦ r * t ^ (r - 1)) (C := r * M ^ (r - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun t ht ↦ by
      have := ht.1
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg this _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow this ht.2 (by linarith)) (by linarith))
    hy hx
  simpa only [Real.norm_eq_abs] using this

/-- The function `t ↦ |a + t b|^r`, `r ≥ 1`, is Lipschitz on `(-1, 1)`. -/
private theorem lipschitzOnWith_norm_add_mul_rpow {r : ℝ} (hr : 1 ≤ r) (a b : ℂ) :
    LipschitzOnWith (Real.nnabs (r * (‖a‖ + ‖b‖) ^ r)) (fun t : ℝ ↦ ‖a + t * b‖ ^ r)
      (Metric.ball 0 1) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set M := ‖a‖ + ‖b‖
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  have hmem : ∀ u ∈ Metric.ball (0 : ℝ) 1, ‖a + u * b‖ ∈ Icc 0 M := fun u hu ↦ by
    have hu' : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      exact (mem_ball_zero_iff.1 hu).le
    refine ⟨norm_nonneg _, (norm_add_le _ _).trans ?_⟩
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hu')
  have hM0 : 0 ≤ M := by positivity
  have h4 : |‖a + s * b‖ - ‖a + t * b‖| ≤ M * |s - t| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show a + s * b - (a + t * b) = ((s - t : ℝ) : ℂ) * b by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
    abs_of_nonneg (mul_nonneg hr0 (Real.rpow_nonneg hM0 _))]
  calc |‖a + s * b‖ ^ r - ‖a + t * b‖ ^ r|
      ≤ r * M ^ (r - 1) * |‖a + s * b‖ - ‖a + t * b‖| :=
        abs_rpow_sub_rpow_le hr (hmem s hs) (hmem t ht)
    _ ≤ r * M ^ (r - 1) * (M * |s - t|) := by gcongr
    _ = r * M ^ r * |s - t| := by
        rw [mul_assoc, ← mul_assoc (M ^ (r - 1)),
          ← Real.rpow_add_one' hM0 (by linarith), sub_add_cancel, ← mul_assoc]

/-- The necessity part of Shapiro's theorem, for the real part. -/
private theorem re_integral_weight_eq_zero (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p μ)
    (h1 : p = 1 → ∀ᵐ x ∂μ, f x ≠ 0) (hh : MemLp h p μ)
    (hmin : ∀ t : ℝ, eLpNorm f p μ ≤ eLpNorm (fun x ↦ f x + t * h x) p μ) :
    (∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x) ∂μ).re = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := one_le_toReal hp hpt
  have hrpos : 0 < p.toReal := zero_lt_one.trans_le hr
  have hg : ∀ t : ℝ, MemLp (fun x ↦ f x + t * h x) p μ := fun t ↦ hf.add (hh.const_mul _)
  set N : ℝ → ℝ := fun t ↦ ∫ x, ‖f x + t * h x‖ ^ p.toReal ∂μ
  have hN0 : ∀ t, N 0 ≤ N t := fun t ↦ by
    have h2 := hmin t
    have e0 : f = fun x ↦ f x + (0 : ℝ) * h x := by simp
    rw [congrArg (eLpNorm · p μ) e0, (hg 0).eLpNorm_eq_integral_rpow_norm hp0 hpt,
      (hg t).eLpNorm_eq_integral_rpow_norm hp0 hpt,
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      Real.rpow_le_rpow_iff (integral_nonneg fun x ↦ by positivity)
        (integral_nonneg fun x ↦ by positivity) (by positivity)] at h2
    exact h2
  have hI := integrable_weight_mul_conj hp hpt hf hh
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ ‖f x + t * h x‖ ^ p.toReal) μ :=
    fun t ↦ ((hg t).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hD := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) x ↦ ‖f x + t * h x‖ ^ p.toReal) (s := Metric.ball 0 1)
    (bound := fun x ↦ p.toReal * (‖f x‖ + ‖h x‖) ^ p.toReal)
    (F' := fun x ↦ p.toReal * (((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x)).re)
    (Metric.ball_mem_nhds _ one_pos) (.of_forall hmeas)
    (by simpa using hf.integrable_norm_rpow hp0 hpt)
    ((Complex.continuous_re.comp_aestronglyMeasurable hI.1).const_mul _)
    (.of_forall fun x ↦ ?_) ((integrable_norm_add_rpow hp hpt hf hh).const_mul _) ?_
  · have hmin' : IsLocalMin N 0 := .of_forall hN0
    have h0 := hmin'.hasDerivAt_eq_zero hD.2
    rw [integral_const_mul] at h0
    have h3 := (mul_eq_zero.1 h0).resolve_left hrpos.ne'
    exact (integral_re hI).symm.trans h3
  · exact lipschitzOnWith_norm_add_mul_rpow hr _ _
  · have h5 : ∀ᵐ x ∂μ, p.toReal = 1 → f x ≠ 0 := by
      by_cases hp1 : p = 1
      · exact (h1 hp1).mono fun x hx _ ↦ hx
      · refine .of_forall fun x e ↦ absurd ?_ hp1
        rw [← ENNReal.ofReal_toReal hpt, e, ENNReal.ofReal_one]
    exact h5.mono fun x hx ↦ hasDerivAt_norm_add_mul_rpow hr _ _ hx

end Weight

/-- Shapiro's characterization of orthogonality, for a subspace `Y` of `L^p`, `1 ≤ p < ∞`: `f` is
orthogonal to `Y`, that is `‖f‖_p ≤ ‖f + h‖_p` for `h ∈ Y`, if and only if
`∫ |f|^{p-2} f h̄ = 0` for `h ∈ Y`. If `p = 1` it is assumed that `f ≠ 0` a.e. -/
theorem shapiro {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) {f : X → ℂ} (hf : MemLp f p μ) (h1 : p = 1 → ∀ᵐ x ∂μ, f x ≠ 0)
    (Y : Submodule ℂ (X → ℂ)) (hY : ∀ h ∈ Y, MemLp h p μ) :
    (∀ h ∈ Y, eLpNorm f p μ ≤ eLpNorm (f + h) p μ) ↔
      ∀ h ∈ Y, ∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x) ∂μ = 0 := by
  refine ⟨fun H h hh ↦ ?_, fun H h hh ↦
    eLpNorm_le_of_integral_weight_eq_zero hp hpt hf (hY h hh) (H h hh)⟩
  have key : ∀ k ∈ Y, (∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (k x) ∂μ).re = 0 :=
    fun k hk ↦ re_integral_weight_eq_zero hp hpt hf h1 (hY k hk)
      fun t ↦ H ((t : ℂ) • k) (Y.smul_mem _ hk)
  refine Complex.ext (key h hh) ?_
  have h2 := key (Complex.I • h) (Y.smul_mem _ hh)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I,
    mul_left_comm _ (-Complex.I)] at h2
  rw [integral_const_mul] at h2
  simpa using h2

end HilbertPoints
