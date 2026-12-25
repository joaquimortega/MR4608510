/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.EvenPowers
public import HilbertPoints.DiscMeans
public import HilbertPoints.Torus.Nonvanishing
import HilbertPoints.Torus.Sufficiency

/-!
# The projection of `|φ|^{p-2} φ` for `1`-homogeneous polynomials

Theorem 1.2: first for even `p`, then by polynomial approximation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The frequencies of `∑ c_j z_j`, as a finitely supported function. -/
@[expose] def linPoly (c : ι → ℂ) : (ι →₀ ℤ) →₀ ℂ :=
  ∑ j, Finsupp.single (Finsupp.single j 1) (c j)

/-- `∑ c_j z_j` as a trigonometric polynomial. -/
theorem lin_eq_trigPoly (c : ι → ℂ) : lin c = trigPoly (linPoly c) := by
  funext z
  simp [linPoly, trigPoly_sum, trigPoly_single, mono_single, lin, linForm]

/-- The Fourier coefficients of `∑ c_j z_j`. -/
private theorem coeff_lin (c : ι → ℂ) (α : ι →₀ ℤ) [DecidableEq (ι →₀ ℤ)] :
    coeff (lin c) α = ∑ j, if Finsupp.single j 1 = α then c j else 0 := by
  rw [lin_eq_trigPoly, coeff_trigPoly, linPoly, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]

/-- The frequencies `e_j` of `∑ c_j z_j` are in the cone. -/
private theorem isAnalytic_linPoly (c : ι → ℂ) : IsAnalytic (linPoly c) := by
  classical
  intro α hα
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hα)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  intro i
  rw [Finsupp.single_apply]
  split <;> norm_num

/-- `φ(z) = ∑ c_j z_j` is in all the Hardy spaces. -/
theorem memHardy_lin (c : ι → ℂ) (p : ℝ≥0∞) : MemHardy p (lin c) := by
  rw [lin_eq_trigPoly]
  exact memHardy_trigPoly (isAnalytic_linPoly c) p

/-- The Fourier coefficient of `φ(z) = ∑ c_j z_j` at `e_j`. -/
theorem coeff_lin_single (c : ι → ℂ) (j : ι) : coeff (lin c) (Finsupp.single j 1) = c j := by
  classical
  rw [coeff_lin, Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    exact ite_eq_right fun h ↦ hi (Finsupp.single_left_injective one_ne_zero h)
  · simp

/-- `φ(z) = ∑ c_j z_j` is trivial only if all the coefficients are zero. -/
theorem lin_ae_eq_zero_iff {c : ι → ℂ} : lin c =ᵐ[haarT ι] 0 ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · rw [← coeff_lin_single c j, coeff_congr h]
    simp [coeff]
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    simp [h, lin, linForm]

/-- `φ(z) = ∑ c_j z_j` vanishes only on a null set, if `c ≠ 0`. -/
theorem ae_lin_ne_zero {c : ι → ℂ} (hc : c ≠ 0) : ∀ᵐ z ∂haarT ι, lin c z ≠ 0 :=
  (memHardy_lin c 1).ae_ne_zero fun h ↦ hc (lin_ae_eq_zero_iff.1 h)

/-- `|φ|^{p-2} φ` is bounded for `p ≥ 1`, `φ(z) = ∑ c_j z_j`. -/
theorem norm_dualFun_lin_le (hp : 1 ≤ p) (c : ι → ℂ) (z : ι → Circle) :
    ‖dualFun p (lin c) z‖ ≤ (∑ j, ‖c j‖) ^ (p - 1) := by
  have hC : ‖lin c z‖ ≤ ∑ j, ‖c j‖ := norm_lin_le c z
  rw [dualFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases eq_or_ne ‖lin c z‖ 0 with h | h
  · rw [h, mul_zero]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _
  · calc ‖lin c z‖ ^ (p - 2) * ‖lin c z‖ = ‖lin c z‖ ^ (p - 1) := by
          rw [← Real.rpow_add_one h]; ring_nf
      _ ≤ (∑ j, ‖c j‖) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hC (by linarith)

/-- The Riesz projection of a `1`-homogeneous integrable function is a `1`-homogeneous
polynomial. -/
theorem isRieszProj_of_homogeneous {ψ : (ι → Circle) → ℂ} (hψ : Integrable ψ (haarT ι))
    (h : ∀ (w : Circle) (z : ι → Circle), ψ (fun i ↦ w * z i) = w * ψ z) :
    IsRieszProj ψ (lin fun j ↦ coeff ψ (Finsupp.single j 1)) := by
  classical
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
    ⟨Measure.haarMeasure_self⟩
  have hsum : coeff ψ = {α : ι →₀ ℤ | ∑ i, α i = 1}.indicator (coeff ψ) := by
    have h2 := example_2_2 hψ 1
    have h3 : (fun z : ι → Circle ↦ ∫ w : Circle, ψ (fun i ↦ z i * w) * (w : ℂ) ^ (-1 : ℤ)
        ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) = ψ := by
      funext z
      have : ∀ w : Circle, ψ (fun i ↦ z i * w) * (w : ℂ) ^ (-1 : ℤ) = ψ z := fun w ↦ by
        have : (fun i ↦ z i * w) = fun i ↦ w * z i := funext fun i ↦ mul_comm _ _
        rw [this, h, zpow_neg_one, mul_comm, inv_mul_cancel_left₀ (Circle.coe_ne_zero w)]
      simp_rw [this]
      simp
    rwa [h3] at h2
  refine ⟨hψ, (memHardy_lin _ 1).memLp.integrable le_rfl, funext fun α ↦ ?_⟩
  rw [coeff_lin]
  by_cases hα : ∃ j, Finsupp.single j 1 = α
  · obtain ⟨j, rfl⟩ := hα
    have hmem : Finsupp.single j (1 : ℤ) ∈ cone ι := fun i ↦ by
      rw [Finsupp.single_apply]; split <;> norm_num
    rw [Set.indicator_of_mem hmem, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      exact ite_eq_right fun h ↦ hi (Finsupp.single_left_injective one_ne_zero h)
    · simp
  · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hα ⟨j, h⟩]
    symm
    refine Set.indicator_apply_eq_zero.2 fun hc ↦ ?_
    rw [hsum]
    refine Set.indicator_of_notMem (fun h1 : ∑ i, α i = 1 ↦ hα ?_) _
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
    have hj1 : 1 ≤ α j := lt_of_le_of_ne (hc j) (Ne.symm hj)
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ α i) (Finset.mem_univ j)
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, α i := Finset.sum_nonneg fun i _ ↦ hc i
    have hrest : ∑ i ∈ Finset.univ.erase j, α i = 0 := by omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hc i).1 hrest
    refine ⟨j, Finsupp.ext fun i ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hij, h0 i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)]

/-- `|φ|^{p-2} φ` is measurable for `φ(z) = ∑ c_j z_j`. -/
theorem measurable_dualFun_lin (p : ℝ) (c : ι → ℂ) :
    Measurable (dualFun p (lin c)) := by
  have hl := (continuous_lin c).measurable
  exact (Complex.measurable_ofReal.comp (hl.norm.pow_const _)).mul hl

/-- `P(|φ|^{p-2} φ)` is the `1`-homogeneous polynomial with coefficients `rieszCoeff p c`, for
`φ(z) = ∑ c_j z_j`. -/
theorem isRieszProj_lin (hp : 1 ≤ p) (c : ι → ℂ) :
    IsRieszProj (dualFun p (lin c)) (lin (rieszCoeff p c)) := by
  have hint : Integrable (dualFun p (lin c)) (haarT ι) :=
    Integrable.of_bound (measurable_dualFun_lin p c).aestronglyMeasurable _
      (Filter.Eventually.of_forall (norm_dualFun_lin_le hp c))
  refine isRieszProj_of_homogeneous hint fun w z ↦ ?_
  have h : lin c (fun i ↦ w * z i) = w * lin c z := by
    simp only [lin, linForm, Circle.coe_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [dualFun, h, norm_mul, Circle.norm_coe, one_mul]
  ring

/-! ### The formula (3.7) -/

/-- `φ_j(z, r)` is continuous in `(r, z)`. -/
private theorem continuous_linAt_prod [DecidableEq ι] (c : ι → ℂ) (j : ι) :
    Continuous fun x : ℝ × (ι → Circle) ↦ linAt c j x.1 x.2 := by
  have h : ∀ i, Continuous fun x : ℝ × (ι → Circle) ↦ (x.2 i : ℂ) := fun i ↦
    continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [Function.update_self]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul (h i)
  · simp only [Function.update_of_ne hij]
    exact h i

/-- `|φ_j(z, r)|² ∈ [0, (∑ |c_i|)²]` for `0 ≤ r ≤ 1`. -/
private theorem sq_norm_linAt_mem_Icc [DecidableEq ι] (c : ι → ℂ) (j : ι) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (z : ι → Circle) :
    ‖linAt c j r z‖ ^ 2 ∈ Icc 0 ((∑ i, ‖c i‖) ^ 2) := by
  refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  rw [linAt_eq_lin]
  refine (norm_lin_le _ z).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases eq_or_ne i j with rfl | hij
  · rw [Function.update_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · rw [Function.update_of_ne hij]

/-- The right-hand side of (3.7) without the factor `c_j`, for the function `g = D f`. -/
private def radialIntegral [DecidableEq ι] (c : ι → ℂ) (j : ι) (g : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, (∫ z, g (‖linAt c j r z‖ ^ 2) ∂haarT ι) * (2 * r)

/-- `g(|φ_j(z, r)|²)` is continuous in `z`. -/
private theorem continuous_comp_sq_norm_linAt [DecidableEq ι] (c : ι → ℂ) (j : ι) {g : ℝ → ℝ}
    (hg : Continuous g) (r : ℝ) : Continuous fun z ↦ g (‖linAt c j r z‖ ^ 2) :=
  hg.comp (((continuous_linAt_prod c j).comp (Continuous.prodMk_right r)).norm.pow 2)

/-- The integrand of `radialIntegral` is integrable in `r`. -/
private theorem intervalIntegrable_radialIntegral [DecidableEq ι] (c : ι → ℂ) (j : ι) {g : ℝ → ℝ}
    (hg : Continuous g) : IntervalIntegrable
      (fun r ↦ (∫ z, g (‖linAt c j r z‖ ^ 2) ∂haarT ι) * (2 * r)) volume 0 1 := by
  have hu : Continuous (Function.uncurry fun (r : ℝ) (z : ι → Circle) ↦
      g (‖linAt c j r z‖ ^ 2)) :=
    hg.comp ((continuous_linAt_prod c j).norm.pow 2)
  have h : Continuous fun r ↦ ∫ z in univ, g (‖linAt c j r z‖ ^ 2) ∂haarT ι :=
    continuous_parametric_integral_of_continuous hu isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact (h.mul (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `radialIntegral` is additive on continuous functions. -/
private theorem radialIntegral_add [DecidableEq ι] (c : ι → ℂ) (j : ι) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    radialIntegral c j (fun x ↦ g x + h x) = radialIntegral c j g + radialIntegral c j h := by
  unfold radialIntegral
  rw [← intervalIntegral.integral_add (intervalIntegrable_radialIntegral c j hg)
    (intervalIntegrable_radialIntegral c j hh)]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only
  rw [integral_add (integrable_of_continuous_haarT (continuous_comp_sq_norm_linAt c j hg r))
    (integrable_of_continuous_haarT (continuous_comp_sq_norm_linAt c j hh r)), add_mul]

/-- If `|g - h| ≤ δ` on `[0, (∑ |c_i|)²]`, then the values of `radialIntegral` at `g` and `h` differ
by at most `2 δ`. -/
private theorem abs_radialIntegral_sub_le [DecidableEq ι] (c : ι → ℂ) (j : ι) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgh : ∀ x ∈ Icc 0 ((∑ i, ‖c i‖) ^ 2), |g x - h x| ≤ δ) :
    |radialIntegral c j g - radialIntegral c j h| ≤ δ * 2 := by
  unfold radialIntegral
  rw [← intervalIntegral.integral_sub (intervalIntegrable_radialIntegral c j hg)
    (intervalIntegrable_radialIntegral c j hh), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ * 2) fun r hr ↦ ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
  rw [← sub_mul, ← integral_sub
    (integrable_of_continuous_haarT (continuous_comp_sq_norm_linAt c j hg r))
    (integrable_of_continuous_haarT (continuous_comp_sq_norm_linAt c j hh r)), norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hδ
  · refine (norm_integral_le_of_norm_le_const (C := δ) (Filter.Eventually.of_forall fun z ↦
      ?_)).trans (by simp)
    exact hgh _ (sq_norm_linAt_mem_Icc c j hr' z)
  · rw [Real.norm_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]

/-- The left-hand side of (3.7). -/
private def lhsCoeff (c : ι → ℂ) (j : ι) (g : ℝ → ℝ) : ℂ :=
  coeff (fun z ↦ (g (‖lin c z‖ ^ 2) : ℂ) * lin c z) (Finsupp.single j 1)

/-- The integrand of `lhsCoeff` is continuous. -/
private theorem continuous_lhsCoeff_integrand (c : ι → ℂ) (j : ι) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun z : ι → Circle ↦
      (g (‖lin c z‖ ^ 2) : ℂ) * lin c z * conj (mono (Finsupp.single j 1) z) :=
  ((Complex.continuous_ofReal.comp (hg.comp ((continuous_lin c).norm.pow 2))).mul
    (continuous_lin c)).mul (Complex.continuous_conj.comp (continuous_mono _))

/-- `lhsCoeff` is additive on continuous functions. -/
private theorem lhsCoeff_add (c : ι → ℂ) (j : ι) {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h) :
    lhsCoeff c j (fun x ↦ g x + h x) = lhsCoeff c j g + lhsCoeff c j h := by
  unfold lhsCoeff coeff
  rw [← integral_add (integrable_of_continuous_haarT (continuous_lhsCoeff_integrand c j hg))
    (integrable_of_continuous_haarT (continuous_lhsCoeff_integrand c j hh))]
  simp only [Complex.ofReal_add, add_mul]

/-- If `|g - h| ≤ δ` on `[0, (∑ |c_i|)²]`, then the values of `lhsCoeff` at `g` and `h` differ by at
most `δ ∑ |c_i|`. -/
private theorem norm_lhsCoeff_sub_le (c : ι → ℂ) (j : ι) {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgh : ∀ x ∈ Icc 0 ((∑ i, ‖c i‖) ^ 2), |g x - h x| ≤ δ) :
    ‖lhsCoeff c j g - lhsCoeff c j h‖ ≤ δ * ∑ i, ‖c i‖ := by
  unfold lhsCoeff coeff
  rw [← integral_sub (integrable_of_continuous_haarT (continuous_lhsCoeff_integrand c j hg))
    (integrable_of_continuous_haarT (continuous_lhsCoeff_integrand c j hh))]
  refine (norm_integral_le_of_norm_le_const (C := δ * ∑ i, ‖c i‖)
    (Filter.Eventually.of_forall fun z ↦ ?_)).trans (by simp)
  rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, RCLike.norm_conj,
    norm_mono, mul_one, Complex.norm_real]
  refine mul_le_mul (hgh _ ⟨sq_nonneg _, ?_⟩) (norm_lin_le c z) (norm_nonneg _) hδ
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_lin_le c z) 2

/-- (3.7) for `f(x) = a x^n`, from (3.6). -/
private theorem lhsCoeff_monomial [DecidableEq ι] (c : ι → ℂ) (j : ι) (n : ℕ) (a : ℝ) :
    lhsCoeff c j (fun x ↦ a * x ^ n) =
      c j * (radialIntegral c j (fun x ↦ a * (n + 1) * x ^ n) : ℝ) := by
  have hl : lhsCoeff c j (fun x ↦ a * x ^ n) =
      a * coeff (fun z ↦ (‖lin c z‖ ^ (2 * n) : ℝ) * lin c z) (Finsupp.single j 1) := by
    unfold lhsCoeff coeff
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [← pow_mul, Complex.ofReal_mul]
    ring
  have hr : radialIntegral c j (fun x ↦ a * (n + 1) * x ^ n) =
      a * (n + 1) * radialMean (2 * n) c j := by
    unfold radialIntegral radialMean
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have h2 : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    simp only [h2, Real.rpow_natCast, integral_const_mul, ← pow_mul]
    ring
  rw [hl, hr, eq_3_6]
  push_cast
  ring

/-- (3.7) for polynomials. -/
private theorem lhsCoeff_polynomial [DecidableEq ι] (c : ι → ℂ) (j : ι) (Q : Polynomial ℝ) :
    lhsCoeff c j (fun x ↦ Q.eval x) =
      c j * (radialIntegral c j (fun x ↦ Q.eval x + x * Q.derivative.eval x) : ℝ) := by
  have hD : ∀ Q : Polynomial ℝ, Continuous fun x ↦ Q.eval x + x * Q.derivative.eval x :=
    fun Q ↦ Q.continuous.add (continuous_id.mul Q.derivative.continuous)
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    have h1 : (fun x ↦ (P + R).eval x) = fun x ↦ P.eval x + R.eval x := by
      funext x; rw [Polynomial.eval_add]
    have h2 : (fun x ↦ (P + R).eval x + x * (P + R).derivative.eval x) = fun x ↦
        (P.eval x + x * P.derivative.eval x) + (R.eval x + x * R.derivative.eval x) := by
      funext x
      simp only [Polynomial.derivative_add, Polynomial.eval_add]
      ring
    rw [h1, h2, lhsCoeff_add c j P.continuous R.continuous,
      radialIntegral_add c j (hD P) (hD R), hP, hR]
    push_cast
    ring
  | monomial n a =>
    have h2 : (fun x ↦ (Polynomial.monomial n a).eval x +
        x * (Polynomial.monomial n a).derivative.eval x) = fun x ↦ a * (n + 1) * x ^ n := by
      funext x
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [h2]
    simp only [Polynomial.eval_monomial]
    exact lhsCoeff_monomial c j n a

/-- A polynomial has a primitive with a given value at `0`. -/
private theorem exists_derivative_eq_eval_zero_eq (q : Polynomial ℝ) (a : ℝ) :
    ∃ Q : Polynomial ℝ, Q.derivative = q ∧ Q.eval 0 = a := by
  have h : ∃ Q : Polynomial ℝ, Q.derivative = q := by
    induction q using Polynomial.induction_on' with
    | add P R hP hR =>
      obtain ⟨A, hA⟩ := hP
      obtain ⟨B, hB⟩ := hR
      exact ⟨A + B, by rw [Polynomial.derivative_add, hA, hB]⟩
    | monomial n b =>
      refine ⟨Polynomial.monomial (n + 1) (b / (n + 1)), ?_⟩
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Nat.cast_add_one,
        div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q + Polynomial.C (a - Q.eval 0), ?_, ?_⟩
  · rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, hQ]
  · rw [Polynomial.eval_add, Polynomial.eval_C, add_sub_cancel]

/-- (3.7) for functions that are continuous on `ℝ`, with the derivative on `[0, C]`. -/
private theorem lhsCoeff_of_hasDerivWithinAt [DecidableEq ι] (c : ι → ℂ) (j : ι) {f f' : ℝ → ℝ}
    (hfc : Continuous f) (hf'c : Continuous f')
    (hf : ∀ x ∈ Icc 0 ((∑ i, ‖c i‖) ^ 2),
      HasDerivWithinAt f (f' x) (Icc 0 ((∑ i, ‖c i‖) ^ 2)) x) :
    lhsCoeff c j f = c j * (radialIntegral c j (fun x ↦ f x + x * f' x) : ℝ) := by
  set S := ∑ i, ‖c i‖ with hS
  have : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h0 : (0 : ℝ) ∈ Icc 0 (S ^ 2) := left_mem_Icc.2 (sq_nonneg _)
  set K := S ^ 2 * S + ‖c j‖ * (2 * S ^ 2 * 2)
  have key : ∀ ε > 0, ‖lhsCoeff c j f -
      c j * (radialIntegral c j (fun x ↦ f x + x * f' x) : ℝ)‖ ≤ ε * K := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 (S ^ 2) f' hf'c.continuousOn ε hε
    obtain ⟨Q, hQ, hQ0⟩ := exists_derivative_eq_eval_zero_eq q (f 0)
    have hfQ : ∀ x ∈ Icc 0 (S ^ 2), |f x - Q.eval x| ≤ ε * S ^ 2 := by
      intro x hx
      have := (convex_Icc (0 : ℝ) (S ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ f x - Q.eval x) (f' := fun x ↦ f' x - q.eval x) (C := ε)
        (fun y hy ↦ (hf y hy).sub (hQ ▸ (Q.hasDerivAt y).hasDerivWithinAt))
        (fun y hy ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact (hq y hy).le) h0 hx
      simp only [hQ0, sub_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] at this
      exact this.trans (mul_le_mul_of_nonneg_left hx.2 hε.le)
    have hDQ : ∀ x ∈ Icc 0 (S ^ 2), |(f x + x * f' x) - (Q.eval x + x * Q.derivative.eval x)|
        ≤ 2 * ε * S ^ 2 := by
      intro x hx
      have h1 : |x * (f' x - q.eval x)| ≤ S ^ 2 * ε := by
        rw [abs_mul, abs_of_nonneg hx.1, abs_sub_comm]
        exact mul_le_mul hx.2 (hq x hx).le (abs_nonneg _) (sq_nonneg _)
      rw [hQ, show f x + x * f' x - (Q.eval x + x * q.eval x) =
        (f x - Q.eval x) + x * (f' x - q.eval x) by ring]
      exact (abs_add_le _ _).trans (by linarith [hfQ x hx])
    have hL := norm_lhsCoeff_sub_le c j hfc Q.continuous (mul_nonneg hε.le (sq_nonneg _)) hfQ
    have hR := abs_radialIntegral_sub_le c j (g := fun x ↦ f x + x * f' x)
      (h := fun x ↦ Q.eval x + x * Q.derivative.eval x) (hfc.add (continuous_id.mul hf'c))
      (Q.continuous.add (continuous_id.mul Q.derivative.continuous))
      (mul_nonneg (mul_nonneg zero_le_two hε.le) (sq_nonneg _)) hDQ
    rw [lhsCoeff_polynomial] at hL
    rw [abs_sub_comm] at hR
    refine (norm_sub_le_norm_sub_add_norm_sub _ (c j * (radialIntegral c j
      (fun x ↦ Q.eval x + x * Q.derivative.eval x) : ℝ)) _).trans ?_
    rw [← mul_sub, norm_mul (c j), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add hL (mul_le_mul_of_nonneg_left hR (norm_nonneg _))).trans_eq ?_
    simp only [K, ← hS]
    ring
  refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
  have : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine (key (ε / (K + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The formula (3.7), for `f` of class `C¹` on `[0, C]`, `C = (∑ |c_j|)²`, with
`D f(x) = (x f(x))'`: the coefficient of `z_j` in `f(|φ|²) φ`, for `φ(z) = ∑ c_j z_j`. -/
theorem eq_3_7 [DecidableEq ι] (c : ι → ℂ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 ((∑ j, ‖c j‖) ^ 2), HasDerivWithinAt f (f' x) (Icc 0 ((∑ j, ‖c j‖) ^ 2)) x)
    (hf' : ContinuousOn f' (Icc 0 ((∑ j, ‖c j‖) ^ 2))) (j : ι) :
    coeff (fun z ↦ (f (‖lin c z‖ ^ 2) : ℂ) * lin c z) (Finsupp.single j 1) =
      c j * ((∫ r in (0 : ℝ)..1,
        (∫ z, (f (‖linAt c j r z‖ ^ 2) + ‖linAt c j r z‖ ^ 2 * f' (‖linAt c j r z‖ ^ 2)) ∂haarT ι)
          * (2 * r) : ℝ) : ℂ) := by
  set C := (∑ j, ‖c j‖) ^ 2
  have h0 : (0 : ℝ) ≤ C := sq_nonneg _
  have hfc : ContinuousOn f (Icc 0 C) := fun x hx ↦ (hf x hx).continuousWithinAt
  set F : ℝ → ℝ := fun x ↦ f (projIcc 0 C h0 x) with hF
  set F' : ℝ → ℝ := fun x ↦ f' (projIcc 0 C h0 x) with hF'
  have hproj : ∀ x ∈ Icc 0 C, ((projIcc 0 C h0 x : Icc 0 C) : ℝ) = x := fun x hx ↦ by
    rw [projIcc_of_mem h0 hx]
  have hFf : ∀ x ∈ Icc 0 C, F x = f x := fun x hx ↦ by simp only [hF, hproj x hx]
  have hF'f : ∀ x ∈ Icc 0 C, F' x = f' x := fun x hx ↦ by simp only [hF', hproj x hx]
  have hFc : Continuous F := hfc.domRestrict.comp continuous_projIcc
  have hF'c : Continuous F' := hf'.domRestrict.comp continuous_projIcc
  have h := lhsCoeff_of_hasDerivWithinAt c j hFc hF'c fun x hx ↦ by
    rw [hF'f x hx]
    exact (hf x hx).congr hFf (hFf x hx)
  have hlin : ∀ z, ‖lin c z‖ ^ 2 ∈ Icc 0 C := fun z ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (norm_lin_le c z) 2⟩
  have hl : lhsCoeff c j F =
      coeff (fun z ↦ (f (‖lin c z‖ ^ 2) : ℂ) * lin c z) (Finsupp.single j 1) := by
    unfold lhsCoeff
    simp only [hFf _ (hlin _)]
  rw [← hl, h]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le zero_le_one] at hr
  simp only [hFf _ (sq_norm_linAt_mem_Icc c j hr _), hF'f _ (sq_norm_linAt_mem_Icc c j hr _)]

/-- If `c_j = 0`, the function `|φ|^{p-2} φ` does not depend on `z_j`, and its coefficient at `z_j`
is `0`. -/
theorem rieszCoeff_eq_zero (p : ℝ) {c : ι → ℂ} {j : ι} (hj : c j = 0) : rieszCoeff p c j = 0 := by
  classical
  set ζ : ι → Circle := Pi.mulSingle j (Circle.exp Real.pi) with hζ
  have hlin : ∀ z, lin c (ζ * z) = lin c z := fun z ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [hj]
    · simp [hζ, hij]
  have hmono : ∀ z : ι → Circle,
      mono (Finsupp.single j 1) (ζ * z) = -mono (Finsupp.single j 1) z := fun z ↦ by
    simp [mono_single, hζ, Circle.coe_exp, Complex.exp_pi_mul_I]
  have h := integral_mul_left_eq_self (μ := haarT ι)
    (fun z ↦ dualFun p (lin c) z * conj (mono (Finsupp.single j 1) z)) ζ
  have hdual : ∀ z, dualFun p (lin c) (ζ * z) = dualFun p (lin c) z := fun z ↦ by
    simp only [dualFun, hlin]
  simp only [hdual, hmono, map_neg, mul_neg, integral_neg] at h
  exact neg_eq_self.1 h

/-! ### The approximation `f(x) = (δ + x)^s` -/

/-- The derivative of `(δ + x)^s` for `x ≥ 0`, `δ > 0`. -/
private theorem hasDerivWithinAt_const_add_rpow {δ x s : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (I : Set ℝ) :
    HasDerivWithinAt (fun x ↦ (δ + x) ^ s) (s * (δ + x) ^ (s - 1)) I x := by
  have h := ((hasDerivAt_id x).const_add δ).rpow_const (p := s)
    (Or.inl (add_pos_of_pos_of_nonneg hδ hx).ne')
  simp only [id, one_mul] at h
  exact h.hasDerivWithinAt

/-- `(δ + t²)^s t ≤ max((1 + S²)^s S, S^{2s+1})` for `0 < δ ≤ 1`, `s ≥ -1/2`, `0 ≤ t ≤ S`. -/
private theorem rpow_add_sq_mul_le {δ s S t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : -(1 / 2) ≤ s)
    (ht : 0 ≤ t) (htS : t ≤ S) :
    (δ + t ^ 2) ^ s * t ≤ max ((1 + S ^ 2) ^ s * S) (S ^ (2 * s + 1)) := by
  have hS : 0 ≤ S := ht.trans htS
  rcases le_or_gt 0 s with h | h
  · refine le_max_of_le_left (mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ h) htS ht
      (by positivity))
    exact add_le_add hδ1 (pow_le_pow_left₀ ht htS 2)
  · refine le_max_of_le_right ?_
    rcases ht.eq_or_lt with rfl | ht0
    · rw [mul_zero]; exact Real.rpow_nonneg hS _
    have h1 : (δ + t ^ 2) ^ s ≤ (t ^ 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h.le
    refine (mul_le_mul_of_nonneg_right h1 ht).trans ?_
    rw [← Real.rpow_natCast_mul ht, ← Real.rpow_add_one ht0.ne', Nat.cast_ofNat]
    exact Real.rpow_le_rpow ht htS (by linarith)

/-- For `f(x) = (δ + x)^s`, `0 < δ ≤ 1`, `s ≥ -1/2` and `0 < x ≤ C`: `|D f(x)| ≤ (1 + s)(1 + C)^s`
if `s ≥ 0`, and `|D f(x)| ≤ x^s` if `s < 0`. -/
private theorem abs_rpow_add_deriv_le {δ s C x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : -(1 / 2) ≤ s) (hx : 0 < x) (hxC : x ≤ C) :
    |(δ + x) ^ s + x * (s * (δ + x) ^ (s - 1))| ≤
      if 0 ≤ s then (1 + s) * (1 + C) ^ s else x ^ s := by
  have hd : 0 < δ + x := add_pos hδ hx
  have hA : 0 ≤ (δ + x) ^ s := Real.rpow_nonneg hd.le _
  set t := x / (δ + x) with ht
  have ht0 : 0 ≤ t := div_nonneg hx.le hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have heq : (δ + x) ^ s + x * (s * (δ + x) ^ (s - 1)) = (δ + x) ^ s * (1 + s * t) := by
    rw [Real.rpow_sub_one hd.ne', ht]; ring
  have h1 : 0 ≤ 1 + s * t := by nlinarith
  rw [heq, abs_of_nonneg (mul_nonneg hA h1)]
  split_ifs with h
  · rw [mul_comm (1 + s)]
    exact mul_le_mul (Real.rpow_le_rpow hd.le (by linarith) h) (by nlinarith) h1
      (Real.rpow_nonneg (by linarith) _)
  · have h2 : (δ + x) ^ s ≤ x ^ s := Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
    refine (mul_le_of_le_one_right hA ?_).trans h2
    nlinarith

/-- `D f(x) → (1 + s) x^s` as `δ → 0`, for `f(x) = (δ + x)^s` and `x > 0`. -/
private theorem tendsto_rpow_add_deriv {x s : ℝ} (hx : 0 < x) :
    Tendsto (fun δ : ℝ ↦ (δ + x) ^ s + x * (s * (δ + x) ^ (s - 1))) (𝓝 0)
      (𝓝 ((1 + s) * x ^ s)) := by
  have h : ∀ e : ℝ, Tendsto (fun δ : ℝ ↦ (δ + x) ^ e) (𝓝 0) (𝓝 (x ^ e)) := fun e ↦ by
    have : Tendsto (fun δ : ℝ ↦ δ + x) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_id.add continuous_const).tendsto (0 : ℝ) (f := fun δ ↦ δ + x)
    exact this.rpow_const (Or.inl hx.ne')
  have h2 := (h s).add ((tendsto_const_nhds (x := x)).mul
    ((tendsto_const_nhds (x := s)).mul (h (s - 1))))
  have h3 : x ^ s + x * (s * x ^ (s - 1)) = (1 + s) * x ^ s := by
    rw [Real.rpow_sub_one hx.ne']; field_simp
  rwa [h3] at h2

/-- The left-hand side of (3.7) for `f(x) = (δ + x)^{p/2-1}` tends to the coefficient
of `P(|φ|^{p-2} φ)` as `δ → 0`. -/
private theorem tendsto_lhsCoeff_rpow (hp : 1 ≤ p) (c : ι → ℂ) (hc : c ≠ 0) (j : ι)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n ≤ 1) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ lhsCoeff c j fun x ↦ (δ n + x) ^ (p / 2 - 1)) atTop
      (𝓝 (rieszCoeff p c j)) := by
  set s := p / 2 - 1 with hs
  set S := ∑ i, ‖c i‖
  unfold lhsCoeff rieszCoeff coeff
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ max ((1 + S ^ 2) ^ s * S) (S ^ (2 * s + 1))) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ Filter.Eventually.of_forall fun z ↦ ?_) ?_
  · have hcont : Continuous fun z : ι → Circle ↦ (δ n + ‖lin c z‖ ^ 2) ^ s :=
      (continuous_const.add ((continuous_lin c).norm.pow 2)).rpow_const fun z ↦
        Or.inl (add_pos_of_pos_of_nonneg (hδ n) (sq_nonneg _)).ne'
    exact (((Complex.continuous_ofReal.comp hcont).mul (continuous_lin c)).mul
      (Complex.continuous_conj.comp (continuous_mono _))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mono, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hδ n).le (sq_nonneg _)) _)]
    exact rpow_add_sq_mul_le (hδ n) (hδ1 n) (by rw [hs]; linarith) (norm_nonneg _)
      (norm_lin_le c z)
  · filter_upwards [ae_lin_ne_zero hc] with z hz
    have : 0 < ‖lin c z‖ := norm_pos_iff.2 hz
    have hsq : (‖lin c z‖ ^ 2) ^ s = ‖lin c z‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]
      congr 1
      rw [hs]; push_cast; ring
    have h : Tendsto (fun n ↦ (δ n + ‖lin c z‖ ^ 2) ^ s) atTop (𝓝 (‖lin c z‖ ^ (p - 2))) := by
      have := (hlim.add_const (‖lin c z‖ ^ 2)).rpow_const (p := s)
        (Or.inl (by rw [zero_add]; positivity))
      rwa [zero_add, hsq] at this
    exact (((Complex.continuous_ofReal.tendsto _).comp h).mul_const _).mul_const _

/-- `φ_j(z, r) ≠ 0` for almost every `(r, z)`, if `c_j ≠ 0`. -/
private theorem ae_prod_linAt_ne_zero [DecidableEq ι] {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι), linAt c j x.1 x.2 ≠ 0 := by
  have hm : MeasurableSet {x : ℝ × (ι → Circle) | linAt c j x.1 x.2 ≠ 0} :=
    (measurableSet_eq_fun (continuous_linAt_prod c j).measurable
      measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h : Function.update c j (r * c j) ≠ 0 := fun h ↦ by
    have := congrFun h j
    rw [Function.update_self, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.elim hr.1.ne' hj
  filter_upwards [ae_lin_ne_zero h] with z hz
  rwa [linAt_eq_lin]

/-- `radialIntegral` as an integral on `(0, 1] × 𝕋^d`. -/
private theorem radialIntegral_eq_integral_prod [DecidableEq ι] (c : ι → ℂ) (j : ι) {g : ℝ → ℝ}
    (hg : Integrable (fun x : ℝ × (ι → Circle) ↦ g (‖linAt c j x.1 x.2‖ ^ 2) * (2 * x.1))
      ((volume.restrict (Ioc 0 1)).prod (haarT ι))) :
    radialIntegral c j g = ∫ x, g (‖linAt c j x.1 x.2‖ ^ 2) * (2 * x.1)
      ∂(volume.restrict (Ioc 0 1)).prod (haarT ι) := by
  rw [radialIntegral, intervalIntegral.integral_of_le zero_le_one, integral_prod _ hg]
  simp only [integral_mul_const]

/-- The integrand in (3.7) of `D f` for `f(x) = (δ + x)^s`, as a function of `(r, z)`. -/
private def radialIntegrand [DecidableEq ι] (c : ι → ℂ) (j : ι) (s δ : ℝ)
    (x : ℝ × (ι → Circle)) : ℝ :=
  ((δ + ‖linAt c j x.1 x.2‖ ^ 2) ^ s + ‖linAt c j x.1 x.2‖ ^ 2 *
    (s * (δ + ‖linAt c j x.1 x.2‖ ^ 2) ^ (s - 1))) * (2 * x.1)

/-- `radialIntegrand` is continuous for `δ > 0`. -/
private theorem continuous_radialIntegrand [DecidableEq ι] (c : ι → ℂ) (j : ι) (s : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : Continuous (radialIntegrand c j s δ) := by
  have hx := (continuous_linAt_prod c j).norm.pow 2
  have hr : ∀ e : ℝ, Continuous fun x : ℝ × (ι → Circle) ↦
      (δ + ‖linAt c j x.1 x.2‖ ^ 2) ^ e := fun e ↦
    (continuous_const.add hx).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg hδ (sq_nonneg _)).ne'
  exact ((hr s).add (hx.mul (continuous_const.mul (hr (s - 1))))).mul
    (continuous_const.mul continuous_fst)

/-- The integral of Theorem 1.2 as an integral on `(0, 1] × 𝕋^d`. -/
private theorem radialMean_eq_integral_prod [DecidableEq ι] {q : ℝ} (hq : -2 < q) {c : ι → ℂ}
    {j : ι} (hj : c j ≠ 0) :
    radialMean q c j = ∫ x, ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1)
      ∂(volume.restrict (Ioc 0 1)).prod (haarT ι) := by
  rw [radialMean, intervalIntegral.integral_of_le zero_le_one,
    integral_prod _ (integrable_norm_linAt_rpow hq hj)]
  simp only [integral_mul_const]

/-- The integrable function that dominates `radialIntegrand` for `s = p/2 - 1` and
`0 < δ ≤ 1`. -/
private def radialBound [DecidableEq ι] (c : ι → ℂ) (j : ι) (p : ℝ)
    (x : ℝ × (ι → Circle)) : ℝ :=
  if 0 ≤ p / 2 - 1 then (1 + (p / 2 - 1)) * (1 + (∑ i, ‖c i‖) ^ 2) ^ (p / 2 - 1) * 2
  else ‖linAt c j x.1 x.2‖ ^ (p - 2) * (2 * x.1)

/-- `radialBound` is integrable. -/
private theorem integrable_radialBound [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j : ι}
    (hj : c j ≠ 0) :
    Integrable (radialBound c j p) ((volume.restrict (Ioc 0 1)).prod (haarT ι)) := by
  unfold radialBound
  by_cases h : 0 ≤ p / 2 - 1
  · simp only [h, ite_true]
    exact integrable_const _
  · simp only [h, ite_false]
    exact integrable_norm_linAt_rpow (by linarith) hj

/-- The domination of `radialIntegrand` by `radialBound`. -/
private theorem norm_radialIntegrand_le [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j : ι}
    (hj : c j ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι),
      ‖radialIntegrand c j (p / 2 - 1) δ x‖ ≤ radialBound c j p x := by
  have hs2 : -(1 / 2) ≤ p / 2 - 1 := by linarith
  have hr : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (haarT ι), x.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae_prod_linAt_ne_zero hj, hr] with x hx hr
  have h0 : 0 < ‖linAt c j x.1 x.2‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hC := (sq_norm_linAt_mem_Icc c j (Ioc_subset_Icc_self hr) x.2).2
  have h := abs_rpow_add_deriv_le hδ hδ1 hs2 h0 hC
  have h2r : 0 ≤ 2 * x.1 := by linarith [hr.1]
  rw [radialIntegrand, norm_mul, Real.norm_of_nonneg h2r, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right h h2r).trans ?_
  unfold radialBound
  split_ifs with hs0
  · have : 0 ≤ (1 + (p / 2 - 1)) * (1 + (∑ i, ‖c i‖) ^ 2) ^ (p / 2 - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) this
  · rw [← Real.rpow_natCast_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by
      push_cast; ring]

/-- The right-hand side of (3.7) for `f(x) = (δ + x)^{p/2-1}` tends to `(p/2) I_j` as `δ → 0`. -/
private theorem tendsto_radialIntegral_rpow [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j : ι}
    (hj : c j ≠ 0) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n ≤ 1)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ radialIntegral c j fun x ↦ (δ n + x) ^ (p / 2 - 1) +
        x * ((p / 2 - 1) * (δ n + x) ^ (p / 2 - 1 - 1))) atTop
      (𝓝 (p / 2 * radialMean (p - 2) c j)) := by
  have hm : ∀ n, AEStronglyMeasurable (radialIntegrand c j (p / 2 - 1) (δ n))
      ((volume.restrict (Ioc 0 1)).prod (haarT ι)) := fun n ↦
    (continuous_radialIntegrand c j _ (hδ n)).aestronglyMeasurable
  have hb n := norm_radialIntegrand_le hp hj (hδ n) (hδ1 n)
  have hprod : ∀ n, radialIntegral c j (fun x ↦ (δ n + x) ^ (p / 2 - 1) +
        x * ((p / 2 - 1) * (δ n + x) ^ (p / 2 - 1 - 1))) =
      ∫ x, radialIntegrand c j (p / 2 - 1) (δ n) x
        ∂(volume.restrict (Ioc 0 1)).prod (haarT ι) := fun n ↦
    radialIntegral_eq_integral_prod c j
      (g := fun x ↦ (δ n + x) ^ (p / 2 - 1) +
        x * ((p / 2 - 1) * (δ n + x) ^ (p / 2 - 1 - 1)))
      ((integrable_radialBound hp hj).mono' (hm n) (hb n))
  simp only [hprod]
  rw [radialMean_eq_integral_prod (by linarith) hj, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence _ hm (integrable_radialBound hp hj) hb ?_
  filter_upwards [ae_prod_linAt_ne_zero hj] with x hx
  have h0 : 0 < ‖linAt c j x.1 x.2‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h := (tendsto_rpow_add_deriv (s := p / 2 - 1) h0).comp hlim
  have he : (1 + (p / 2 - 1)) * (‖linAt c j x.1 x.2‖ ^ 2) ^ (p / 2 - 1) =
      p / 2 * ‖linAt c j x.1 x.2‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    · ring
    · congr 1; push_cast; ring
  rw [he] at h
  rw [← mul_assoc]
  exact h.mul_const _

/-- The coefficients of `P(|φ|^{p-2} φ)`, `1 ≤ p < ∞`, for `φ(z) = ∑ c_j z_j`. -/
theorem rieszCoeff_eq [DecidableEq ι] (hp : 1 ≤ p) (c : ι → ℂ) (j : ι) :
    rieszCoeff p c j = p / 2 * c j * radialMean (p - 2) c j := by
  rcases eq_or_ne (c j) 0 with hj | hj
  · rw [rieszCoeff_eq_zero p hj, hj, mul_zero, zero_mul]
  have hc : c ≠ 0 := fun h ↦ hj (by rw [h, Pi.zero_apply])
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ Nat.one_div_pos_of_nat
  have hδ1 : ∀ n, δ n ≤ 1 := fun n ↦ by
    refine (div_le_one (Nat.cast_add_one_pos n)).2 ?_
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : ∀ n, lhsCoeff c j (fun x ↦ (δ n + x) ^ (p / 2 - 1)) =
      c j * (radialIntegral c j (fun x ↦ (δ n + x) ^ (p / 2 - 1) +
        x * ((p / 2 - 1) * (δ n + x) ^ (p / 2 - 1 - 1))) : ℝ) := fun n ↦ by
    refine eq_3_7 c (f := fun x ↦ (δ n + x) ^ (p / 2 - 1))
      (f' := fun x ↦ (p / 2 - 1) * (δ n + x) ^ (p / 2 - 1 - 1))
      (fun x hx ↦ hasDerivWithinAt_const_add_rpow (hδ n) hx.1 _) ?_ j
    refine continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun x hx ↦ Or.inl ?_)
    exact (add_pos_of_pos_of_nonneg (hδ n) hx.1).ne'
  have h1 := tendsto_lhsCoeff_rpow hp c hc j hδ hδ1 hlim
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_radialIntegral_rpow hp hj hδ hδ1 hlim)).const_mul (c j)
  rw [funext h] at h1
  rw [tendsto_nhds_unique h1 h2]
  push_cast
  ring

/-- `rieszCoeff_eq` at a coefficient which is a real number. -/
theorem rieszCoeff_of_eq_ofReal [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j : ι} {t : ℝ}
    (ht : c j = t) :
    rieszCoeff p c j = ((p / 2 * t * radialMean (p - 2) c j : ℝ) : ℂ) := by
  rw [rieszCoeff_eq hp, ht]
  push_cast
  ring

/-- **Theorem 1.2.** For `1 ≤ p < ∞` and `φ(z) = ∑ c_j z_j`,
`P(|φ|^{p-2} φ)(z) = (p/2) ∑_j c_j z_j ∫₀¹ ∫ |φ_j(ζ, r)|^{p-2} dm_d(ζ) 2r dr`. The integrals with
`c_j ≠ 0` converge by `integrable_norm_linAt_rpow`. -/
theorem theorem_1_2 [DecidableEq ι] (hp : 1 ≤ p) (c : ι → ℂ) :
    IsRieszProj (dualFun p (lin c))
      fun z ↦ p / 2 * ∑ j, c j * z j * radialMean (p - 2) c j := by
  have h : (fun z ↦ p / 2 * ∑ j, c j * z j * radialMean (p - 2) c j) =
      lin (rieszCoeff p c) := by
    funext z
    simp only [lin, linForm, rieszCoeff_eq hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  exact isRieszProj_lin hp c

/-- The coefficients of `P(|φ|^{p-2} φ)` depend continuously on those of `φ ≠ 0`. -/
theorem continuousAt_rieszCoeff (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) (j : ι) :
    ContinuousAt (fun x ↦ rieszCoeff p x j) c := by
  have hcont : ∀ z : ι → Circle, Continuous fun x : ι → ℂ ↦ lin x z := fun z ↦
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
  have hsum : Continuous fun x : ι → ℂ ↦ ∑ i, ‖x i‖ :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm
  unfold rieszCoeff coeff
  refine continuousAt_of_dominated (bound := fun _ ↦ (∑ i, ‖c i‖ + 1) ^ (p - 1))
    (Filter.Eventually.of_forall fun x ↦ ?_) ?_ (integrable_const _) ?_
  · exact ((measurable_dualFun_lin p x).mul
      (Complex.continuous_conj.comp (continuous_mono _)).measurable).aestronglyMeasurable
  · have : ∀ᶠ x in 𝓝 c, ∑ i, ‖x i‖ < ∑ i, ‖c i‖ + 1 :=
      hsum.continuousAt.eventually_lt_const (lt_add_one _)
    filter_upwards [this] with x hx
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [norm_mul, RCLike.norm_conj, norm_mono, mul_one]
    exact (norm_dualFun_lin_le hp x z).trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hx.le (by linarith))
  · filter_upwards [ae_lin_ne_zero hc] with z hz
    refine ContinuousAt.mul ?_ continuousAt_const
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((hcont z).norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hz)))).mul
      (hcont z).continuousAt

end HilbertPoints
