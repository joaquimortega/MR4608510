/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.EvenPowers
public import HilbertPoints.DiscMeans
public import HilbertPoints.Torus.Nonvanishing

/-!
# The projection of `|φ|^{p-2} φ` for `1`-homogeneous polynomials

Theorem 1.2: first for even `p`, then by polynomial approximation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- `φ(z) = ∑ c_j z_j` is in all the Hardy spaces. -/
theorem memHardy_lin (c : ι → ℂ) (p : ℝ≥0∞) : MemHardy p (lin c) := by
  sorry

/-- The Fourier coefficient of `φ(z) = ∑ c_j z_j` at `e_j`. -/
theorem coeff_lin_single (c : ι → ℂ) (j : ι) : coeff (lin c) (Finsupp.single j 1) = c j := by
  sorry

/-- `φ(z) = ∑ c_j z_j` is trivial only if all the coefficients are zero. -/
theorem lin_ae_eq_zero_iff {c : ι → ℂ} : lin c =ᵐ[haarT ι] 0 ↔ c = 0 := by
  sorry

/-- `φ(z) = ∑ c_j z_j` vanishes only on a null set, if `c ≠ 0`. -/
theorem ae_lin_ne_zero {c : ι → ℂ} (hc : c ≠ 0) : ∀ᵐ z ∂haarT ι, lin c z ≠ 0 := by
  sorry

/-- `|φ|^{p-2} φ` is bounded for `p ≥ 1`, `φ(z) = ∑ c_j z_j`. -/
theorem norm_dualFun_lin_le (hp : 1 ≤ p) (c : ι → ℂ) (z : ι → Circle) :
    ‖dualFun p (lin c) z‖ ≤ (∑ j, ‖c j‖) ^ (p - 1) := by
  sorry

/-- The Riesz projection of a `1`-homogeneous integrable function is a `1`-homogeneous
polynomial. -/
theorem isRieszProj_of_homogeneous {ψ : (ι → Circle) → ℂ} (hψ : Integrable ψ (haarT ι))
    (h : ∀ (w : Circle) (z : ι → Circle), ψ (fun i ↦ w * z i) = w * ψ z) :
    IsRieszProj ψ (lin fun j ↦ coeff ψ (Finsupp.single j 1)) := by
  sorry

/-- `P(|φ|^{p-2} φ)` is the `1`-homogeneous polynomial with coefficients `rieszCoeff p c`, for
`φ(z) = ∑ c_j z_j`. -/
theorem isRieszProj_lin (hp : 1 ≤ p) (c : ι → ℂ) :
    IsRieszProj (dualFun p (lin c)) (lin (rieszCoeff p c)) := by
  sorry

/-- The formula (3.7), for `f` of class `C¹` on `[0, C]`, `C = (∑ |c_j|)²`, with
`D f(x) = (x f(x))'`: the coefficient of `z_j` in `f(|φ|²) φ`, for `φ(z) = ∑ c_j z_j`. -/
theorem eq_3_7 [DecidableEq ι] (c : ι → ℂ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 ((∑ j, ‖c j‖) ^ 2), HasDerivWithinAt f (f' x) (Icc 0 ((∑ j, ‖c j‖) ^ 2)) x)
    (hf' : ContinuousOn f' (Icc 0 ((∑ j, ‖c j‖) ^ 2))) (j : ι) :
    coeff (fun z ↦ (f (‖lin c z‖ ^ 2) : ℂ) * lin c z) (Finsupp.single j 1) =
      c j * ((∫ r in (0 : ℝ)..1,
        (∫ z, (f (‖linAt c j r z‖ ^ 2) + ‖linAt c j r z‖ ^ 2 * f' (‖linAt c j r z‖ ^ 2)) ∂haarT ι)
          * (2 * r) : ℝ) : ℂ) := by
  sorry

/-- If `c_j = 0`, the function `|φ|^{p-2} φ` does not depend on `z_j`, and its coefficient at `z_j`
is `0`. -/
theorem rieszCoeff_eq_zero (p : ℝ) {c : ι → ℂ} {j : ι} (hj : c j = 0) : rieszCoeff p c j = 0 := by
  sorry

/-- The coefficients of `P(|φ|^{p-2} φ)`, `1 ≤ p < ∞`, for `φ(z) = ∑ c_j z_j`. -/
theorem rieszCoeff_eq [DecidableEq ι] (hp : 1 ≤ p) (c : ι → ℂ) (j : ι) :
    rieszCoeff p c j = p / 2 * c j * radialMean (p - 2) c j := by
  sorry

/-- **Theorem 1.2.** For `1 ≤ p < ∞` and `φ(z) = ∑ c_j z_j`,
`P(|φ|^{p-2} φ)(z) = (p/2) ∑_j c_j z_j ∫₀¹ ∫ |φ_j(ζ, r)|^{p-2} dm_d(ζ) 2r dr`. The integrals with
`c_j ≠ 0` converge by `integrable_norm_linAt_rpow`. -/
theorem theorem_1_2 [DecidableEq ι] (hp : 1 ≤ p) (c : ι → ℂ) :
    IsRieszProj (dualFun p (lin c))
      fun z ↦ p / 2 * ∑ j, c j * z j * radialMean (p - 2) c j := by
  sorry

/-- The coefficients of `P(|φ|^{p-2} φ)` depend continuously on those of `φ ≠ 0`. -/
theorem continuousAt_rieszCoeff (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) (j : ι) :
    ContinuousAt (fun x ↦ rieszCoeff p x j) c := by
  sorry

end HilbertPoints
