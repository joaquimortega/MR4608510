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
instance : IsProbabilityMeasure haarC := by
  sorry

/-- The disc has mass one. -/
instance : IsProbabilityMeasure areaD := by
  sorry

/-- Polar coordinates in the disc, for the integral of nonnegative functions. -/
theorem lintegral_areaD {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂areaD =
      ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z : Circle, F (r * z) ∂haarC) * ENNReal.ofReal (2 * r) := by
  sorry

/-- Polar coordinates in the disc. -/
theorem integral_areaD {F : ℂ → ℝ} (hF : Integrable F areaD) :
    ∫ w, F w ∂areaD = ∫ r in (0 : ℝ)..1, (∫ z : Circle, F (r * z) ∂haarC) * (2 * r) := by
  sorry

/-- For `q > -2` and `a ≠ 0`, the integrals `∫_𝔻 |a w + c|^q dA(w)` converge and are bounded for
`c` in a bounded set. -/
theorem exists_lintegral_areaD_le (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (R : ℝ) :
    ∃ C : ℝ, ∀ c : ℂ, ‖c‖ ≤ R →
      ∫⁻ w, ENNReal.ofReal (‖a * w + c‖ ^ q) ∂areaD ≤ ENNReal.ofReal C := by
  sorry

/-- `(z, w) ↦ |a w + b z + c|^q` is integrable on `𝕋 × 𝔻` for `q > -2`, `a ≠ 0`. -/
theorem integrable_discMean (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    Integrable (fun x : Circle × ℂ ↦ ‖a * x.2 + b * x.1 + c‖ ^ q) (haarC.prod areaD) := by
  sorry

/-- `∫_𝕋 ∫_𝔻 |a w + b z + c|^q dA(w) dm₁(z)` depends only on `|a|`, `|b|`, `|c|`. -/
theorem discMean_norm (q : ℝ) (a b c : ℂ) : discMean q a b c = discMean q ‖a‖ ‖b‖ ‖c‖ := by
  sorry

/-- (3.8): interchange of the integrals and rotation invariance. -/
theorem eq_3_8 (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    discMean q a b c = ∫ w, (∫ z : Circle, ‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q ∂haarC) ∂areaD := by
  sorry

/-- (3.8) for the integral of nonnegative functions. -/
theorem ofReal_discMean (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ENNReal.ofReal (discMean q a b c) =
      ∫⁻ w, (∫⁻ z : Circle, ENNReal.ofReal (‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q) ∂haarC) ∂areaD := by
  sorry

/-- Convergence of the integrals of Theorem 1.2: `|φ_j(z, r)|^q` is integrable for `q > -2` if
`c_j ≠ 0`. (If `c_j = 0`, `q = -1`, it need not be: `φ(z) = z₁ + z₂` on `𝕋³` and `j = 3`.) -/
theorem integrable_norm_linAt_rpow [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    Integrable (fun x : ℝ × (ι → Circle) ↦ ‖linAt c j x.1 x.2‖ ^ q * (2 * x.1))
      ((volume.restrict (Ioc 0 1)).prod (haarT ι)) := by
  sorry

/-- The integral of Theorem 1.2 as an integral over the disc, with the other variables fixed. -/
theorem radialMean_eq_integral_areaD [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    radialMean q c j =
      ∫ z, (∫ w, ‖c j * w + ∑ i ∈ Finset.univ.erase j, c i * z i‖ ^ q ∂areaD) ∂haarT ι := by
  sorry

/-- The integral of Theorem 1.2 in terms of `discMean`, with all variables but two fixed. -/
theorem radialMean_eq_integral_discMean [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j k : ι} (hj : c j ≠ 0)
    (hjk : j ≠ k) :
    radialMean q c j =
      ∫ z, discMean q (c j) (c k) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i) ∂haarT ι := by
  sorry

/-- The integrand in `radialMean_eq_integral_discMean` is integrable. -/
theorem integrable_discMean_sum [DecidableEq ι]
    (hq : -2 < q) {c : ι → ℂ} {j k : ι} (hj : c j ≠ 0) :
    Integrable (fun z : ι → Circle ↦
      discMean q (c j) (c k) (∑ i ∈ (Finset.univ.erase j).erase k, c i * z i)) (haarT ι) := by
  sorry

/-- The integrals of Theorem 1.2 depend only on the moduli of the coefficients. -/
theorem radialMean_congr [DecidableEq ι] {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) (j : ι) :
    radialMean q c j = radialMean q c' j := by
  sorry

/-- The integrals of Theorem 1.2 are symmetric in the variables. -/
theorem radialMean_comp_equiv [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (c : ι → ℂ)
    (j : κ) : radialMean q (c ∘ e) j = radialMean q c (e j) := by
  sorry

/-- Coefficients with the same modulus have the same integrals. -/
theorem radialMean_eq_of_norm_eq [DecidableEq ι] {c : ι → ℂ} {j k : ι} (h : ‖c j‖ = ‖c k‖) :
    radialMean q c j = radialMean q c k := by
  sorry

/-- The integrals of Theorem 1.2 are positive if `c_j ≠ 0`. -/
theorem radialMean_pos [DecidableEq ι] (hq : -2 < q) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    0 < radialMean q c j := by
  sorry

end HilbertPoints
