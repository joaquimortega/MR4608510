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

/-- The projection on the real axis of a rotation invariant random variable `X`:
`E |Re X|^p = κ_p E |X|^p`, where `κ_p = ∫ |Re u|^p dm₁(u)`. -/
theorem integral_abs_re_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hp : 0 < p) {X : Ω → ℂ} (hX : AEMeasurable X μ) (hint : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ)
    (hrot : ∀ u : Circle, μ.map (fun ω ↦ (u : ℂ) * X ω) = μ.map X) :
    ∫ ω, |(X ω).re| ^ p ∂μ = (∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC) * ∫ ω, ‖X ω‖ ^ p ∂μ := by
  sorry

/-- The absolute moments of the normal law, `E |N|^p = 2^{p/2} κ_p Γ(1 + p/2)`. -/
theorem integral_abs_rpow_gaussianReal (hp : 0 < p) :
    ∫ x, |x| ^ p ∂gaussianReal 0 1 =
      2 ^ (p / 2) * (∫ u : Circle, |(u : ℂ).re| ^ p ∂haarC) * Real.Gamma (1 + p / 2) := by
  sorry

/-- The central limit theorem for `d^{-1/2} (z_1 + ⋯ + z_d)`, with convergence of the absolute
moments of the real parts. -/
theorem tendsto_integral_abs_re_rpow (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ ∫ z, |√2 * (lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z).re| ^ p ∂haarT (Fin d))
      atTop (𝓝 (∫ x, |x| ^ p ∂gaussianReal 0 1)) := by
  sorry

/-- `E |d^{-1/2} (z_1 + ⋯ + z_d)|^p → Γ(1 + p/2)` as `d → ∞`, for independent Steinhaus
variables. -/
theorem tendsto_integral_norm_rpow (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ ∫ z, ‖lin (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) z‖ ^ p ∂haarT (Fin d)) atTop
      (𝓝 (Real.Gamma (1 + p / 2))) := by
  sorry

end HilbertPoints
