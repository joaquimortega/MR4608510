/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs

/-!
# A uniqueness theorem in the right half-plane

The positive integers violate the Blaschke condition in the right half-plane: a function of
exponential growth in `Re s` that vanishes at them is zero.
-/

open Complex Set Filter Topology

public noncomputable section

namespace HilbertPoints

/-- A holomorphic function `f` in the half-plane `Re s > 0` with
`|f(s)| ≤ C e^{A Re s} (1 + |s|)^k` that vanishes at the integers `n ≥ n₀` is zero. -/
theorem eq_zero_of_natCast_eq_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re})
    {A C : ℝ} {k : ℕ}
    (hb : ∀ s : ℂ, 0 < s.re → ‖f s‖ ≤ C * Real.exp (A * s.re) * (1 + ‖s‖) ^ k) {n₀ : ℕ}
    (h0 : ∀ n : ℕ, n₀ ≤ n → 0 < n → f n = 0) : ∀ s : ℂ, 0 < s.re → f s = 0 := by
  sorry

/-- The function `s ↦ ∫ G |F|^{2 s} dμ`, for bounded `F` and integrable `G |F|^{2 ε}` for all
`ε > 0`, is holomorphic in the half-plane `Re s > 0`. -/
theorem differentiableOn_integral_rpow {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {F : X → ℝ} {G : X → ℂ} {B : ℝ}
    (hF : MeasureTheory.AEStronglyMeasurable F μ) (hG : MeasureTheory.AEStronglyMeasurable G μ)
    (hF0 : ∀ x, 0 ≤ F x) (hFB : ∀ᵐ x ∂μ, F x ≤ B)
    (hint : ∀ ε : ℝ, 0 < ε → MeasureTheory.Integrable (fun x ↦ (F x ^ (2 * ε) : ℝ) * G x) μ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, (F x : ℂ) ^ (2 * s) * G x ∂μ) {s | 0 < s.re} := by
  sorry

end HilbertPoints
