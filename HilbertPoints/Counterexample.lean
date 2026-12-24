/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert
public import HilbertPoints.Recursions

/-!
# Conjecture 3.1 is false

This module is not in the paper. For `p < 2` close to `2` there is `0 < b < 1` such that
`z₁ + z₂ + b z₃` is a Hilbert point in `H^p(𝕋³)`, so the nonzero coefficients of a `1`-homogeneous
Hilbert point do not always have the same modulus if `1 ≤ p < 2`. Theorem 1.4 (`p > 2`) and the case
`d = 2` are not affected.

With `I_j(b)` the integrals of Theorem 1.2 for `z₁ + z₂ + b z₃`, `I₁ = I₂`, and `I₃ > I₁` for small
`b`, while `I₃ < I₁` for a fixed `b` if `p` is close to `2`; hence `I₁ = I₂ = I₃` for some `b`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- For `1 < p < 2` and small `b > 0`, `I₃ > I₁` for the polynomial `z₁ + z₂ + b z₃`. -/
theorem eventually_radialMean_zero_lt {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ b : ℝ in 𝓝[>] 0,
      radialMean (p - 2) ![1, 1, (b : ℂ)] 0 < radialMean (p - 2) ![1, 1, (b : ℂ)] 2 := by
  sorry

/-- Lemma 3.1 with the logarithm: `∫_𝔻 log⁺|w + b| dA(w) < ∫_𝔻 log⁺|1 + b w| dA(w)` for
`0 < b < 1`. -/
theorem integral_posLog_lt {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∫ w : ℂ, Real.posLog ‖w + b‖ ∂areaD < ∫ w : ℂ, Real.posLog ‖1 + b * w‖ ∂areaD := by
  sorry

/-- For fixed `0 < b < 1` and `p < 2` close to `2`, `I₃ < I₁` for the polynomial
`z₁ + z₂ + b z₃`. -/
theorem eventually_radialMean_two_lt {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ p : ℝ in 𝓝[<] 2,
      radialMean (p - 2) ![1, 1, (b : ℂ)] 2 < radialMean (p - 2) ![1, 1, (b : ℂ)] 0 := by
  sorry

/-- For every `p < 2` close to `2` there is `0 < b < 1` such that `z₁ + z₂ + b z₃` is a Hilbert
point in `H^p(𝕋³)`. -/
theorem eventually_exists_isHilbertPoint :
    ∀ᶠ p : ℝ in 𝓝[<] 2, ∃ b ∈ Ioo (0 : ℝ) 1, IsHilbertPoint (.ofReal p) (lin ![1, 1, (b : ℂ)]) := by
  sorry

/-- **Conjecture 3.1 of the paper is false.** -/
theorem not_conjecture31 : ¬ Conjecture31 := by
  sorry

end HilbertPoints
