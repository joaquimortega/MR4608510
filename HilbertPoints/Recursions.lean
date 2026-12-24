/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearFormula

/-!
# The Fourier coefficients of `|φ|^{p-2} φ` for `φ(ζ) = ζ_1 + ⋯ + ζ_d`

The end of Section 6: the formula (6.6) for `d = 2` and the recursions for `d = 2, 3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The coefficients (6.5) of `|ζ_1 + ⋯ + ζ_d|^{p-2} (ζ_1 + ⋯ + ζ_d)` vanish unless
`α_1 + ⋯ + α_d = 1`. -/
theorem coeff_dualFun_sum_eq_zero (p : ℝ) {α : ι →₀ ℤ} (hα : ∑ j, α j ≠ 1) :
    coeff (dualFun p (lin 1)) α = 0 := by
  sorry

/-- The recursion for the coefficients (6.5), for every `d`:
`c_{p+2}(α) = ∑_{i,j} c_p(α - e_i + e_j)`. -/
theorem coeff_dualFun_sum_add_two (hp : 1 ≤ p) (α : ι →₀ ℤ) :
    coeff (dualFun (p + 2) (lin 1)) α = ∑ i, ∑ j,
      coeff (dualFun p (lin 1)) (α - Finsupp.single i 1 + Finsupp.single j 1) := by
  sorry

/-- `∫ |ζ₁ + ζ₂|^a dm₂ = Γ(a + 1) / Γ(a/2 + 1)²` for `a > -1`. -/
theorem integral_norm_sum_two_rpow {a : ℝ} (ha : -1 < a) :
    ∫ z, ‖lin (1 : Fin 2 → ℂ) z‖ ^ a ∂haarT (Fin 2) =
      Real.Gamma (a + 1) / Real.Gamma (a / 2 + 1) ^ 2 := by
  sorry

/-- The formula (6.7), for `p = 2n + 2`: the coefficients are those of the row `2n + 1` of Pascal's
triangle. -/
theorem eq_6_7 (n j : ℕ) :
    coeff (dualFun (2 * (n + 1)) (lin (1 : Fin 2 → ℂ)))
      (Finsupp.single 0 (n + 1 - j : ℤ) + Finsupp.single 1 (j - n : ℤ)) =
        ((2 * n + 1).choose j : ℂ) := by
  sorry

/-- The formula (6.6): for `1 ≤ p < ∞` and `α₁ + α₂ = 1`, the coefficient of `ζ^α` in
`|ζ₁ + ζ₂|^{p-2} (ζ₁ + ζ₂)` is `Γ(p) / (Γ(p/2 + α₁) Γ(p/2 + α₂))` (it is `0` at the poles). -/
theorem eq_6_6 (hp : 1 ≤ p) {α : Fin 2 →₀ ℤ} (hα : α 0 + α 1 = 1) :
    coeff (dualFun p (lin 1)) α =
      ((Real.Gamma p / (Real.Gamma (p / 2 + α 0) * Real.Gamma (p / 2 + α 1)) : ℝ) : ℂ) := by
  sorry

end HilbertPoints
