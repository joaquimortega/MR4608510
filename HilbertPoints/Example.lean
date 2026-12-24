/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearFormula
public import HilbertPoints.Duality
public import HilbertPoints.HalfPlane

/-!
# A Hilbert point in `H⁴(𝕋³)` that is not one in `H^p(𝕋³)` for `p > 4`

Theorem 6.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- The estimate in the proof of Theorem 6.2 for `p = ∞`: `‖φ - ε z₃³‖_∞ < 3 = ‖φ‖_∞` for some
`ε > 0`. -/
theorem exists_eLpNorm_top_cubic_sub_lt :
    ∃ ε : ℝ, 0 < ε ∧
      eLpNorm (fun z ↦ cubic z - ε * (z 2 : ℂ) ^ 3) ∞ (haarT (Fin 3)) < 3 ∧
      eLpNorm cubic ∞ (haarT (Fin 3)) = 3 := by
  sorry

/-- The formula (6.2): `Φ(p)` is the Fourier coefficient of `|ψ|^{p-2} ψ`, `ψ(ζ) = ζ₁ + ζ₂ + ζ₃`, at
the frequency `(-1, -1, 3)`. -/
theorem eq_6_2 (p : ℝ) :
    cubicCoeff p =
      ∫ z : Fin 3 → Circle, dualFun p (lin 1) z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3)
        ∂haarT (Fin 3) := by
  sorry

/-- `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point in `H^p(𝕋³)`, `1 ≤ p < ∞`, if and only if
`Φ(p) = 0`. -/
theorem isHilbertPoint_cubic_iff {p : ℝ} (hp : 1 ≤ p) :
    IsHilbertPoint (.ofReal p) cubic ↔ cubicCoeff p = 0 := by
  sorry

/-- The formula (6.3) for `Φ(2(n + 1))`. -/
theorem eq_6_3 (n : ℕ) :
    cubicCoeff (2 * (n + 1)) = (n + 1) * ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n,
      (Nat.multinomial Finset.univ β : ℂ) ^ 2 * (β 0 * β 1) /
        ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) := by
  sorry

/-- The integral in (6.4) converges for `p > 4`. -/
theorem integrable_norm_sum_rpow {q : ℝ} (hq : -2 < q) :
    Integrable (fun w : Fin 3 → ℂ ↦ ‖w 0 + w 1 + w 2‖ ^ q * (3 * (1 - ‖w 2‖ ^ 2) ^ 2))
      (Measure.pi fun _ ↦ areaD) := by
  sorry

/-- The formula (6.4): for `p > 4`,
`Φ(p) = binom(p/2, 3) ((p-2)(p-4)/4) ∫_{𝔻³} |w₁ + w₂ + w₃|^{p-6} 3 (1 - |w₃|²)² dA₃(w)`. -/
theorem eq_6_4 {p : ℝ} (hp : 4 < p) :
    cubicCoeff p = ((p / 2 * (p / 2 - 1) * (p / 2 - 2) / 6 * ((p - 2) * (p - 4) / 4) *
      ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
        ∂Measure.pi fun _ ↦ areaD : ℝ) : ℂ) := by
  sorry

/-- **Theorem 6.2.** The function `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point in `H²(𝕋³)` and
in `H⁴(𝕋³)`, but not in `H^p(𝕋³)` for any `4 < p ≤ ∞`. -/
theorem theorem_6_2 :
    IsHilbertPoint 2 cubic ∧ IsHilbertPoint 4 cubic ∧
      ∀ p : ℝ≥0∞, 4 < p → ¬ IsHilbertPoint p cubic := by
  sorry

/-- There are only finitely many `p < ∞` for which `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point
in `H^p(𝕋³)` (after Theorem 6.2). -/
theorem finite_setOf_isHilbertPoint_cubic :
    {p : ℝ | 1 ≤ p ∧ IsHilbertPoint (.ofReal p) cubic}.Finite := by
  sorry

end HilbertPoints
