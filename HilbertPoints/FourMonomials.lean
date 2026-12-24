/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Duality

/-!
# A Hilbert point in `H⁴(𝕋³)`

Theorem 6.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- The function `c₁ z₁³ + c₂ z₂³ + c₃ z₃³ + c₄ z₁ z₂ z₃` of Theorem 6.1. -/
@[expose] def fourMonomials (c : Fin 4 → ℂ) (z : Fin 3 → Circle) : ℂ :=
  c 0 * (z 0 : ℂ) ^ 3 + c 1 * (z 1 : ℂ) ^ 3 + c 2 * (z 2 : ℂ) ^ 3 + c 3 * (z 0 * z 1 * z 2)

/-- The formula for `P(|φ|² φ)` in the proof of Theorem 6.1: the coefficient `c_j` is multiplied by
`2 ‖φ‖₂² - |c_j|²`. -/
theorem isRieszProj_fourMonomials (c : Fin 4 → ℂ) :
    IsRieszProj (dualFun 4 (fourMonomials c))
      (fourMonomials fun j ↦ c j * (2 * (norm2 c : ℂ) ^ 2 - (‖c j‖ : ℂ) ^ 2)) := by
  sorry

/-- **Theorem 6.1.** The function `φ(z) = c₁ z₁³ + c₂ z₂³ + c₃ z₃³ + c₄ z₁ z₂ z₃`, not zero, is a
Hilbert point in `H⁴(𝕋³)` if and only if its nonzero coefficients all have the same modulus. -/
theorem theorem_6_1 {c : Fin 4 → ℂ} (hc : c ≠ 0) :
    IsHilbertPoint 4 (fourMonomials c) ↔ SameModulus c := by
  sorry

end HilbertPoints
