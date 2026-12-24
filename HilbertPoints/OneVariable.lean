/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Duality

/-!
# Hilbert points in one variable

Theorem 1.1: on the circle, the Hilbert points are the multiples of the inner functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {p : ℝ≥0∞} {φ : (Fin 1 → Circle) → ℂ}

/-- Every bounded real function `v` on the circle is the real part of a function `h` of `H²` such
that `exp (η h)` is in `H^∞` for real `η`. -/
theorem exists_memHardy_exp {v : (Fin 1 → Circle) → ℝ} {K : ℝ}
    (hv : AEStronglyMeasurable v (haarT (Fin 1))) (hK : ∀ z, |v z| ≤ K) :
    ∃ h : (Fin 1 → Circle) → ℂ, MemHardy 2 h ∧ (∀ᵐ z ∂haarT (Fin 1), (h z).re = v z) ∧
      ∀ η : ℝ, MemHardy ∞ fun z ↦ Complex.exp (η * h z) := by
  sorry

/-- **Theorem 1.1.** For `1 ≤ p ≤ ∞`, `p ≠ 2`, a function is a Hilbert point in `H^p(𝕋)` if and only
if it is a nonzero multiple of an inner function. -/
theorem theorem_1_1 (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    IsHilbertPoint p φ ↔ ∃ C : ℂ, C ≠ 0 ∧ ∃ I, IsInner I ∧ φ =ᵐ[haarT (Fin 1)] fun z ↦ C * I z := by
  sorry

end HilbertPoints
