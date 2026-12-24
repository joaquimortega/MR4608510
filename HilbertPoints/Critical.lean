/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert

/-!
# Critical points of Khinchin's functional

Lemma 1.5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- `𝒦_p` is a norm. -/
theorem khinchin_smul (p : ℝ) (a : ℂ) (c : ι → ℂ) : khinchin p (a • c) = ‖a‖ * khinchin p c := by
  sorry

/-- `𝒦_p(c)^p = ∫ |∑ c_j z_j|^p dm_d`. -/
theorem khinchin_rpow (hp : 0 < p) (c : ι → ℂ) :
    khinchin p c ^ p = ∫ z, ‖lin c z‖ ^ p ∂haarT ι := by
  sorry

/-- `𝒦_p(c) > 0` for `c ≠ 0`. -/
theorem khinchin_pos (hp : 0 < p) {c : ι → ℂ} (hc : c ≠ 0) : 0 < khinchin p c := by
  sorry

/-- The derivative of `𝒦_p^p`: `v ↦ p Re ⟨∑ v_j z_j, |φ|^{p-2} φ⟩`, `φ(z) = ∑ c_j z_j`. -/
theorem exists_hasFDerivAt_khinchin_rpow [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ L : (ι → ℂ) →L[ℝ] ℝ, HasFDerivAt (fun x ↦ khinchin p x ^ p) L c ∧
      ∀ v, L v = p * (∑ j, conj (rieszCoeff p c j) * v j).re := by
  sorry

/-- `𝒦_p` is differentiable at `c ≠ 0`, `p ≥ 1`. -/
theorem exists_hasFDerivAt_khinchin [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ L : (ι → ℂ) →L[ℝ] ℝ, HasFDerivAt (khinchin p) L c ∧
      ∀ v, L v = khinchin p c ^ (1 - p) * (∑ j, conj (rieszCoeff p c j) * v j).re := by
  sorry

/-- **Lemma 1.5.** For `1 ≤ p < ∞`, a point `c` of the unit sphere of `ℂ^d` is a critical point of
`𝒦_p` on the sphere if and only if `∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`. -/
theorem lemma_1_5 (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1) :
    IsCriticalOnSphere (khinchin p) c ↔ IsHilbertPoint (.ofReal p) (lin c) := by
  sorry

/-- A maximum point of `𝒦_p` on the unit sphere is a critical point. -/
theorem isCriticalOnSphere_of_isMaxOn (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1)
    (hmax : ∀ x : ι → ℂ, norm2 x = 1 → khinchin p x ≤ khinchin p c) :
    IsCriticalOnSphere (khinchin p) c := by
  sorry

end HilbertPoints
