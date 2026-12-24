/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Critical
public import HilbertPoints.SteinhausLimit

/-!
# Khinchin's inequality for Steinhaus variables

Section 5: Lemma 5.1 and Theorem 5.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- `𝒦_p(c)` depends only on the moduli of the coefficients. -/
theorem khinchin_congr (p : ℝ) {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) :
    khinchin p c = khinchin p c' := by
  sorry

/-- Variables with coefficient `0` can be removed, and the others can be permuted. -/
theorem khinchin_comp_injective (p : ℝ) {κ : Type*} [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) {c : ι → ℂ} (h : ∀ i ∉ range e, c i = 0) :
    khinchin p (c ∘ e) = khinchin p c := by
  sorry

/-- The norm does not change if variables with coefficient `0` are added. -/
theorem khinchin_snoc_zero (p : ℝ) {d : ℕ} (c : Fin d → ℂ) :
    khinchin p (Fin.snoc c 0 : Fin (d + 1) → ℂ) = khinchin p c := by
  sorry

/-- The derivative of `Φ(t) = ‖φ_t‖_p^p` in the proof of Lemma 5.1, for `φ_t = ∑ √(s_j(t)) z_j`:
`Φ'(t) = (p²/4) ∑ s_j'(t) ∫₀¹ ∫ |(φ_t)_j(ζ, r)|^{p-2} dm_d(ζ) 2r dr`. -/
theorem hasDerivAt_khinchin_sqrt [DecidableEq ι] (hp : 1 ≤ p) {s : ι → ℝ → ℝ} {s' : ι → ℝ} {t : ℝ}
    (hs : ∀ j, HasDerivAt (s j) (s' j) t) (h0 : ∀ j, 0 < s j t) :
    HasDerivAt (fun t ↦ khinchin p (fun j ↦ (√(s j t) : ℂ)) ^ p)
      (p ^ 2 / 4 * ∑ j, s' j * radialMean (p - 2) (fun j ↦ (√(s j t) : ℂ)) j) t := by
  sorry

/-- **Lemma 5.1.** For `2 < p < ∞`, `d ↦ ‖d^{-1/2} ∑_{j=1}^d z_j‖_p` is strictly increasing for
`d ≥ 1`. -/
theorem lemma_5_1 (hp : 2 < p) :
    StrictMonoOn (fun d : ℕ ↦ khinchin p fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) (Ici 1) := by
  sorry

/-- `‖d^{-1/2} ∑_{j=1}^d z_j‖_p → Γ(1 + p/2)^{1/p}` as `d → ∞`. -/
theorem tendsto_khinchin (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ khinchin p fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) atTop
      (𝓝 (Real.Gamma (1 + p / 2) ^ p⁻¹)) := by
  sorry

/-- **Theorem 5.2** (Khinchin's inequality for Steinhaus variables). For `2 < p < ∞`,
`‖∑ c_j z_j‖_p ≤ Γ(1 + p/2)^{1/p} (∑ |c_j|²)^{1/2}`. -/
theorem theorem_5_2 (hp : 2 < p) (c : ι → ℂ) :
    khinchin p c ≤ Real.Gamma (1 + p / 2) ^ p⁻¹ * norm2 c := by
  sorry

/-- **Theorem 5.2**, optimality: `Γ(1 + p/2)^{1/p}` is the smallest constant in Khinchin's
inequality for all `d`. -/
theorem theorem_5_2_isLeast (hp : 2 < p) :
    IsLeast {C : ℝ | ∀ (d : ℕ) (c : Fin d → ℂ), khinchin p c ≤ C * norm2 c}
      (Real.Gamma (1 + p / 2) ^ p⁻¹) := by
  sorry

/-- (1.6) for `p ≥ 2`, with `a_p = min(1, Γ(1 + p/2)^{1/p})` and
`b_p = max(1, Γ(1 + p/2)^{1/p})`. -/
theorem eq_1_6 (hp : 2 ≤ p) (c : ι → ℂ) :
    min 1 (Real.Gamma (1 + p / 2) ^ p⁻¹) * norm2 c ≤ khinchin p c ∧
      khinchin p c ≤ max 1 (Real.Gamma (1 + p / 2) ^ p⁻¹) * norm2 c := by
  sorry

/-- The upper estimate in (1.6) for `1 ≤ p ≤ 2`, a consequence of Hölder's inequality. -/
theorem khinchin_le_norm2 (hp : 1 ≤ p) (hp2 : p ≤ 2) (c : ι → ℂ) : khinchin p c ≤ norm2 c := by
  sorry

end HilbertPoints
