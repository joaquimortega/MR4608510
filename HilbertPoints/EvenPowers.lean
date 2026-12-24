/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Basic

/-!
# Fourier coefficients for even exponents

The multinomial theorem and the Fourier coefficients of `φ^m conj(φ)^n` for `φ(z) = ∑ c_j z_j`,
used in the proofs of Theorems 1.2 and 6.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι]

/-- `∏ c_j^{α_j}` for a multi-index `α`. -/
@[expose] def multiPow (c : ι → ℂ) (α : ι → ℕ) : ℂ := ∏ j, c j ^ α j

/-- The multinomial theorem (3.4). -/
theorem lin_pow [DecidableEq ι] (c : ι → ℂ) (n : ℕ) (z : ι → Circle) :
    lin c z ^ n = ∑ α ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ α : ℂ) * multiPow c α * ∏ j, (z j : ℂ) ^ α j := by
  sorry

/-- The Fourier coefficients of `φ^m conj(φ)^n`, for `φ(z) = ∑ c_j z_j`. -/
theorem coeff_lin_pow_mul_conj_pow [DecidableEq ι] (c : ι → ℂ) (m n : ℕ) (κ : ι →₀ ℤ) :
    coeff (fun z ↦ lin c z ^ m * conj (lin c z) ^ n) κ =
      ∑ α ∈ Finset.piAntidiag Finset.univ m, ∑ β ∈ Finset.piAntidiag Finset.univ n,
        if ∀ j, (α j : ℤ) = β j + κ j then
          (Nat.multinomial Finset.univ α : ℂ) * Nat.multinomial Finset.univ β *
            (multiPow c α * conj (multiPow c β))
        else 0 := by
  sorry

/-- The `L²` norm of `φ^n`, for `φ(z) = ∑ c_j z_j`. -/
theorem integral_norm_lin_pow [DecidableEq ι] (c : ι → ℂ) (n : ℕ) :
    ∫ z, ‖lin c z‖ ^ (2 * n) ∂haarT ι = ∑ α ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ α : ℝ) ^ 2 * ∏ j, ‖c j‖ ^ (2 * α j) := by
  sorry

/-- The even moments of `φ(z) = ∑ c_j z_j`: `‖φ‖_{2n}^{2n} ≤ n! ‖φ‖₂^{2n}`. -/
theorem integral_norm_lin_pow_le (c : ι → ℂ) (n : ℕ) :
    ∫ z, ‖lin c z‖ ^ (2 * n) ∂haarT ι ≤ n.factorial * norm2 c ^ (2 * n) := by
  sorry

/-- `‖φ‖₂² = ∑ |c_j|²`. -/
theorem integral_norm_lin_sq (c : ι → ℂ) : ∫ z, ‖lin c z‖ ^ 2 ∂haarT ι = norm2 c ^ 2 := by
  sorry

/-- The formula (3.6) for `p = 2n + 2`: the coefficient of `z_j` in `|φ|^{2n} φ`, for
`φ(z) = ∑ c_j z_j`. -/
theorem eq_3_6 [DecidableEq ι] (c : ι → ℂ) (n : ℕ) (j : ι) :
    coeff (fun z ↦ (‖lin c z‖ ^ (2 * n) : ℝ) * lin c z) (Finsupp.single j 1) =
      (n + 1) * c j * radialMean (2 * n) c j := by
  sorry

end HilbertPoints
