/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearFormula
public import HilbertPoints.Subharmonic
public import HilbertPoints.Duality
public import HilbertPoints.Torus.Sufficiency

/-!
# Hilbert points among the `1`-homogeneous polynomials

Theorems 1.3 and 1.4, Lemma 3.2, the case of two variables, and Conjecture 3.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι]

/-- (3.10): `φ(z) = ∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`, `1 ≤ p < ∞`, if and only if the
integrals of Theorem 1.2 with `c_j ≠ 0` are equal. -/
theorem isHilbertPoint_lin_iff [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    IsHilbertPoint (.ofReal p) (lin c) ↔
      ∀ i j, c i ≠ 0 → c j ≠ 0 → radialMean (p - 2) c i = radialMean (p - 2) c j := by
  sorry

/-- **Theorem 1.3.** If the nonzero coefficients of `φ(z) = ∑ c_j z_j`, `φ ≠ 0`, all have the same
modulus, then `φ` is a Hilbert point in `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem theorem_1_3 {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) (h : SameModulus c) :
    IsHilbertPoint p (lin c) := by
  sorry

/-- **Lemma 3.2.** The orthogonal projection `P₁` on the `1`-homogeneous polynomials,
`P₁ f = ∑ f̂(e_j) z_j`, is a contraction on `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem lemma_3_2 {p : ℝ≥0∞} (hp : 1 ≤ p) {f : (ι → Circle) → ℂ} (hf : MemHardy p f) :
    eLpNorm (lin fun j ↦ coeff f (Finsupp.single j 1)) p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  sorry

/-- The formula `P₁ f(z) = ∫ f(z₁ ζ, …, z_d ζ) conj(ζ) dm₁(ζ)` in the proof of Lemma 3.2. -/
theorem lin_coeff_eq_integral {f : (ι → Circle) → ℂ} (hf : MemHardy 1 f) :
    lin (fun j ↦ coeff f (Finsupp.single j 1)) =ᵐ[haarT ι]
      fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * conj (w : ℂ) ∂haarC := by
  sorry

/-- `‖∑ c_j z_j‖_∞ = ∑ |c_j|`. -/
theorem eLpNorm_top_lin (c : ι → ℂ) :
    eLpNorm (lin c) ∞ (haarT ι) = ENNReal.ofReal (∑ j, ‖c j‖) := by
  sorry

/-- The norm of `φ(z) = ∑ c_j z_j` in `(H^∞(𝕋^d))*` is `max |c_j|`. -/
theorem dualNorm_top_lin (c : ι → ℂ) : dualNorm ∞ (lin c) = ⨆ j, ‖c j‖ₑ := by
  sorry

/-- **Theorem 1.4.** Let `2 < p ≤ ∞`. If `φ(z) = ∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`, then
the nonzero coefficients of `φ` all have the same modulus. -/
theorem theorem_1_4 {p : ℝ≥0∞} (hp : 2 < p) {c : ι → ℂ} (h : IsHilbertPoint p (lin c)) :
    SameModulus c := by
  sorry

/-- For `d = 2` the conclusion of Theorem 1.4 holds also for `1 ≤ p < 2`. -/
theorem sameModulus_of_isHilbertPoint_two_variables {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≠ 2)
    {c : Fin 2 → ℂ} (h : IsHilbertPoint p (lin c)) : SameModulus c := by
  sorry

/-- **Conjecture 3.1** of the paper: Theorem 1.4 holds for `1 ≤ p < 2`. It is true for `d = 2`
(`sameModulus_of_isHilbertPoint_two_variables`) and **false** for `d = 3`
(`not_conjecture31`). -/
@[expose] def Conjecture31 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ p → p < 2 → ∀ c : Fin d → ℂ,
    IsHilbertPoint (.ofReal p) (lin c) → SameModulus c

/-- The polynomials `∑ c_j z_j` whose coefficients have the same positive modulus maximize
`‖φ‖_∞ / ‖φ‖₂` among all the `1`-homogeneous polynomials (after Theorem 1.3). -/
theorem sum_norm_le_sqrt_card_mul_norm2 (c : ι → ℂ) :
    ∑ j, ‖c j‖ ≤ √(Fintype.card ι) * norm2 c ∧
      (∑ j, ‖c j‖ = √(Fintype.card ι) * norm2 c ↔ ∀ i j, ‖c i‖ = ‖c j‖) := by
  sorry

/-- The remark after Theorem 6.1: `∑ c_j z_j^m`, `m ≥ 1`, is a Hilbert point in `H^p(𝕋^d)` for every
`1 ≤ p ≤ ∞`, if the nonzero coefficients have the same modulus. -/
theorem isHilbertPoint_sum_pow {p : ℝ≥0∞} (hp : 1 ≤ p) {m : ℕ} (hm : 0 < m) {c : ι → ℂ}
    (hc : c ≠ 0) (h : SameModulus c) :
    IsHilbertPoint p fun z : ι → Circle ↦ ∑ j, c j * (z j : ℂ) ^ m := by
  sorry

end HilbertPoints
