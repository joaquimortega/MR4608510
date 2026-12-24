/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert
public import HilbertPoints.Circles

/-!
# Dynamics of the nonlinear projection operators

Section 4: assertions (i)–(iv), Theorem 4.2, the case of two variables, and Question 4.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- `𝒫_p` maps the nonzero `1`-homogeneous polynomials into the unit sphere of `H²(𝕋^d)`. -/
theorem norm2_step
    (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) : norm2 (step p c) = 1 := by
  sorry

/-- The coefficients of `𝒫_p φ` are positive multiples of those of `φ`. -/
theorem exists_step_eq [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ N : ℝ, 0 < N ∧ ∀ j, step p c j = (N * radialMean (p - 2) c j : ℝ) * c j := by
  sorry

/-- `φ` in the unit sphere of the `1`-homogeneous polynomials is a fixed point of `𝒫_p` if and only
if it is a Hilbert point in `H^p(𝕋^d)`. -/
theorem step_eq_self_iff (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1) :
    step p c = c ↔ IsHilbertPoint (.ofReal p) (lin c) := by
  sorry

/-- `𝒫_p` is continuous at the nonzero `1`-homogeneous polynomials. -/
theorem continuousAt_step
    (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) : ContinuousAt (step p) c := by
  sorry

/-- Assertion (i): if `c_j = 0`, then `c_j^{(n)} = 0` for every `n`. -/
theorem iterate_step_eq_zero (c : ι → ℂ) {j : ι} (hj : c j = 0) (n : ℕ) :
    (step p)^[n] c j = 0 := by
  sorry

/-- Assertion (ii): if `c_j ≠ 0`, then `c_j^{(n)}` is a positive multiple of `c_j` for every `n`. -/
theorem exists_iterate_step_eq
    (hp : 1 ≤ p) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ (step p)^[n] c j = t * c j := by
  sorry

/-- Assertion (iii): if `|c_j| = |c_k|`, then `|c_j^{(n)}| = |c_k^{(n)}|` for every `n`. -/
theorem norm_iterate_step_eq
    (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c j‖ = ‖c k‖) (n : ℕ) :
    ‖(step p)^[n] c j‖ = ‖(step p)^[n] c k‖ := by
  sorry

/-- Assertion (iv): if `|c_j| > |c_k|`, then `|c_j^{(n)}| > |c_k^{(n)}|` for every `n`. -/
theorem norm_iterate_step_lt
    (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c k‖ < ‖c j‖) (n : ℕ) :
    ‖(step p)^[n] c k‖ < ‖(step p)^[n] c j‖ := by
  sorry

/-- The limit of the iterates for `2 < p < ∞` and an arbitrary `φ₀(z) = ∑ c_j z_j`, not zero (see
after (1.5)): the normalized Hilbert point whose nonzero coefficients are at the `j` with `c_j ≠ 0`,
with the arguments of the `c_j`. -/
theorem tendsto_iterate_step (hp : 2 < p) {c : ι → ℂ} (hc : c ≠ 0) :
    Tendsto (fun n ↦ (step p)^[n] c) atTop
      (𝓝 fun j ↦ (√(Nat.card {i // c i ≠ 0}))⁻¹ * (c j / ‖c j‖)) := by
  sorry

/-- **Theorem 4.2.** Let `2 < p < ∞` and let `φ₀(z) = ∑ c_j z_j` be in the unit sphere of
`H²(𝕋^d)`, with `c_j ≠ 0` for all `j`. Then `𝒫_p^n φ₀(z) → d^{-1/2} ∑ (c_j / |c_j|) z_j`. -/
theorem theorem_4_2
    (hp : 2 < p) {c : ι → ℂ} (hc : norm2 c = 1) (h0 : ∀ j, c j ≠ 0) :
    Tendsto (fun n ↦ (step p)^[n] c) atTop
      (𝓝 fun j ↦ (√(Fintype.card ι))⁻¹ * (c j / ‖c j‖)) := by
  sorry

/-- Two variables, `2 < p < ∞`: the largest coefficient decreases. -/
theorem norm_step_lt_two_variables (hp : 2 < p) {a b : ℂ} (hb : b ≠ 0) (h : ‖b‖ < ‖a‖)
    (h1 : norm2 ![a, b] = 1) : ‖step p ![a, b] 0‖ < ‖a‖ := by
  sorry

/-- Two variables, `1 ≤ p < 2`: the largest coefficient increases. -/
theorem lt_norm_step_two_variables (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ} (hb : b ≠ 0)
    (h : ‖b‖ < ‖a‖) (h1 : norm2 ![a, b] = 1) : ‖a‖ < ‖step p ![a, b] 0‖ := by
  sorry

/-- Two variables, `1 ≤ p < 2`, `|a| = |b| = 1/√2`: `𝒫_p^n φ₀ = φ₀` for `φ₀(z) = a z₁ + b z₂`. (This
holds for every `p ≥ 1`.) -/
theorem iterate_step_two_variables_of_eq (hp : 1 ≤ p) {a b : ℂ} (h : ‖a‖ = ‖b‖)
    (h1 : norm2 ![a, b] = 1) (n : ℕ) : (step p)^[n] ![a, b] = ![a, b] := by
  sorry

/-- Two variables, `1 ≤ p < 2`, `|a| > |b|`: `𝒫_p^n φ₀ → (a / |a|) z₁` for
`φ₀(z) = a z₁ + b z₂`. -/
theorem tendsto_iterate_step_two_variables_left (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ}
    (h : ‖b‖ < ‖a‖) :
    Tendsto (fun n ↦ (step p)^[n] ![a, b]) atTop (𝓝 ![a / ‖a‖, 0]) := by
  sorry

/-- Two variables, `1 ≤ p < 2`, `|a| < |b|`: `𝒫_p^n φ₀ → (b / |b|) z₂` for
`φ₀(z) = a z₁ + b z₂`. -/
theorem tendsto_iterate_step_two_variables_right (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ}
    (h : ‖a‖ < ‖b‖) :
    Tendsto (fun n ↦ (step p)^[n] ![a, b]) atTop (𝓝 ![0, b / ‖b‖]) := by
  sorry

/-- **Question 4.1** (open; it is not used). For `1 ≤ p < 2` and `c₁ > c_j ≥ 0`, `j ≠ 1`, do the
iterates converge to `z₁`? -/
@[expose] def Question41 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ p → p < 2 → ∀ (c : Fin d → ℝ) (j₀ : Fin d), (∀ j, 0 ≤ c j) →
    (∀ j, j ≠ j₀ → c j < c j₀) → norm2 (fun j ↦ (c j : ℂ)) = 1 →
      Tendsto (fun n ↦ (step p)^[n] (fun j ↦ (c j : ℂ))) atTop (𝓝 (Pi.single j₀ (1 : ℂ)))

/-- What a positive answer to Question 4.1 gives about Conjecture 3.1: a Hilbert point `∑ c_j z_j`
with only one coefficient of largest modulus is a multiple of a variable. (The conjecture is false,
see `not_conjecture31`; the counterexample has two coefficients of largest modulus.) -/
theorem eq_zero_of_question41 (hQ : Question41) {d : ℕ} (hp : 1 ≤ p) (hp2 : p < 2) {c : Fin d → ℂ}
    (h : IsHilbertPoint (.ofReal p) (lin c)) {j₀ : Fin d} (hmax : ∀ j, j ≠ j₀ → ‖c j‖ < ‖c j₀‖)
    {j : Fin d} (hj : j ≠ j₀) : c j = 0 := by
  sorry

end HilbertPoints
