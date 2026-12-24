/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.DiscMeans

/-!
# A geometric comparison

Lemma 4.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The function `F_θ(x) = arg(1 + x e^{iθ}) - x arg(x + e^{iθ})` of the proof of Lemma 4.1 is
nonnegative for `x ≥ 1`, `0 < θ < π`. -/
theorem mul_arg_le_arg {x θ : ℝ} (hx : 1 ≤ x) (hθ : θ ∈ Ioo 0 Real.pi) :
    x * (x + Complex.exp (θ * Complex.I)).arg ≤ (1 + x * Complex.exp (θ * Complex.I)).arg := by
  sorry

/-- The comparison of the areas in the proof of Lemma 4.1, for a radial function `Φ`: for `x > 1`,
`∫_𝔻 Φ(|x + w|) dA(w) ≤ x ∫_{x-1 < |1 + x w|, |w| < 1} Φ(|1 + x w|) dA(w)`. -/
theorem lintegral_areaD_le {x : ℝ} (hx : 1 < x) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ ‖x + w‖ ∂areaD ≤
      ENNReal.ofReal x * ∫⁻ w in {w | x - 1 < ‖1 + x * w‖}, Φ ‖1 + x * w‖ ∂areaD := by
  sorry

/-- **Lemma 4.1.** If `1 ≤ p < ∞` and `a > b > 0`, then
`a ∫_𝕋 ∫_𝔻 |a w + b z + c|^{p-2} dA(w) dm₁(z) > b ∫_𝕋 ∫_𝔻 |a z + b w + c|^{p-2} dA(w) dm₁(z)`
for every complex number `c`. -/
theorem lemma_4_1 (hp : 1 ≤ p) {a b : ℝ} (hb : 0 < b) (hab : b < a) (c : ℂ) :
    b * discMean (p - 2) b a c < a * discMean (p - 2) a b c := by
  sorry

/-- Lemma 4.1 for the integrals of Theorem 1.2. -/
theorem mul_radialMean_lt [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c k‖ < ‖c j‖) :
    ‖c k‖ * radialMean (p - 2) c k < ‖c j‖ * radialMean (p - 2) c j := by
  sorry

end HilbertPoints
