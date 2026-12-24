/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.DiscMeans

/-!
# Comparison of the integrals of Theorem 1.2

Lemmas 3.1 and 3.3.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The strict mean value inequality for `|z + c|^q`, `q > 0`, on a circle centred at `0`. -/
theorem norm_rpow_lt_integral_haarC {q R : ℝ} (hq : 0 < q) (hR : 0 < R) (c : ℂ) :
    ‖c‖ ^ q < ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC := by
  sorry

/-- The integral means of the subharmonic function `|z + c|^q`, `q > 0`, increase with the
radius. -/
theorem integral_haarC_mono {q R S : ℝ} (hq : 0 < q) (hR : 0 ≤ R) (hRS : R ≤ S) (c : ℂ) :
    ∫ z : Circle, ‖(R : ℂ) * z + c‖ ^ q ∂haarC ≤ ∫ z : Circle, ‖(S : ℂ) * z + c‖ ^ q ∂haarC := by
  sorry

/-- (3.9): `|a w + b| < |a + b w|` in the unit disc, for `a > b > 0`. -/
theorem norm_mul_add_lt {a b : ℝ} (hb : 0 < b) (hab : b < a) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖a * w + b‖ < ‖a + b * w‖ := by
  sorry

/-- **Lemma 3.1.** If `2 < p < ∞` and `a > b > 0`, then
`∫_𝕋 ∫_𝔻 |a w + b z + c|^{p-2} dA(w) dm₁(z) < ∫_𝕋 ∫_𝔻 |a z + b w + c|^{p-2} dA(w) dm₁(z)`
for every complex number `c`. -/
theorem lemma_3_1 (hp : 2 < p) {a b : ℝ} (hb : 0 < b) (hab : b < a) (c : ℂ) :
    discMean (p - 2) a b c < discMean (p - 2) b a c := by
  sorry

/-- Lemma 3.1 for the integrals of Theorem 1.2: the larger coefficient has the smaller integral,
`p > 2`. -/
theorem radialMean_lt [DecidableEq ι]
    (hp : 2 < p) {c : ι → ℂ} {j k : ι} (hk : c k ≠ 0) (h : ‖c k‖ < ‖c j‖) :
    radialMean (p - 2) c j < radialMean (p - 2) c k := by
  sorry

/-- **Lemma 3.3.** If `1 ≤ p < 2` and `φ(z) = a z₁ + b z₂` with `a > b > 0`, then
`∫₀¹ ∫ |φ₁(z, r)|^{p-2} dm₂(z) 2r dr > ∫₀¹ ∫ |φ₂(z, r)|^{p-2} dm₂(z) 2r dr`. -/
theorem lemma_3_3 (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    radialMean (p - 2) ![(a : ℂ), b] 1 < radialMean (p - 2) ![(a : ℂ), b] 0 := by
  sorry

end HilbertPoints
