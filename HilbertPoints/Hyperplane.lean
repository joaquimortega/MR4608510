/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Duality

/-!
# Supporting hyperplanes

Corollary 2.4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {φ : (ι → Circle) → ℂ}

/-- `T` is (the direction of) a supporting hyperplane at `φ` to the ball
`B_p = {f ∈ H^p(𝕋^d) : ‖f‖_p ≤ ‖φ‖_p}` of (1.2): `T` is a closed subspace of codimension one, and
the hyperplane `φ + T` does not meet the interior of `B_p`. -/
structure IsSupportingHyperplane [Fact (1 ≤ p)] (φ : (ι → Circle) → ℂ)
    (T : Submodule ℂ (hardySubmodule ι p)) : Prop where
  /-- The subspace is closed. -/
  isClosed : IsClosed (T : Set (hardySubmodule ι p))
  /-- The subspace has codimension one. -/
  isCoatom : IsCoatom T
  /-- The hyperplane does not meet the interior of the ball. -/
  norm_le : ∀ f ∈ T, eLpNorm φ p (haarT ι) ≤
    eLpNorm (φ + ⇑(f : Lp ℂ p (haarT ι))) p (haarT ι)

/-- The supporting hyperplane `T_p` is well defined for `1 ≤ p < ∞` (the paper has `1 < p < ∞`). -/
theorem existsUnique_isSupportingHyperplane [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    ∃! T : Submodule ℂ (hardySubmodule ι p), IsSupportingHyperplane φ T := by
  sorry

/-- The class in `L^p` of a function of `H^p`. -/
@[expose] def MemHardy.toHardy [Fact (1 ≤ p)] {f : (ι → Circle) → ℂ} (hf : MemHardy p f) :
    hardySubmodule ι p :=
  ⟨hf.memLp.toLp f, fun α hα ↦ by
    rw [coeff_congr hf.memLp.coeFn_toLp]; exact hf.coeff_eq_zero α hα⟩

/-- **Corollary 2.4.** Let `1 ≤ p < ∞` (the paper has `1 < p < ∞`) and let
`φ ∈ H²(𝕋^d) ∩ H^p(𝕋^d)` be nontrivial, with supporting hyperplanes `T_p` and `T_2`. Then
`φ` is a Hilbert point in `H^p(𝕋^d)` if and only if `T_p ∩ H²(𝕋^d) = T_2 ∩ H^p(𝕋^d)`. -/
theorem corollary_2_4 [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (hφ2 : MemHardy 2 φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) {Tp : Submodule ℂ (hardySubmodule ι p)}
    {T2 : Submodule ℂ (hardySubmodule ι 2)} (hTp : IsSupportingHyperplane φ Tp)
    (hT2 : IsSupportingHyperplane φ T2) :
    IsHilbertPoint p φ ↔ ∀ (f : (ι → Circle) → ℂ) (hf : MemHardy p f) (hf2 : MemHardy 2 f),
      hf.toHardy ∈ Tp ↔ hf2.toHardy ∈ T2 := by
  sorry

end HilbertPoints
