/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Basic
public import HilbertPoints.Torus.Nonvanishing

/-!
# Duality reformulation

Section 2 of the paper: Lemma 2.1, Theorem 2.2, Corollaries 2.3 and 2.5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {f φ : (ι → Circle) → ℂ}

/-- **Lemma 2.1** (Shapiro). For `1 ≤ p < ∞`, a nontrivial `φ ∈ H^p(𝕋^d)` and a subspace `Y` of
`L^p(𝕋^d)`: `‖φ‖_p ≤ ‖φ + f‖_p` for all `f ∈ Y` if and only if `⟨|φ|^{p-2} φ, f⟩ = 0` for all
`f ∈ Y`. (`Y` need not be closed.) -/
theorem lemma_2_1 [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0)
    (Y : Submodule ℂ (Lp ℂ p (haarT ι))) :
    (∀ f ∈ Y, eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + ⇑f) p (haarT ι)) ↔
      ∀ f ∈ Y, pairing (dualFun p.toReal φ) f = 0 := by
  sorry

/-- **Theorem 2.2 (a)**, and (1.3). For `1 ≤ p < ∞`, a nontrivial `φ ∈ H^p(𝕋^d)` is a Hilbert point
in `H^p(𝕋^d)` if and only if `P(|φ|^{p-2} φ) = l φ` for some `l > 0`. -/
theorem theorem_2_2_a (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔ ∃ l : ℝ, 0 < l ∧ IsRieszProj (dualFun p.toReal φ) fun z ↦ l * φ z := by
  sorry

/-- Being a Hilbert point does not depend on the values on a null set. -/
theorem IsHilbertPoint.congr_ae {ψ : (ι → Circle) → ℂ} (h : IsHilbertPoint p φ)
    (e : φ =ᵐ[haarT ι] ψ) : IsHilbertPoint p ψ := by
  sorry

/-- For `p < 2`, it is enough to have (1.1) for the analytic polynomials `f` with `⟨f, φ⟩ = 0`. -/
theorem isHilbertPoint_of_lt_two (hp : 1 ≤ p) (hp2 : p < 2) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, IsAnalytic c → pairing (trigPoly c) φ = 0 →
      eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + trigPoly c) p (haarT ι)) : IsHilbertPoint p φ := by
  sorry

/-- A Hilbert point in `H^p(𝕋^d)` is in `H²(𝕋^d)`. -/
theorem IsHilbertPoint.memHardy_two (hp : 1 ≤ p) (h : IsHilbertPoint p φ) : MemHardy 2 φ := by
  sorry

/-- A Hilbert point in `H^p(𝕋^d)` is in the dual space `(H^p(𝕋^d))*`. -/
theorem IsHilbertPoint.dualNorm_lt_top (hp : 1 ≤ p) (h : IsHilbertPoint p φ) :
    dualNorm p φ < ∞ := by
  sorry

/-- `H^p(𝕋^d) ∩ (H^p(𝕋^d))* ⊆ H²(𝕋^d)`. -/
theorem memHardy_two_of_dualNorm_lt_top (hp : 1 ≤ p) (hφ : MemHardy p φ) (h : dualNorm p φ < ∞) :
    MemHardy 2 φ := by
  sorry

/-- The remark after Theorem 2.2: if `φ ∈ H^p(𝕋^d)` is not in `H²(𝕋^d)`, then `‖φ‖_{(H^p)*} = ∞`, so
that both sides of the identity in Theorem 2.2 (b) are infinite. -/
theorem dualNorm_eq_top (hp : 1 ≤ p) (hφ : MemHardy p φ) (h2 : ¬ MemHardy 2 φ) :
    dualNorm p φ = ∞ := by
  sorry

/-- The relation `⟨f, φ⟩ = 0` at a Hilbert point `φ` in `H^p(𝕋^d)`, `1 ≤ p < ∞`, is the vanishing of
the functional `f ↦ ⟨f, |φ|^{p-2} φ⟩`, which is continuous on `H^p(𝕋^d)`. So the special definition
of the relation for `p < 2` is a posteriori obsolete. -/
theorem IsHilbertPoint.isOrthogonal_iff (hp : 1 ≤ p) (hpt : p ≠ ∞) (h : IsHilbertPoint p φ)
    (hf : MemHardy p f) : IsOrthogonal p f φ ↔ pairing f (dualFun p.toReal φ) = 0 := by
  sorry

/-- At a Hilbert point `φ` in `H^p(𝕋^d)` and for `f ∈ H^p(𝕋^d) ∩ H²(𝕋^d)`, the relation
`⟨f, φ⟩ = 0` is the usual one, for all `p ≥ 1`. -/
theorem IsHilbertPoint.isOrthogonal_iff_pairing (hp : 1 ≤ p) (h : IsHilbertPoint p φ)
    (hf : MemHardy p f) (hf2 : MemHardy 2 f) : IsOrthogonal p f φ ↔ pairing f φ = 0 := by
  sorry

/-- The norm (2.1) as a supremum over `H^p(𝕋^d)`, if `φ ∈ L^q(𝕋^d)`, `1/p + 1/q = 1`. -/
theorem dualNorm_eq_iSup_memHardy {q : ℝ≥0∞} [p.HolderConjugate q] (hφ : MemLp φ q (haarT ι)) :
    dualNorm p φ = ⨆ (g : (ι → Circle) → ℂ) (_ : MemHardy p g),
      ‖pairing g φ‖ₑ / eLpNorm g p (haarT ι) := by
  sorry

/-- **Theorem 2.2 (b).** For `1 ≤ p ≤ ∞`, a nontrivial `φ ∈ H^p(𝕋^d) ∩ H²(𝕋^d)` is a Hilbert point
in `H^p(𝕋^d)` if and only if `‖φ‖_{H^p} ‖φ‖_{(H^p)*} = ‖φ‖_{H²}²`. -/
theorem theorem_2_2_b (hp : 1 ≤ p) (hφ : MemHardy p φ) (hφ2 : MemHardy 2 φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔
      eLpNorm φ p (haarT ι) * dualNorm p φ = eLpNorm φ 2 (haarT ι) ^ 2 := by
  sorry

/-- **Corollary 2.3.** A nontrivial `φ ∈ H^p(𝕋^d)`, `1 ≤ p ≤ ∞`, is a Hilbert point in `H^p(𝕋^d)` if
and only if it is in `H²(𝕋^d) ∩ (H^p(𝕋^d))*` and the orthogonal projection
`P_φ f = ⟨f, φ⟩ / ‖φ‖₂² φ` is a contraction of `H^p(𝕋^d)`. The contraction is stated on
`H^p(𝕋^d) ∩ H²(𝕋^d)`, where the integral `⟨f, φ⟩` converges; this is `H^p(𝕋^d)` if `p ≥ 2` and it is
dense in it if `p < 2`. -/
theorem corollary_2_3 (hp : 1 ≤ p) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔ MemHardy 2 φ ∧ dualNorm p φ < ∞ ∧
      ∀ f, MemHardy p f → MemHardy 2 f →
        eLpNorm (lineProj φ f) p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  sorry

/-- All the nontrivial functions of `H²(𝕋^d)` are Hilbert points in `H²(𝕋^d)`. -/
theorem isHilbertPoint_two_iff : IsHilbertPoint 2 φ ↔ MemHardy 2 φ ∧ ¬ φ =ᵐ[haarT ι] 0 := by
  sorry

/-- The limit `p → ∞` in (1.1): a function of `H^∞(𝕋^d)` that is a Hilbert point in `H^p(𝕋^d)` for
all large `p < ∞` is a Hilbert point in `H^∞(𝕋^d)`. -/
theorem isHilbertPoint_top_of_eventually (hφ : MemHardy ∞ φ)
    (h : ∀ᶠ n : ℕ in atTop, IsHilbertPoint n φ) : IsHilbertPoint ∞ φ := by
  sorry

/-- **Corollary 2.5.** If `φ = C I` with a constant `C ≠ 0` and an inner function `I`, then `φ` is a
Hilbert point in `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem corollary_2_5 {I : (ι → Circle) → ℂ} (hI : IsInner I) {C : ℂ} (hC : C ≠ 0) (hp : 1 ≤ p) :
    IsHilbertPoint p fun z ↦ C * I z := by
  sorry

end HilbertPoints
