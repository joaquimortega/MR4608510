/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Average
public import HilbertPoints.Torus.Orthogonality

/-!
# Pairings, analytic polynomials and the Riesz projection

General facts for Section 2: the inner product `⟨f, g⟩` of functions of `L^p` and `L^q`,
approximation by analytic polynomials, and the Riesz projection.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p q : ℝ≥0∞} {f g φ ψ χ : (ι → Circle) → ℂ}

/-- Analytic polynomials are in all the Hardy spaces. -/
theorem memHardy_trigPoly {c : (ι →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c) (p : ℝ≥0∞) :
    MemHardy p (trigPoly c) := by
  sorry

/-- `H^q ⊆ H^p` for `p ≤ q`. -/
theorem MemHardy.mono_exponent (hf : MemHardy q f) (hpq : p ≤ q) : MemHardy p f := by
  sorry

/-- `H^p` is closed under sums, `p ≥ 1`. -/
theorem MemHardy.add (hp : 1 ≤ p) (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (f + g) := by
  sorry

/-- `H^p` is closed under multiplication by constants. -/
theorem MemHardy.const_mul (hf : MemHardy p f) (a : ℂ) : MemHardy p (fun z ↦ a * f z) := by
  sorry

/-- `H^p` is a class of functions modulo equality a.e. -/
theorem MemHardy.congr_ae (hf : MemHardy p f) (h : f =ᵐ[haarT ι] g) : MemHardy p g := by
  sorry

/-- The product of a function of `H^p` and an analytic polynomial is in `H^p`. -/
theorem MemHardy.mul_trigPoly (hp : 1 ≤ p) (hf : MemHardy p f) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : IsAnalytic c) : MemHardy p (fun z ↦ f z * trigPoly c z) := by
  sorry

/-- `⟨∑ c_α z^α, φ⟩ = ∑ c_α conj(φ̂(α))`. -/
theorem pairing_trigPoly (hφ : Integrable φ (haarT ι)) (c : (ι →₀ ℤ) →₀ ℂ) :
    pairing (trigPoly c) φ = c.sum fun α a ↦ a * conj (coeff φ α) := by
  sorry

/-- The Riesz projection is self-adjoint: `⟨g, ψ⟩ = ⟨g, P ψ⟩` for an analytic polynomial `g`. -/
theorem IsRieszProj.pairing_trigPoly (h : IsRieszProj ψ χ) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : IsAnalytic c) : pairing (trigPoly c) ψ = pairing (trigPoly c) χ := by
  sorry

/-- The Riesz projection of a function is determined almost everywhere. -/
theorem IsRieszProj.ae_eq {χ' : (ι → Circle) → ℂ} (h : IsRieszProj ψ χ) (h' : IsRieszProj ψ χ') :
    χ =ᵐ[haarT ι] χ' := by
  sorry

/-- The Riesz projection of `L²` onto `H²`. -/
theorem exists_isRieszProj (hψ : MemLp ψ 2 (haarT ι)) :
    ∃ χ, MemHardy 2 χ ∧ IsRieszProj ψ χ := by
  sorry

/-- Approximation by analytic polynomials, which do not depend on `p`. -/
theorem MemHardy.exists_tendsto (hf : MemHardy 1 f) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N, IsAnalytic (c N)) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
      (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
      (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  sorry

/-- The product of functions of `L^p` and `L^q`, `1/p + 1/q = 1`, is integrable. -/
theorem integrable_mul_conj [p.HolderConjugate q] (hf : MemLp f p (haarT ι))
    (hg : MemLp g q (haarT ι)) : Integrable (fun z ↦ f z * conj (g z)) (haarT ι) := by
  sorry

/-- Continuity of `f ↦ ⟨f, g⟩` in `L^p`, for `g ∈ L^q`. -/
theorem tendsto_pairing [p.HolderConjugate q] {F : ℕ → (ι → Circle) → ℂ}
    (hF : ∀ N, MemLp (F N) p (haarT ι)) (hf : MemLp f p (haarT ι))
    (h : Tendsto (fun N ↦ eLpNorm (f - F N) p (haarT ι)) atTop (𝓝 0))
    (hg : MemLp g q (haarT ι)) : Tendsto (fun N ↦ pairing (F N) g) atTop (𝓝 (pairing f g)) := by
  sorry

/-- If `ψ ∈ L^q`, `1/p + 1/q = 1`, and `P ψ ∈ L²`, then `⟨f, ψ⟩ = ⟨f, P ψ⟩` for `f ∈ H^p ∩ H²`. -/
theorem IsRieszProj.pairing_eq [p.HolderConjugate q] (hpt : p ≠ ∞) (h : IsRieszProj ψ χ)
    (hψ : MemLp ψ q (haarT ι)) (hχ : MemLp χ 2 (haarT ι)) (hf : MemHardy p f)
    (hf2 : MemHardy 2 f) : pairing f ψ = pairing f χ := by
  sorry

/-- If `φ ∈ L^p`, `1 ≤ p < ∞`, then `|φ|^{p-2} φ ∈ L^q`, `1/p + 1/q = 1`. -/
theorem memLp_dualFun [p.HolderConjugate q] (hpt : p ≠ ∞) (hφ : MemLp φ p (haarT ι)) :
    MemLp (dualFun p.toReal φ) q (haarT ι) := by
  sorry

/-- `⟨φ, |φ|^{p-2} φ⟩ = ‖φ‖_p^p`. -/
theorem pairing_dualFun (hp : 1 ≤ p) (hpt : p ≠ ∞) (φ : (ι → Circle) → ℂ) :
    pairing φ (dualFun p.toReal φ) = ((∫ z, ‖φ z‖ ^ p.toReal ∂haarT ι : ℝ) : ℂ) := by
  sorry

/-- `‖f‖_p → ‖f‖_∞` as `p → ∞`, on a space of mass `1`. -/
theorem tendsto_eLpNorm_atTop {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm f n μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  sorry

end HilbertPoints
