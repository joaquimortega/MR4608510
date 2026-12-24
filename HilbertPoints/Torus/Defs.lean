/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs

/-!
# Contractive projection sets: definitions

The definitions that the files of this folder need and that do not appear in the main results. They
are copied from `IdempotentHardy/Defs.lean` (MR4386412), like the rest of the folder.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace HilbertPoints

variable {ι : Type*}

/-! ### Contractive projection sets -/

/-- `Λ` is a contractive projection set for `L^p(𝕋^d)`: the operator `P_Λ`, which multiplies the
Fourier coefficients by the characteristic function of `Λ`, is a contraction of `L^p(𝕋^d)`. -/
def IsContractiveLp [Countable ι] (p : ℝ≥0∞) (Λ : Set (ι →₀ ℤ)) : Prop :=
  ∀ f, MemLp f p (haarT ι) → ∃ g, MemLp g p (haarT ι) ∧ coeff g = Λ.indicator (coeff f) ∧
    eLpNorm g p (haarT ι) ≤ eLpNorm f p (haarT ι)

/-- `Γ` is a contractive projection set for `H^p(𝕋^d)`: the operator `P_Γ`, which multiplies the
Fourier coefficients by the characteristic function of `Γ`, is a contraction of `H^p(𝕋^d)`. -/
def IsContractiveHp [Countable ι] (p : ℝ≥0∞) (Γ : Set (ι →₀ ℤ)) : Prop :=
  ∀ f, MemHardy p f → ∃ g, MemHardy p g ∧ coeff g = Γ.indicator (coeff f) ∧
    eLpNorm g p (haarT ι) ≤ eLpNorm f p (haarT ι)

/-- `Λ` is a coset in `ℤ^d`, that is a coset of a subgroup of `ℤ^d`. -/
def IsCoset (Λ : Set (ι →₀ ℤ)) : Prop :=
  ∃ (H : AddSubgroup (ι →₀ ℤ)) (γ : ι →₀ ℤ), Λ = {α | α - γ ∈ H}

/-- The operator that multiplies the coefficients of a trigonometric polynomial by `w`. -/
def multiplier (w : (ι →₀ ℤ) → ℂ) : ((ι →₀ ℤ) →₀ ℂ) →ₗ[ℂ] ((ι →₀ ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun α ↦ w α • Finsupp.lsingle α

end HilbertPoints
