/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Basic
import HilbertPoints.Torus.CircleUniqueness

/-!
# Functions of `H^1` vanish only on null sets

On the circle this is the uniqueness theorem of F. and M. Riesz. On the torus the paper quotes
Rudin's theorem that `log |f|` is integrable; here the set of zeros is shown to be invariant under
the rotations of each variable.

## Implementation notes

The uniqueness theorem on the circle is `ae_eq_zero_of_fourierCoeff_neg` on `UnitAddCircle`, moved
to `Circle` with `AddCircle.toCircle`, which maps the Haar measure to the Haar measure.

Copied from `IdempotentHardy/Nonvanishing.lean` (MR4386412), same author.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- `AddCircle.toCircle` maps the normalized Haar measure to the normalized Haar measure. -/
private theorem measurePreserving_toCircle :
    MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle) AddCircle.haarAddCircle
      (Measure.haarMeasure ⊤) := by
  have hc : Continuous (AddCircle.toCircle : UnitAddCircle → Circle) :=
    AddCircle.continuous_toCircle
  refine ⟨hc.measurable, ?_⟩
  have : IsProbabilityMeasure (Measure.map (AddCircle.toCircle : UnitAddCircle → Circle)
      AddCircle.haarAddCircle) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : (Measure.map (AddCircle.toCircle : UnitAddCircle → Circle)
      AddCircle.haarAddCircle).IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).surjective a
    rw [AddCircle.homeomorphCircle_apply] at hb
    rw [Measure.map_map (measurable_const_mul a) hc.measurable]
    have h : (a * ·) ∘ (AddCircle.toCircle : UnitAddCircle → Circle) =
        AddCircle.toCircle ∘ (b + ·) := by
      funext x
      simp [← hb, AddCircle.toCircle_add]
    rw [h, ← Measure.map_map hc.measurable (measurable_const_add b), map_add_left_eq_self]
  rw [Measure.haarMeasure_unique (Measure.map _ _)
    (⊤ : TopologicalSpace.PositiveCompacts Circle), TopologicalSpace.PositiveCompacts.coe_top,
    measure_univ, one_smul]

/-- An integrable function on the circle without Fourier coefficients of negative index is zero
almost everywhere or different from zero almost everywhere. -/
theorem ae_eq_zero_or_ae_ne_zero_circle {u : Circle → ℂ}
    (hu : Integrable u (Measure.haarMeasure ⊤))
    (h : ∀ n : ℕ, ∫ w, u w * (w : ℂ) ^ (n + 1) ∂Measure.haarMeasure ⊤ = 0) :
    (∀ᵐ w ∂Measure.haarMeasure ⊤, u w = 0) ∨ ∀ᵐ w ∂Measure.haarMeasure ⊤, u w ≠ 0 := by
  have hT : MeasurableEmbedding (AddCircle.toCircle : UnitAddCircle → Circle) := by
    have h := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).measurableEmbedding
    rwa [funext (AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ))] at h
  have hm := measurePreserving_toCircle
  have hae : ∀ P : Circle → Prop, (∀ᵐ w ∂Measure.haarMeasure ⊤, P w) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle, P (AddCircle.toCircle (t : UnitAddCircle)) := fun P ↦ by
    rw [← hm.map_eq, hT.ae_map_iff]
  by_cases h0 : ∀ᵐ w ∂Measure.haarMeasure ⊤, u w ≠ 0
  · exact .inr h0
  refine .inl ((hae _).2 ?_)
  refine ae_eq_zero_of_fourierCoeff_neg (u := u ∘ AddCircle.toCircle)
    (hm.integrable_comp_of_integrable hu) (fun n hn ↦ ?_) (fun h' ↦ h0 ((hae _).2 h'))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -n = k + 1 := ⟨(-n - 1).toNat, by omega⟩
  rw [← h k, ← hm.integral_comp hT]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, hk, smul_eq_mul, mul_comm, Circle.coe_zpow]
  norm_cast

/-- The normalized Haar measure of the circle is a probability measure. -/
private instance : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
  ⟨Measure.haarMeasure_self⟩

section Torus

variable {ι : Type*} [Countable ι] [DecidableEq ι]

/-- `(z, w) ↦ z δ_i(w)` maps `m ⊗ m₁` to `m`. -/
private theorem measurePreserving_rotate (i : ι) :
    MeasurePreserving (fun p : (ι → Circle) × Circle ↦ p.1 * Pi.mulSingle i p.2)
      ((haarT ι).prod (Measure.haarMeasure ⊤)) (haarT ι) := by
  have h1 : MeasurePreserving (fun p : Circle × (ι → Circle) ↦ (p.1, p.2 * Pi.mulSingle i p.1))
      ((Measure.haarMeasure ⊤).prod (haarT ι)) ((Measure.haarMeasure ⊤).prod (haarT ι)) :=
    (MeasurePreserving.id _).skew_product (g := fun w z ↦ z * Pi.mulSingle i w)
      (measurable_snd.mul ((continuous_mulSingle i).measurable.comp measurable_fst))
      (.of_forall fun w ↦ map_mul_right_eq_self (haarT ι) _)
  exact (measurePreserving_snd.comp h1).comp Measure.measurePreserving_swap

/-- The Fourier coefficient of a rotated function. -/
private theorem integral_rotate_mul_conj_mono (g : (ι → Circle) → ℂ) (β : ι →₀ ℤ) (i : ι)
    (w : Circle) : ∫ z, g (z * Pi.mulSingle i w) * conj (mono β z) ∂haarT ι =
      coeff g β * (w : ℂ) ^ β i := by
  have h := integral_mul_right_eq_self (μ := haarT ι)
    (fun z ↦ g z * conj (mono β z) * (w : ℂ) ^ β i) (Pi.mulSingle i w)
  rw [integral_mul_const, integral_mul_const] at h
  rw [coeff, ← h, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h1 : conj ((w : ℂ) ^ β i) * (w : ℂ) ^ β i = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, Circle.norm_coe]
    simp
  dsimp only
  rw [mono_apply_mul, mono_mulSingle, map_mul]
  linear_combination (-(g (z * Pi.mulSingle i w) * conj (mono β z))) * h1

/-- For a function of `H^1` and almost every `z`, the function `w ↦ g (z δ_i(w))` on the circle
is zero almost everywhere or different from zero almost everywhere. -/
private theorem ae_rotate_eq_zero_or_ne_zero {g : (ι → Circle) → ℂ} (hg : MemHardy 1 g)
    (i : ι) : ∀ᵐ z ∂haarT ι,
      (∀ᵐ w ∂Measure.haarMeasure ⊤, g (z * Pi.mulSingle i w) = 0) ∨
        ∀ᵐ w ∂Measure.haarMeasure ⊤, g (z * Pi.mulSingle i w) ≠ 0 := by
  have hgi : Integrable g (haarT ι) := hg.memLp.integrable le_rfl
  have hF : Integrable (fun p : (ι → Circle) × Circle ↦ g (p.1 * Pi.mulSingle i p.2))
      ((haarT ι).prod (Measure.haarMeasure ⊤)) :=
    (measurePreserving_rotate i).integrable_comp_of_integrable hgi
  have hFn : ∀ n : ℕ, Integrable (fun p : (ι → Circle) × Circle ↦
      g (p.1 * Pi.mulSingle i p.2) * (p.2 : ℂ) ^ (n + 1))
      ((haarT ι).prod (Measure.haarMeasure ⊤)) := fun n ↦
    hF.mul_bdd (c := 1)
      ((measurable_subtypeVal.comp measurable_snd).pow_const _).aestronglyMeasurable
      (.of_forall fun p ↦ by simp)
  have hzero : ∀ n : ℕ, ∀ᵐ z ∂haarT ι,
      ∫ w, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) ∂Measure.haarMeasure ⊤ = 0 := by
    intro n
    have hc : coeff (fun z ↦ ∫ w, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1)
        ∂Measure.haarMeasure ⊤) = coeff (0 : (ι → Circle) → ℂ) := by
      funext β
      have hint : Integrable (Function.uncurry fun (z : ι → Circle) (w : Circle) ↦
          g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) * conj (mono β z))
          ((haarT ι).prod (Measure.haarMeasure ⊤)) :=
        (hFn n).mul_bdd (c := 1) (Complex.continuous_conj.comp
          ((continuous_mono β).comp continuous_fst)).aestronglyMeasurable
          (.of_forall fun p ↦ by simp [norm_mono])
      have h0 : coeff (0 : (ι → Circle) → ℂ) β = 0 := by simp [coeff]
      rw [h0, coeff]
      simp_rw [← integral_mul_const]
      rw [integral_integral_swap hint]
      have hw : ∀ w : Circle, ∫ z, g (z * Pi.mulSingle i w) * (w : ℂ) ^ (n + 1) *
          conj (mono β z) ∂haarT ι = coeff g β * (w : ℂ) ^ (β i + (n + 1 : ℕ)) := fun w ↦ by
        simp_rw [mul_right_comm _ ((w : ℂ) ^ (n + 1))]
        rw [integral_mul_const, integral_rotate_mul_conj_mono, zpow_add₀ w.coe_ne_zero,
          zpow_natCast, mul_assoc]
      simp_rw [hw]
      rw [integral_const_mul]
      by_cases hβ : β ∈ cone ι
      · have := hβ i
        rw [integral_coe_zpow_haarMeasure, ite_eq_right (by omega), mul_zero]
      · rw [hg.coeff_eq_zero β hβ, zero_mul]
    filter_upwards [ae_eq_of_coeff_eq (hFn n).integral_prod_left (integrable_zero _ _ _) hc]
      with z hz using hz
  filter_upwards [ae_all_iff.2 hzero, hF.prod_right_ae] with z hz hzi
  exact ae_eq_zero_or_ae_ne_zero_circle hzi hz

omit [DecidableEq ι] in
/-- The zero set of a measurable function of `H^1` is null or has a null complement. -/
private theorem ae_eq_zero_or_ae_ne_zero_of_measurable {g : (ι → Circle) → ℂ}
    (hg : MemHardy 1 g) (hgm : Measurable g) :
    (∀ᵐ z ∂haarT ι, g z = 0) ∨ ∀ᵐ z ∂haarT ι, g z ≠ 0 := by
  classical
  set e : (ι → Circle) → ℂ := (g ⁻¹' {0}).indicator 1
  have hei : Integrable e (haarT ι) :=
    (integrable_const 1).indicator (hgm (measurableSet_singleton 0))
  have h1 : ∀ z, g z = 0 → e z = 1 := fun z hz ↦ indicator_of_mem (s := g ⁻¹' {0}) hz 1
  have h0 : ∀ z, g z ≠ 0 → e z = 0 := fun z hz ↦ indicator_of_notMem (s := g ⁻¹' {0}) hz 1
  have hcoeff : ∀ β : ι →₀ ℤ, β ≠ 0 → coeff e β = 0 := by
    intro β hβ
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hβ
    rw [Finsupp.zero_apply] at hi
    have hmp := measurePreserving_rotate (ι := ι) i
    have hint : Integrable (fun z ↦ e z * conj (mono β z)) (haarT ι) :=
      hei.mul_bdd (c := 1) (Complex.continuous_conj.comp (continuous_mono β)).aestronglyMeasurable
        (.of_forall fun z ↦ by simp [norm_mono])
    have hint' := hmp.integrable_comp_of_integrable hint
    have hmap := integral_map (μ := (haarT ι).prod (Measure.haarMeasure ⊤))
      hmp.measurable.aemeasurable (f := fun z ↦ e z * conj (mono β z))
      (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [coeff, hmap, integral_prod _ (by exact hint')]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_rotate_eq_zero_or_ne_zero hg i] with z hz
    obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ᵐ w ∂Measure.haarMeasure ⊤, e (z * Pi.mulSingle i w) = c := by
      rcases hz with hz | hz
      · exact ⟨1, hz.mono fun w hw ↦ h1 _ hw⟩
      · exact ⟨0, hz.mono fun w hw ↦ h0 _ hw⟩
    have : ∫ w, e (z * Pi.mulSingle i w) * conj (mono β (z * Pi.mulSingle i w))
        ∂Measure.haarMeasure ⊤ =
        ∫ w : Circle, c * conj (mono β z) * (w : ℂ) ^ (-β i) ∂Measure.haarMeasure ⊤ := by
      refine integral_congr_ae (hc.mono fun w hw ↦ ?_)
      dsimp only
      rw [hw, mono_apply_mul, mono_mulSingle, map_mul, ← mul_assoc, map_zpow₀,
        ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow']
    rw [this, integral_const_mul, integral_coe_zpow_haarMeasure, ite_eq_right (neg_ne_zero.2 hi),
      mul_zero]
    rfl
  have hconst : e =ᵐ[haarT ι] fun _ ↦ coeff e 0 := by
    refine ae_eq_of_coeff_eq hei (integrable_const _) (funext fun β ↦ ?_)
    by_cases hβ : β = 0
    · subst hβ
      simp [coeff, mono_zero]
    · rw [hcoeff β hβ]
      have hm := integral_mono (ι := ι) (-β)
      rw [ite_eq_right (neg_ne_zero.2 hβ)] at hm
      simp_rw [mono_neg] at hm
      rw [coeff, integral_const_mul, hm, mul_zero]
  obtain ⟨z₀, hz₀⟩ := hconst.exists
  by_cases hz : g z₀ = 0
  · refine .inl (hconst.mono fun z hz' ↦ ?_)
    by_contra h
    rw [h0 z h, ← hz₀, h1 z₀ hz] at hz'
    exact zero_ne_one hz'
  · refine .inr (hconst.mono fun z hz' h ↦ ?_)
    rw [h1 z h, ← hz₀, h0 z₀ hz] at hz'
    exact one_ne_zero hz'

end Torus

/-- A function of `H^1(𝕋^d)` that is not zero is different from zero almost everywhere. -/
theorem MemHardy.ae_ne_zero {ι : Type*} [Countable ι] {f : (ι → Circle) → ℂ} (hf : MemHardy 1 f)
    (h0 : ¬ f =ᵐ[haarT ι] 0) : ∀ᵐ z ∂haarT ι, f z ≠ 0 := by
  classical
  have hfm := hf.memLp.aestronglyMeasurable
  have hae : f =ᵐ[haarT ι] hfm.mk f := hfm.ae_eq_mk
  have hg : MemHardy 1 (hfm.mk f) :=
    ⟨hf.memLp.ae_eq hae, fun α hα ↦ by rw [← coeff_congr hae]; exact hf.coeff_eq_zero α hα⟩
  rcases ae_eq_zero_or_ae_ne_zero_of_measurable hg hfm.stronglyMeasurable_mk.measurable
    with h | h
  · exact absurd (hae.trans h) h0
  · filter_upwards [h, hae] with z hz hz'
    rwa [hz']

end HilbertPoints
