/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Basic

/-!
# Averages over translations

For a probability measure `ν` on the torus the operator `f ↦ ∫ f(ζ z) dν(ζ)` is a contraction of
`L^p` and multiplies the Fourier coefficients by those of `ν`. This is used for the annihilator of a
subgroup, formula (2.2), and for the Fejér kernels, which give the density of the polynomials in
`H^p`. It follows that contractive projection sets can be tested with polynomials.

## Implementation notes

`eLpNorm` is infinite for functions that are not a.e. strongly measurable, so the average is first
shown to be a.e. strongly measurable. In `exists_multiplier_of_trigPoly` the bound `‖w α‖ ≤ C` on
`S` is only needed for `p = ∞`, and there it is read off from the hypothesis on monomials
(`norm_le_of_trigPoly_multiplier`), with `(ENNReal.ofReal C).toReal = max C 0` as constant; the case
`p < ∞` uses the hypothesis directly. The two operator characterizations share one construction on a
subspace of `L^p`.

Copied from `IdempotentHardy/Average.lean` (MR4386412), same author; numbers of formulas and
theorems refer to that paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞}

/-- The Fourier coefficients of a sum of two functions of `L^p`, `p ≥ 1`. -/
theorem coeff_Lp_add [Fact (1 ≤ p)] (f g : Lp ℂ p (haarT ι)) (α : ι →₀ ℤ) :
    coeff (f + g : Lp ℂ p (haarT ι)) α = coeff f α + coeff g α := by
  have hi (f : Lp ℂ p (haarT ι)) : Integrable (fun z ↦ f z * conj (mono α z)) (haarT ι) :=
    ((Lp.memLp f).integrable Fact.out).mul_bdd (c := 1)
      (Complex.continuous_conj.comp (continuous_mono α)).aestronglyMeasurable
      (.of_forall fun z ↦ by simp [norm_mono])
  rw [coeff_congr (Lp.coeFn_add f g)]
  simp only [coeff, Pi.add_apply, add_mul]
  exact integral_add (hi f) (hi g)

/-- The Fourier coefficients of a multiple of a function of `L^p`. -/
theorem coeff_Lp_smul (c : ℂ) (f : Lp ℂ p (haarT ι)) (α : ι →₀ ℤ) :
    coeff (c • f : Lp ℂ p (haarT ι)) α = c * coeff f α := by
  rw [coeff_congr (Lp.coeFn_smul c f)]
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- `H^p(𝕋^d)` as a subspace of `L^p(𝕋^d)`. -/
@[expose] def hardySubmodule (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (haarT ι)) where
  carrier := {f | ∀ α ∉ cone ι, coeff f α = 0}
  add_mem' hf hg α hα := by rw [coeff_Lp_add, hf α hα, hg α hα, add_zero]
  zero_mem' α _ := by
    rw [← zero_smul ℂ (0 : Lp ℂ p (haarT ι)), coeff_Lp_smul, zero_mul]
  smul_mem' c f hf α hα := by rw [coeff_Lp_smul, hf α hα, mul_zero]

/-- The average `∫ f(ζ z) dν(ζ)` of the translates of `f`. -/
@[expose] def average (ν : Measure (ι → Circle)) (f : (ι → Circle) → ℂ) (z : ι → Circle) : ℂ :=
  ∫ ζ, f (ζ * z) ∂ν

/-- The product `(ζ, z) ↦ ζ z` maps `ν ⊗ m` to the Haar measure `m`. -/
private theorem measurePreserving_mul_haarT (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : (ι → Circle) × (ι → Circle) ↦ x.1 * x.2) (ν.prod (haarT ι))
      (haarT ι) :=
  measurePreserving_snd.comp (measurePreserving_prod_mul ν (haarT ι))

/-- A property that holds a.e. holds at `ζ z` for a.e. `z` and `ν`-a.e. `ζ`. -/
private theorem ae_ae_mul (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {P : (ι → Circle) → Prop} (h : ∀ᵐ x ∂haarT ι, P x) : ∀ᵐ z ∂haarT ι, ∀ᵐ ζ ∂ν, P (ζ * z) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae <|
      (measurePreserving_mul_haarT ν).quasiMeasurePreserving.ae h

/-- The averages of two functions that are a.e. equal are a.e. equal. -/
private theorem average_congr_ae (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {f g : (ι → Circle) → ℂ} (h : f =ᵐ[haarT ι] g) : average ν f =ᵐ[haarT ι] average ν g :=
  (ae_ae_mul ν h).mono fun _ hz ↦ integral_congr_ae hz

/-- The average of an a.e. strongly measurable function is a.e. strongly measurable. -/
private theorem aestronglyMeasurable_average (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {f : (ι → Circle) → ℂ} (hf : AEStronglyMeasurable f (haarT ι)) :
    AEStronglyMeasurable (average ν f) (haarT ι) := by
  have hg : StronglyMeasurable (average ν (hf.mk f)) :=
    StronglyMeasurable.integral_prod_right
      (f := fun z ζ : ι → Circle ↦ hf.mk f (ζ * z))
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_snd.mul measurable_fst))
  exact hg.aestronglyMeasurable.congr (average_congr_ae ν hf.ae_eq_mk).symm

/-- Minkowski's inequality for the average. -/
theorem eLpNorm_average_le (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    {f : (ι → Circle) → ℂ} (hf : AEStronglyMeasurable f (haarT ι)) :
    eLpNorm (average ν f) p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  rw [eLpNorm_congr_ae (average_congr_ae ν hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk]
  have hgz (z : ι → Circle) : AEStronglyMeasurable (fun ζ ↦ g (ζ * z)) ν :=
    (hg.comp_measurable (measurable_mul_const z)).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_average ν hg.aestronglyMeasurable),
      eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_ae_mul ν (ae_le_eLpNormEssSup (f := g) (μ := haarT ι))] with z hz
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    exact (lintegral_mono_ae hz).trans (by simp)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpt (z : ι → Circle) :
      ‖average ν g z‖ₑ ^ p.toReal ≤ ∫⁻ ζ, ‖g (ζ * z)‖ₑ ^ p.toReal ∂ν := by
    have h : ‖average ν g z‖ₑ ≤ eLpNorm (fun ζ ↦ g (ζ * z)) p ν := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm (hgz z)]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp
    refine (ENNReal.rpow_le_rpow h hr.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hgz z), one_div,
      ENNReal.rpow_inv_rpow hr.ne']
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (aestronglyMeasurable_average ν hg.aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_lintegral_swap]
  · simp [lintegral_mul_left_eq_self (μ := haarT ι) (fun x ↦ ‖g x‖ₑ ^ p.toReal)]
  · exact ((hg.comp_measurable (measurable_snd.mul measurable_fst)).eNorm.pow_const
      _).aemeasurable

/-- The average of a function of `L^p`, `p ≥ 1`, is in `L^p`. -/
theorem memLp_average (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) : MemLp (average ν f) p (haarT ι) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((eLpNorm_average_le ν hp hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top)

/-- The average multiplies the Fourier coefficients of `f` by those of `ν`. -/
theorem coeff_average (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) (α : ι →₀ ℤ) :
    coeff (average ν f) α = (∫ ζ, mono α ζ ∂ν) * coeff f α := by
  have hmul (ζ z : ι → Circle) : conj (mono α z) = mono α ζ * conj (mono α (ζ * z)) := by
    rw [mono_apply_mul, map_mul, ← mul_assoc, Complex.mul_conj', norm_mono]
    simp
  have hint : Integrable (Function.uncurry fun z ζ : ι → Circle ↦ f (ζ * z) * conj (mono α z))
      ((haarT ι).prod ν) := by
    have h : Integrable (fun x : (ι → Circle) × (ι → Circle) ↦ f (x.1 * x.2))
        (ν.prod (haarT ι)) := (measurePreserving_mul_haarT ν).integrable_comp_of_integrable hf
    exact h.swap.mul_bdd (c := 1)
      (Complex.continuous_conj.comp
        ((continuous_mono α).comp continuous_fst)).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [norm_mono])
  have hinner (ζ : ι → Circle) :
      ∫ z, f (ζ * z) * conj (mono α z) ∂haarT ι = mono α ζ * coeff f α := by
    have h (z : ι → Circle) : f (ζ * z) * conj (mono α z) =
        mono α ζ * (f (ζ * z) * conj (mono α (ζ * z))) := by
      rw [hmul ζ z, mul_left_comm]
    simp only [h]
    rw [integral_const_mul,
      integral_mul_left_eq_self (μ := haarT ι) (fun x ↦ f x * conj (mono α x)) ζ, coeff]
  simp only [coeff, average, ← integral_mul_const]
  rw [integral_integral_swap hint]
  simp only [hinner, integral_mul_const, coeff]

/-- The box of the frequencies with support in `s` and values in `[0, N]`. -/
private def fejerBox (s : Finset ι) (N : ℕ) : Finset (ι →₀ ℤ) :=
  s.finsupp fun _ ↦ Finset.Icc 0 (N : ℤ)

/-- The measure `|∑_{β ∈ B} z^β|² / #B` times the Haar measure. -/
private def fejerMeasure (B : Finset (ι →₀ ℤ)) : Measure (ι → Circle) :=
  (haarT ι).withDensity fun z ↦ ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card)

open Classical in
/-- The Fourier coefficient of `fejerMeasure B` at `α` is the proportion of the `β ∈ B` with
`β + α ∈ B`. -/
private theorem integral_mono_fejerMeasure (B : Finset (ι →₀ ℤ)) (α : ι →₀ ℤ) :
    ∫ z, mono α z ∂fejerMeasure B = (B.filter fun β ↦ β + α ∈ B).card / B.card := by
  have hcont : Continuous fun z ↦ ∑ β ∈ B, mono β z :=
    continuous_finsetSum _ fun β _ ↦ continuous_mono β
  have h (z : ι → Circle) : (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card : ℝ) • mono α z =
      (∑ β ∈ B, ∑ β' ∈ B, mono (β - β' + α) z) / B.card := by
    have h2 : ∑ β ∈ B, ∑ β' ∈ B, mono (β - β' + α) z =
        (∑ β ∈ B, mono β z) * conj (∑ β ∈ B, mono β z) * mono α z := by
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun β' _ ↦ by rw [mono_add, mono_sub]
    rw [h2, Complex.mul_conj', Complex.real_smul]
    push_cast
    ring
  have hint (γ : ι →₀ ℤ) : Integrable (mono γ) (haarT ι) :=
    (continuous_mono γ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : Measurable fun z ↦ ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card) :=
    ((hcont.norm.pow 2).div_const _).measurable.ennreal_ofReal
  have htr (z : ι → Circle) :
      (ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card)).toReal =
        ‖∑ β ∈ B, mono β z‖ ^ 2 / B.card := ENNReal.toReal_ofReal (by positivity)
  rw [fejerMeasure,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [htr, h]
  rw [integral_div, integral_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun β' _ ↦ hint _,
    Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_finsetSum _ fun β' _ ↦ hint _]
  have h0 (β' : ι →₀ ℤ) : β - β' + α = 0 ↔ β + α = β' := by
    rw [sub_add_eq_add_sub, sub_eq_zero]
  simp only [integral_mono, h0, Finset.sum_ite_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `fejerMeasure B` is a probability measure if `B` is not empty. -/
private theorem isProbabilityMeasure_fejerMeasure {B : Finset (ι →₀ ℤ)} (hB : B.Nonempty) :
    IsProbabilityMeasure (fejerMeasure B) := by
  classical
  have h := integral_mono_fejerMeasure B 0
  simp only [mono_zero, add_zero, Finset.filter_mem_eq_inter, Finset.inter_self,
    integral_const, Complex.real_smul, mul_one] at h
  rw [div_self (by exact_mod_cast hB.card_pos.ne')] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 (by exact_mod_cast h)⟩

/-- Only the differences of elements of `B` are frequencies of `fejerMeasure B`. -/
private theorem finite_support_fejerMeasure (B : Finset (ι →₀ ℤ)) :
    {α | ∫ z, mono α z ∂fejerMeasure B ≠ 0}.Finite := by
  classical
  refine ((B ×ˢ B).image fun x ↦ x.2 - x.1).finite_toSet.subset fun α hα ↦ ?_
  rw [mem_ofPred_eq, integral_mono_fejerMeasure] at hα
  obtain ⟨β, hβ⟩ : (B.filter fun β ↦ β + α ∈ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    simp [h] at hα
  rw [Finset.mem_filter] at hβ
  exact Finset.mem_image.2 ⟨(β, β + α), Finset.mem_product.2 hβ, add_sub_cancel_left β α⟩

open Classical in
omit [Countable ι] in
/-- The number of `β` in the box with `β + α` in the box. -/
private theorem card_filter_fejerBox {s : Finset ι} {N : ℕ} {α : ι →₀ ℤ} (hs : α.support ⊆ s) :
    ((fejerBox s N).filter fun β ↦ β + α ∈ fejerBox s N).card =
      ∏ i ∈ s, (N + 1 - (α i).natAbs) := by
  have h : ((fejerBox s N).filter fun β ↦ β + α ∈ fejerBox s N) =
      s.finsupp fun i ↦ Finset.Icc (max 0 (-α i)) (min (N : ℤ) (N - α i)) := by
    ext β
    have hsupp : β.support ⊆ s → (β + α).support ⊆ s := fun hβ ↦
      Finsupp.support_add.trans (Finset.union_subset hβ hs)
    simp only [fejerBox, Finset.mem_filter, Finset.mem_finsupp_iff, Finset.mem_Icc,
      Finsupp.add_apply]
    constructor
    · rintro ⟨⟨hβ, h1⟩, -, h2⟩
      refine ⟨hβ, fun i hi ↦ ?_⟩
      have := h1 i hi
      have := h2 i hi
      omega
    · rintro ⟨hβ, h1⟩
      refine ⟨⟨hβ, fun i hi ↦ ?_⟩, hsupp hβ, fun i hi ↦ ?_⟩ <;>
      · have := h1 i hi
        omega
  rw [h, Finset.card_finsupp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

omit [Countable ι] in
/-- The box has `(N + 1)^{#s}` points. -/
private theorem card_fejerBox (s : Finset ι) (N : ℕ) : (fejerBox s N).card = (N + 1) ^ s.card := by
  rw [fejerBox, Finset.card_finsupp, Finset.prod_const, Int.card_Icc]
  congr 1

/-- The Fejér kernels: probability measures with finitely many nonzero Fourier coefficients that
converge to `1`. -/
theorem exists_fejer (ι : Type*) [Countable ι] : ∃ ν : ℕ → Measure (ι → Circle),
    (∀ N, IsProbabilityMeasure (ν N)) ∧ (∀ N, {α | ∫ ζ, mono α ζ ∂ν N ≠ 0}.Finite) ∧
    ∀ α, Tendsto (fun N ↦ ∫ ζ, mono α ζ ∂ν N) atTop (𝓝 1) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let s (N : ℕ) : Finset ι := (Finset.range N).preimage e he.injOn
  let B (N : ℕ) := fejerBox (s N) N
  have hB (N : ℕ) : (B N).Nonempty := by
    rw [← Finset.card_pos, card_fejerBox]
    positivity
  refine ⟨fun N ↦ fejerMeasure (B N), fun N ↦ isProbabilityMeasure_fejerMeasure (hB N),
    fun N ↦ finite_support_fejerMeasure (B N), fun α ↦ ?_⟩
  classical
  have hlim : Tendsto (fun N : ℕ ↦ ∏ i ∈ α.support, (1 - ((α i).natAbs : ℂ) / (N + 1)))
      atTop (𝓝 (∏ _i ∈ α.support, (1 - 0))) := by
    refine tendsto_finsetProd _ fun i _ ↦ tendsto_const_nhds.sub ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul ((α i).natAbs : ℂ)
    simpa [div_eq_mul_inv] using this
  rw [sub_zero, Finset.prod_const_one] at hlim
  refine hlim.congr' ?_
  have hs : ∀ᶠ N in atTop, α.support ⊆ s N := by
    filter_upwards [eventually_gt_atTop (α.support.sup e)] with N hN i hi
    simpa [s] using (Finset.le_sup hi).trans_lt hN
  have hle : ∀ᶠ N in atTop, ∀ i ∈ α.support, (α i).natAbs ≤ N := by
    rw [eventually_all_finset]
    exact fun i _ ↦ eventually_ge_atTop _
  filter_upwards [hs, hle] with N hsN hN
  have hN' (i : ι) : (α i).natAbs ≤ N := by
    by_cases hi : i ∈ α.support
    · exact hN i hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  rw [integral_mono_fejerMeasure]
  simp only [B]
  rw [card_filter_fejerBox hsN, card_fejerBox, ← Finset.prod_const, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_subset_one_on_sdiff hsN (fun i hi ↦ ?_) fun i _ ↦ ?_
  · rw [Finset.mem_sdiff, Finsupp.notMem_support_iff] at hi
    simp [hi.2, hN1]
  · rw [Nat.cast_sub (le_add_right (hN' i))]
    push_cast
    field_simp

/-- A continuous function on the torus is in every `L^p`. -/
private theorem memLp_of_continuous {F : (ι → Circle) → ℂ} (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (haarT ι) :=
  hF.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- A function bounded by `C` has `L^p` norm at most `C` on the torus. -/
private theorem eLpNorm_le_of_bound {F : (ι → Circle) → ℂ} (hF : Continuous F) {C : ℝ}
    (h : ∀ z, ‖F z‖ ≤ C) (p : ℝ≥0∞) : eLpNorm F p (haarT ι) ≤ ENNReal.ofReal C := by
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := haarT ι) hF.aestronglyMeasurable
    (.of_forall h)

/-- The polynomial whose coefficients are those of the average of `h` is that average. -/
private theorem average_ae_eq_trigPoly (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {h : (ι → Circle) → ℂ} (hh : Integrable h (haarT ι)) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : ∀ α, c α = (∫ ζ, mono α ζ ∂ν) * coeff h α) :
    average ν h =ᵐ[haarT ι] trigPoly c := by
  refine ae_eq_of_coeff_eq ?_ ((memLp_of_continuous (continuous_trigPoly c) 1).integrable
    le_rfl) (funext fun α ↦ ?_)
  · exact (memLp_average ν le_rfl (memLp_one_iff_integrable.2 hh)).integrable le_rfl
  · rw [coeff_average ν hh, coeff_trigPoly, hc]

/-- Polynomials whose coefficients are bounded multiples `m N` of those of `q`, with `m N → 1`,
converge to `q` in `L^p`. -/
private theorem tendsto_eLpNorm_trigPoly_sub (q : (ι →₀ ℤ) →₀ ℂ)
    (c : ℕ → (ι →₀ ℤ) →₀ ℂ) (m : ℕ → (ι →₀ ℤ) → ℂ)
    (hm : ∀ α, Tendsto (fun N ↦ m N α) atTop (𝓝 1)) (hc : ∀ N α, c N α = m N α * q α)
    (p : ℝ≥0∞) :
    Tendsto (fun N ↦ eLpNorm (trigPoly q - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0) := by
  have hb : Tendsto (fun N ↦ ∑ α ∈ q.support, ‖q α - m N α * q α‖) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := q.support)]
    refine tendsto_finsetSum _ fun α _ ↦ ?_
    have h := (tendsto_const_nhds (x := q α)).sub ((hm α).mul_const (q α))
    rw [one_mul, sub_self] at h
    simpa using h.norm
  have h0 := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun N ↦ ?_
  refine eLpNorm_le_of_bound ((continuous_trigPoly q).sub (continuous_trigPoly _))
    (fun z ↦ ?_) p
  have hsub : (c N).support ⊆ q.support := fun α hα ↦ by
    rw [Finsupp.mem_support_iff, hc] at hα
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hα)
  have h : trigPoly q z - trigPoly (c N) z =
      ∑ α ∈ q.support, (q α - m N α * q α) * mono α z := by
    rw [trigPoly, trigPoly, Finsupp.sum, Finsupp.sum_of_support_subset _ hsub _ (by simp),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hc, sub_mul]
  rw [Pi.sub_apply, h]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun α _ ↦ by
    rw [norm_mul, norm_mono, mul_one])

/-- The trigonometric polynomials are dense in `L^p` for `p < ∞`. -/
private theorem exists_trigPoly_eLpNorm_sub_le {f : (ι → Circle) → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p (haarT ι)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ q : (ι →₀ ℤ) →₀ ℂ, eLpNorm (f - trigPoly q) p (haarT ι) ≤ δ + δ := by
  obtain ⟨F, hF, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp_top hδ
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hδ)
  obtain ⟨q, hq⟩ := exists_trigPoly_near F.continuous (ε := d) (by exact_mod_cast hd0)
  refine ⟨q, ?_⟩
  rw [← sub_add_sub_cancel f F]
  refine (eLpNorm_add_le hp).trans (add_le_add hF ?_)
  refine (eLpNorm_le_of_bound (F.continuous.sub (continuous_trigPoly q))
    (fun z ↦ (hq z).le) p).trans ?_
  simpa using hd.le

/-- The Fejér means of an integrable function, as averages for probability measures `ν N`: they are
trigonometric polynomials with coefficients `∫ z^α dν_N · f̂(α)`.
See `exists_trigPoly_tendsto`. -/
theorem exists_average_tendsto {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) :
    ∃ (ν : ℕ → Measure (ι → Circle)) (c : ℕ → (ι →₀ ℤ) →₀ ℂ), (∀ N, IsProbabilityMeasure (ν N)) ∧
      (∀ N, average (ν N) f =ᵐ[haarT ι] trigPoly (c N)) ∧
      (∀ N α, c N α = (∫ ζ, mono α ζ ∂ν N) * coeff f α) ∧
      (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
        (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
        (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  obtain ⟨ν, hν, hfin, hlim⟩ := exists_fejer ι
  let c (N : ℕ) : (ι →₀ ℤ) →₀ ℂ :=
    Finsupp.onFinset (hfin N).toFinset (fun α ↦ (∫ ζ, mono α ζ ∂ν N) * coeff f α)
      fun α hα ↦ (hfin N).mem_toFinset.2 (left_ne_zero_of_mul hα)
  have hc (N : ℕ) (α : ι →₀ ℤ) : c N α = (∫ ζ, mono α ζ ∂ν N) * coeff f α := rfl
  have hav (N : ℕ) : average (ν N) f =ᵐ[haarT ι] trigPoly (c N) :=
    average_ae_eq_trigPoly (ν N) hf (hc N)
  refine ⟨ν, c, hν, hav, hc, fun α ↦ ?_, fun p hp hfp ↦ ?_⟩
  · simpa [hc] using (hlim α).mul_const (coeff f α)
  refine ⟨fun N ↦ ?_, fun hp_top ↦ ?_⟩
  · rw [← eLpNorm_congr_ae (hav N)]
    exact eLpNorm_average_le (ν N) hp hfp.aestronglyMeasurable
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set δ := ε / 6 with hδdef
  have hδ : δ ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
  obtain ⟨q, hq⟩ := exists_trigPoly_eLpNorm_sub_le hp hp_top hfp hδ
  have hqint : Integrable (trigPoly q) (haarT ι) :=
    (memLp_of_continuous (continuous_trigPoly q) 1).integrable le_rfl
  let r (N : ℕ) : (ι →₀ ℤ) →₀ ℂ :=
    Finsupp.onFinset (hfin N).toFinset (fun α ↦ (∫ ζ, mono α ζ ∂ν N) * q α)
      fun α hα ↦ (hfin N).mem_toFinset.2 (left_ne_zero_of_mul hα)
  have hr := tendsto_eLpNorm_trigPoly_sub q r (fun N α ↦ ∫ ζ, mono α ζ ∂ν N) hlim
    (fun _ _ ↦ rfl) p
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hr (δ + δ) (pos_iff_ne_zero.2 (by simp [hδ]))]
    with N hN
  -- `r N - c N` is the average of `q - f`
  have h3 : eLpNorm (trigPoly (r N) - trigPoly (c N)) p (haarT ι) ≤ δ + δ := by
    have hav' : average (ν N) (trigPoly q - f) =ᵐ[haarT ι] trigPoly (r N - c N) := by
      refine average_ae_eq_trigPoly (ν N) (hqint.sub hf) fun α ↦ ?_
      rw [coeff_sub hqint hf, Finsupp.sub_apply, Pi.sub_apply, coeff_trigPoly, mul_sub, hc]
      rfl
    have heq : trigPoly (r N) - trigPoly (c N) = trigPoly (r N - c N) :=
      funext fun z ↦ (trigPoly_sub _ _ z).symm
    rw [heq, ← eLpNorm_congr_ae hav']
    refine (eLpNorm_average_le (ν N) hp (hqint.sub hf).aestronglyMeasurable).trans ?_
    rwa [eLpNorm_sub_comm]
  have hsplit : f - trigPoly (c N) = (f - trigPoly q) + ((trigPoly q - trigPoly (r N)) +
      (trigPoly (r N) - trigPoly (c N))) := by abel
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans ((add_le_add hq ((eLpNorm_add_le hp).trans
    (add_le_add hN h3))).trans_eq ?_)
  have h6 : δ + δ + (δ + δ + (δ + δ)) = 6 * δ := by ring
  rw [h6, hδdef, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- The Fejér means of an integrable function: polynomials with frequencies in the spectrum of `f`
whose coefficients converge to those of `f`. If `f` is in `L^p`, their norms are at most `‖f‖_p`,
and they converge to `f` in `L^p` if `p < ∞`. The polynomials do not depend on `p`. -/
theorem exists_trigPoly_tendsto {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N α, coeff f α = 0 → c N α = 0) ∧
      (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
        (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
        (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  obtain ⟨ν, c, -, -, hc, hlim, h⟩ := exists_average_tendsto hf
  exact ⟨c, fun N α h0 ↦ by rw [hc, h0, mul_zero], hlim, h⟩

omit [Countable ι] in
/-- The coefficients of `multiplier w c` are those of `c` multiplied by `w`. -/
theorem multiplier_apply {ι : Type*} (w : (ι →₀ ℤ) → ℂ) (c : (ι →₀ ℤ) →₀ ℂ) (α : ι →₀ ℤ) :
    multiplier w c α = w α * c α := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, mul_add, hf, hg]
  | single β a =>
    classical
    simp only [multiplier, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
      Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

omit [Countable ι] in
/-- A multiplier does not enlarge the support. -/
private theorem support_multiplier_subset (w : (ι →₀ ℤ) → ℂ) (c : (ι →₀ ℤ) →₀ ℂ) :
    (multiplier w c).support ⊆ c.support := fun α hα ↦ by
  rw [Finsupp.mem_support_iff, multiplier_apply] at hα
  exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hα)

/-- The `L^2` norm of a trigonometric polynomial, by Parseval's formula. -/
private theorem eLpNorm_two_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) :
    eLpNorm (trigPoly c) 2 (haarT ι) =
      ENNReal.ofReal ((∑ α ∈ c.support, ‖c α‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
  rw [(memLp_of_continuous (continuous_trigPoly c) 2).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top, ← integral_norm_sq_trigPoly]
  simp

/-- A multiplier bounded by `K` on `S` is bounded by `K` on the polynomials with frequencies in
`S`, in `L^2`. -/
private theorem eLpNorm_two_multiplier_le {S : Set (ι →₀ ℤ)} {w : (ι →₀ ℤ) → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ α ∈ S, ‖w α‖ ≤ K) (c : (ι →₀ ℤ) →₀ ℂ)
    (hc : (c.support : Set (ι →₀ ℤ)) ⊆ S) :
    eLpNorm (trigPoly (multiplier w c)) 2 (haarT ι) ≤
      ENNReal.ofReal K * eLpNorm (trigPoly c) 2 (haarT ι) := by
  rw [eLpNorm_two_trigPoly, eLpNorm_two_trigPoly, ← ENNReal.ofReal_mul hK]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK2 : K = (K ^ 2) ^ (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK]
    norm_num
  conv_rhs => rw [hK2]
  rw [← Real.mul_rpow (sq_nonneg K) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [Finset.sum_subset (support_multiplier_subset w c) fun α _ hα ↦ by
    rw [Finsupp.notMem_support_iff.1 hα, norm_zero, zero_pow two_ne_zero], Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [multiplier_apply, norm_mul, mul_pow]
  gcongr
  exact hw α (hc hα)

/-- Convergence in `L^p`, `p ≥ 1`, implies convergence of the Fourier coefficients. -/
private theorem tendsto_coeff {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → (ι → Circle) → ℂ}
    {g : (ι → Circle) → ℂ} (hF : ∀ N, MemLp (F N) p (haarT ι)) (hg : MemLp g p (haarT ι))
    (h : Tendsto (fun N ↦ eLpNorm (F N - g) p (haarT ι)) atTop (𝓝 0)) (α : ι →₀ ℤ) :
    Tendsto (fun N ↦ coeff (F N) α) atTop (𝓝 (coeff g α)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  have hi : Integrable (F N - g) (haarT ι) := ((hF N).sub hg).integrable hp
  rw [← Pi.sub_apply, ← coeff_sub ((hF N).integrable hp) (hg.integrable hp)]
  refine (norm_coeff_le _ α).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono ((hF N).sub hg).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

/-- The multiplier in `L^q`, `q < ∞`: the images of polynomials `trigPoly (c N) → f` converge in
`L^q`, to a function with the right Fourier coefficients. -/
private theorem exists_multiplier_limit {q : ℝ≥0∞} (hq : 1 ≤ q) {S : Set (ι →₀ ℤ)}
    {w : (ι →₀ ℤ) → ℂ} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) q (haarT ι) ≤ K * eLpNorm (trigPoly c) q (haarT ι))
    {f : (ι → Circle) → ℂ} {c : ℕ → (ι →₀ ℤ) →₀ ℂ}
    (hcS : ∀ N, ((c N).support : Set (ι →₀ ℤ)) ⊆ S)
    (hlim : ∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α)))
    (hconv : Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) q (haarT ι)) atTop (𝓝 0)) :
    ∃ g, MemLp g q (haarT ι) ∧ (∀ α, coeff g α = w α * coeff f α) ∧
      Tendsto (fun N ↦ eLpNorm (trigPoly (multiplier w (c N)) - g) q (haarT ι)) atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hF (N : ℕ) : MemLp (trigPoly (multiplier w (c N))) q (haarT ι) :=
    memLp_of_continuous (continuous_trigPoly _) q
  have hdiff (M N : ℕ) : eLpNorm (trigPoly (multiplier w (c M)) - trigPoly (multiplier w (c N)))
      q (haarT ι) ≤ K * (eLpNorm (f - trigPoly (c M)) q (haarT ι) +
        eLpNorm (f - trigPoly (c N)) q (haarT ι)) := by
    have hsub (a b : (ι →₀ ℤ) →₀ ℂ) : trigPoly a - trigPoly b = trigPoly (a - b) :=
      funext fun z ↦ (trigPoly_sub a b z).symm
    have hsupp : ((c M - c N).support : Set (ι →₀ ℤ)) ⊆ S := by
      classical
      refine (Finset.coe_subset.2 Finsupp.support_sub).trans ?_
      rw [Finset.coe_union]
      exact union_subset (hcS M) (hcS N)
    rw [hsub, ← map_sub]
    refine (h _ hsupp).trans ?_
    gcongr
    rw [← hsub, ← sub_sub_sub_cancel_left (trigPoly (c N)) (trigPoly (c M)) f,
      add_comm (eLpNorm _ _ _)]
    exact eLpNorm_sub_le hq
  have hcauchy : CauchySeq fun N ↦ (hF N).toLp _ := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have h0 := ENNReal.Tendsto.const_mul hconv (.inr hK)
    rw [mul_zero] at h0
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (h0.eventually_lt_const (ENNReal.half_pos hε.ne'))
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    rw [Lp.edist_toLp_toLp]
    refine (hdiff M N).trans_lt ?_
    rw [mul_add, ← ENNReal.add_halves ε]
    exact ENNReal.add_lt_add (hN₀ M hM) (hN₀ N hN)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg : MemLp G q (haarT ι) := Lp.memLp G
  have htend : Tendsto (fun N ↦ eLpNorm (trigPoly (multiplier w (c N)) - ⇑G) q (haarT ι))
      atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG
    exact hG.congr fun N ↦ eLpNorm_congr_ae ((hF N).coeFn_toLp.sub .rfl)
  refine ⟨⇑G, hg, fun α ↦ ?_, htend⟩
  refine tendsto_nhds_unique (tendsto_coeff hq hF hg htend α) ?_
  simp only [coeff_trigPoly, multiplier_apply]
  exact (hlim α).const_mul (w α)

/-- A bound of a multiplier in `L^∞` on the polynomials with frequencies in `S` bounds its values
on `S`, by testing with monomials. -/
private theorem norm_le_of_trigPoly_multiplier {S : Set (ι →₀ ℤ)} {w : (ι →₀ ℤ) → ℂ} {K : ℝ≥0∞}
    (hK : K ≠ ∞)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) ∞ (haarT ι) ≤ K * eLpNorm (trigPoly c) ∞ (haarT ι))
    {α : ι →₀ ℤ} (hα : α ∈ S) : ‖w α‖ ≤ K.toReal := by
  have h1 := h (Finsupp.single α 1) (by
    refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
    simpa using hα)
  have hm : multiplier w (Finsupp.single α 1) = Finsupp.single α (w α) := by simp [multiplier]
  have hmono : eLpNorm (mono α) ∞ (haarT ι) = 1 := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ (1 : ℂ)) (continuous_mono α).aestronglyMeasurable
      aestronglyMeasurable_const (.of_forall fun z ↦ by simp [norm_mono]),
      eLpNorm_const _ ENNReal.top_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  have hs (a : ℂ) : trigPoly (Finsupp.single α a) = a • mono α :=
    funext fun z ↦ trigPoly_single α a z
  rw [hm, hs, hs, eLpNorm_const_smul, eLpNorm_const_smul, hmono, eNorm_one, mul_one,
    mul_one, mul_one] at h1
  simpa using ENNReal.toReal_mono hK h1

/-- A multiplier that is bounded on the polynomials with frequencies in `S` extends to the functions
of `L^p` with spectrum in `S`, with the same bound; also for `p = ∞`. -/
theorem exists_multiplier_of_trigPoly (hp : 1 ≤ p) (S : Set (ι →₀ ℤ)) (w : (ι →₀ ℤ) → ℂ) (C : ℝ)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) p (haarT ι) ≤
        ENNReal.ofReal C * eLpNorm (trigPoly c) p (haarT ι))
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) (hS : ∀ α ∉ S, coeff f α = 0) :
    ∃ g, MemLp g p (haarT ι) ∧ (∀ α, coeff g α = w α * coeff f α) ∧
      eLpNorm g p (haarT ι) ≤ ENNReal.ofReal C * eLpNorm f p (haarT ι) := by
  obtain ⟨c, hc0, hlim, hnorm⟩ := exists_trigPoly_tendsto (hf.integrable hp)
  obtain ⟨hle, hconv⟩ := hnorm p hp hf
  have hcS (N : ℕ) : ((c N).support : Set (ι →₀ ℤ)) ⊆ S := fun α hα ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.1 hα (hc0 N α (hS α h))
  set K := ENNReal.ofReal C
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  rcases ne_or_eq p ∞ with hp_top | rfl
  · obtain ⟨g, hg, hcoeff, htend⟩ :=
      exists_multiplier_limit hp hK h hcS hlim (hconv hp_top)
    refine ⟨g, hg, hcoeff, ?_⟩
    have h0 := htend.add_const (K * eLpNorm f p (haarT ι))
    rw [zero_add] at h0
    refine ge_of_tendsto' h0 fun N ↦ ?_
    have hsplit : g = (g - trigPoly (multiplier w (c N))) + trigPoly (multiplier w (c N)) :=
      (sub_add_cancel _ _).symm
    conv_lhs => rw [hsplit]
    refine (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_sub_comm _ _ _ _).le ?_)
    exact (h _ (hcS N)).trans (mul_le_mul_right (hle N) K)
  -- `p = ∞`: the same polynomials in `L^2`, with Parseval's formula
  have hw : ∀ α ∈ S, ‖w α‖ ≤ K.toReal := fun α ↦ norm_le_of_trigPoly_multiplier hK h
  have hf2 : MemLp f 2 (haarT ι) := hf.mono_exponent le_top
  obtain ⟨g, hg, hcoeff, htend⟩ := exists_multiplier_limit (q := 2) one_le_two hK
    (fun d hd ↦ by
      simpa only [ENNReal.ofReal_toReal hK] using
        eLpNorm_two_multiplier_le ENNReal.toReal_nonneg hw d hd)
    hcS hlim ((hnorm 2 one_le_two hf2).2 ENNReal.ofNat_ne_top)
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend).exists_seq_tendsto_ae
  have hb : ∀ᵐ z ∂haarT ι, ∀ k, ‖trigPoly (multiplier w (c (ns k))) z‖ₑ ≤
      K * eLpNorm f ∞ (haarT ι) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h1 := (h _ (hcS (ns k))).trans (mul_le_mul_right (hle (ns k)) K)
    rw [eLpNorm_exponent_top (continuous_trigPoly _).aestronglyMeasurable] at h1
    exact ae_le_eLpNormEssSup.mono fun z hz ↦ hz.trans h1
  have hgle : eLpNorm g ∞ (haarT ι) ≤ K * eLpNorm f ∞ (haarT ι) := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hae, hb] with z hz hz'
    exact le_of_tendsto' hz.eNorm hz'
  refine ⟨g, ?_, hcoeff, hgle⟩
  exact (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
    (hgle.trans_lt (ENNReal.mul_lt_top hK.lt_top hf.eLpNorm_lt_top))

open Classical in
omit [Countable ι] in
/-- The multiplier by the indicator of `Λ` is the restriction of the coefficients to `Λ`. -/
private theorem multiplier_indicator (Λ : Set (ι →₀ ℤ)) (c : (ι →₀ ℤ) →₀ ℂ) :
    multiplier (Λ.indicator 1) c = c.filter (· ∈ Λ) := by
  refine Finsupp.ext fun α ↦ ?_
  rw [multiplier_apply, Finsupp.filter_apply]
  by_cases hα : α ∈ Λ <;> simp [hα]

/-- A function whose coefficients are those of `trigPoly c` restricted to `Λ` is the restricted
polynomial. -/
private theorem ae_eq_trigPoly_of_coeff_eq {g : (ι → Circle) → ℂ} (hg : Integrable g (haarT ι))
    {c : (ι →₀ ℤ) →₀ ℂ} (h : coeff g = coeff (trigPoly c)) : g =ᵐ[haarT ι] trigPoly c :=
  ae_eq_of_coeff_eq hg ((memLp_of_continuous (continuous_trigPoly c) 1).integrable le_rfl) h

open Classical in
/-- The coefficients of the restricted polynomial. -/
private theorem coeff_trigPoly_filter (Λ : Set (ι →₀ ℤ)) (c : (ι →₀ ℤ) →₀ ℂ) :
    coeff (trigPoly (c.filter (· ∈ Λ))) = Λ.indicator (coeff (trigPoly c)) := by
  rw [coeff_trigPoly, coeff_trigPoly]
  funext α
  rw [Finsupp.filter_apply, Set.indicator_apply]

/-- The indicator multiplier applied to a function of `L^p` with spectrum in `S`, if `P_Λ` is
contractive on the polynomials with frequencies in `S`. -/
private theorem exists_indicator_of_trigPoly (hp : 1 ≤ p) (S Λ : Set (ι →₀ ℤ))
    [DecidablePred (· ∈ Λ)]
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (c.filter (· ∈ Λ))) p (haarT ι) ≤ eLpNorm (trigPoly c) p (haarT ι))
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) (hS : ∀ α ∉ S, coeff f α = 0) :
    ∃ g, MemLp g p (haarT ι) ∧ coeff g = Λ.indicator (coeff f) ∧
      eLpNorm g p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  classical
  obtain ⟨g, hg, hcoeff, hle⟩ := exists_multiplier_of_trigPoly hp S (Λ.indicator 1) 1
    (fun c hc ↦ by
      rw [multiplier_indicator, ENNReal.ofReal_one, one_mul]
      convert h c hc) hf hS
  refine ⟨g, hg, funext fun α ↦ ?_, by simpa using hle⟩
  rw [hcoeff]
  by_cases hα : α ∈ Λ <;> simp [hα]

open Classical in
/-- `Λ` is a contractive projection set for `L^p(𝕋^d)` if and only if `P_Λ` is contractive on the
trigonometric polynomials. -/
theorem isContractiveLp_iff_trigPoly (hp : 1 ≤ p) (Λ : Set (ι →₀ ℤ)) :
    IsContractiveLp p Λ ↔ ∀ c : (ι →₀ ℤ) →₀ ℂ,
      eLpNorm (trigPoly (c.filter (· ∈ Λ))) p (haarT ι) ≤ eLpNorm (trigPoly c) p (haarT ι) := by
  refine ⟨fun h c ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨g, hg, hcoeff, hle⟩ := h _ (memLp_of_continuous (continuous_trigPoly c) p)
    rwa [eLpNorm_congr_ae (ae_eq_trigPoly_of_coeff_eq (hg.integrable hp)
      (hcoeff.trans (coeff_trigPoly_filter Λ c).symm))] at hle
  · exact exists_indicator_of_trigPoly hp univ Λ (fun c _ ↦ h c) hf (by simp)

open Classical in
/-- `Γ` is a contractive projection set for `H^p(𝕋^d)` if and only if `P_Γ` is contractive on the
polynomials. -/
theorem isContractiveHp_iff_trigPoly (hp : 1 ≤ p) (Γ : Set (ι →₀ ℤ)) :
    IsContractiveHp p Γ ↔ ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ cone ι →
      eLpNorm (trigPoly (c.filter (· ∈ Γ))) p (haarT ι) ≤ eLpNorm (trigPoly c) p (haarT ι) := by
  refine ⟨fun h c hc ↦ ?_, fun h f hf ↦ ?_⟩
  · have hmem : MemHardy p (trigPoly c) :=
      ⟨memLp_of_continuous (continuous_trigPoly c) p, fun α hα ↦ by
        rw [coeff_trigPoly]
        exact Finsupp.notMem_support_iff.1 fun h' ↦ hα (hc h')⟩
    obtain ⟨g, hg, hcoeff, hle⟩ := h _ hmem
    rwa [eLpNorm_congr_ae (ae_eq_trigPoly_of_coeff_eq (hg.memLp.integrable hp)
      (hcoeff.trans (coeff_trigPoly_filter Γ c).symm))] at hle
  · obtain ⟨g, hg, hcoeff, hle⟩ := exists_indicator_of_trigPoly hp (cone ι) Γ h hf.memLp
      hf.coeff_eq_zero
    refine ⟨g, ⟨hg, fun α hα ↦ ?_⟩, hcoeff, hle⟩
    simp [hcoeff, hf.coeff_eq_zero α hα]

/-- An element of `L^p`, `p ≥ 1`, is determined by its Fourier coefficients. -/
private theorem Lp_ext_coeff [Fact (1 ≤ p)] {F G : Lp ℂ p (haarT ι)} (h : coeff F = coeff G) :
    F = G :=
  Lp.ext <| ae_eq_of_coeff_eq ((Lp.memLp F).integrable Fact.out)
    ((Lp.memLp G).integrable Fact.out) h

/-- A choice of a map of a subspace of `L^p` to itself that multiplies the coefficients by the
indicator of `Λ` and does not increase the norm is a linear contraction. -/
private theorem exists_operator [Fact (1 ≤ p)] (Λ : Set (ι →₀ ℤ))
    (V : Submodule ℂ (Lp ℂ p (haarT ι)))
    (h : ∀ F : V, ∃ G : V, coeff (G : Lp ℂ p (haarT ι)) =
      Λ.indicator (coeff (F : Lp ℂ p (haarT ι))) ∧ ‖G‖ ≤ ‖F‖) :
    ∃ T : V →L[ℂ] V, ‖T‖ ≤ 1 ∧
      ∀ F, coeff (T F : Lp ℂ p (haarT ι)) = Λ.indicator (coeff (F : Lp ℂ p (haarT ι))) := by
  choose T hT hle using h
  have hext (F G : V) (hFG : coeff (F : Lp ℂ p (haarT ι)) = coeff (G : Lp ℂ p (haarT ι))) :
      F = G := Subtype.ext (Lp_ext_coeff hFG)
  have hadd (F G : V) : T (F + G) = T F + T G := by
    refine hext _ _ (funext fun α ↦ ?_)
    rw [Submodule.coe_add, coeff_Lp_add, hT, hT, hT, Submodule.coe_add]
    by_cases hα : α ∈ Λ
    · simp only [Set.indicator_of_mem hα]
      exact coeff_Lp_add _ _ _
    · simp only [Set.indicator_of_notMem hα, add_zero]
  have hsmul (a : ℂ) (F : V) : T (a • F) = a • T F := by
    refine hext _ _ (funext fun α ↦ ?_)
    rw [Submodule.coe_smul, coeff_Lp_smul, hT, hT, Submodule.coe_smul]
    by_cases hα : α ∈ Λ
    · simp only [Set.indicator_of_mem hα]
      exact coeff_Lp_smul _ _ _
    · simp only [Set.indicator_of_notMem hα, mul_zero]
  let L : V →ₗ[ℂ] V := ⟨⟨T, hadd⟩, hsmul⟩
  have hL (F : V) : ‖L F‖ ≤ 1 * ‖F‖ := (hle F).trans_eq (one_mul _).symm
  exact ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, hT⟩

/-- The norms of two elements of `L^p` compare as the `eLpNorm`s of the functions. -/
private theorem Lp_norm_le_iff (F G : Lp ℂ p (haarT ι)) :
    ‖F‖ ≤ ‖G‖ ↔ eLpNorm F p (haarT ι) ≤ eLpNorm G p (haarT ι) := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top F) (Lp.eLpNorm_ne_top G)

/-- `Λ` is a contractive projection set for `L^p(𝕋^d)` if and only if there is a linear operator of
norm at most one on `L^p(𝕋^d)` that acts as `P_Λ` on the Fourier coefficients. -/
theorem isContractiveLp_iff_operator [Fact (1 ≤ p)] (Λ : Set (ι →₀ ℤ)) :
    IsContractiveLp p Λ ↔ ∃ T : Lp ℂ p (haarT ι) →L[ℂ] Lp ℂ p (haarT ι), ‖T‖ ≤ 1 ∧
      ∀ f, coeff (T f) = Λ.indicator (coeff f) := by
  refine ⟨fun h ↦ ?_, fun ⟨T, hT, hcoeff⟩ f hf ↦ ?_⟩
  · have hV (F : (⊤ : Submodule ℂ (Lp ℂ p (haarT ι)))) :
        ∃ G : (⊤ : Submodule ℂ (Lp ℂ p (haarT ι))), coeff (G : Lp ℂ p (haarT ι)) =
          Λ.indicator (coeff (F : Lp ℂ p (haarT ι))) ∧ ‖G‖ ≤ ‖F‖ := by
      obtain ⟨g, hg, hcoeff, hle⟩ := h _ (Lp.memLp (F : Lp ℂ p (haarT ι)))
      refine ⟨⟨hg.toLp g, trivial⟩, (coeff_congr hg.coeFn_toLp).trans hcoeff, ?_⟩
      change ‖hg.toLp g‖ ≤ ‖(F : Lp ℂ p (haarT ι))‖
      refine (Lp_norm_le_iff _ _).2 ?_
      rwa [eLpNorm_congr_ae hg.coeFn_toLp]
    obtain ⟨T, hT, hcoeff⟩ := exists_operator Λ ⊤ hV
    let e : Lp ℂ p (haarT ι) →L[ℂ] (⊤ : Submodule ℂ (Lp ℂ p (haarT ι))) :=
      (ContinuousLinearMap.id ℂ _).codRestrict ⊤ fun _ ↦ trivial
    refine ⟨(⊤ : Submodule ℂ (Lp ℂ p (haarT ι))).subtypeL.comp (T.comp e), ?_,
      fun F ↦ hcoeff (e F)⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
    exact T.le_of_opNorm_le hT (e F)
  · have hle : ‖T (hf.toLp f)‖ ≤ ‖hf.toLp f‖ := by
      simpa using T.le_of_opNorm_le hT (hf.toLp f)
    refine ⟨T (hf.toLp f), Lp.memLp _, ?_, ?_⟩
    · rw [hcoeff, coeff_congr hf.coeFn_toLp]
    · rw [← eLpNorm_congr_ae hf.coeFn_toLp]
      exact (Lp_norm_le_iff _ _).1 hle

/-- `Γ` is a contractive projection set for `H^p(𝕋^d)` if and only if there is a linear operator of
norm at most one on `H^p(𝕋^d)` that acts as `P_Γ` on the Fourier coefficients. -/
theorem isContractiveHp_iff_operator [Fact (1 ≤ p)] (Γ : Set (ι →₀ ℤ)) :
    IsContractiveHp p Γ ↔ ∃ T : hardySubmodule ι p →L[ℂ] hardySubmodule ι p, ‖T‖ ≤ 1 ∧
      ∀ f, coeff (T f : Lp ℂ p (haarT ι)) = Γ.indicator (coeff (f : Lp ℂ p (haarT ι))) := by
  refine ⟨fun h ↦ exists_operator Γ _ fun F ↦ ?_, fun ⟨T, hT, hcoeff⟩ f hf ↦ ?_⟩
  · obtain ⟨g, hg, hcoeff, hle⟩ := h _ ⟨Lp.memLp (F : Lp ℂ p (haarT ι)), F.property⟩
    have hg' : coeff (hg.memLp.toLp g) = coeff g := coeff_congr hg.memLp.coeFn_toLp
    refine ⟨⟨hg.memLp.toLp g, fun α hα ↦ ?_⟩, hg'.trans hcoeff, ?_⟩
    · rw [hg']
      exact hg.coeff_eq_zero α hα
    change ‖hg.memLp.toLp g‖ ≤ ‖(F : Lp ℂ p (haarT ι))‖
    refine (Lp_norm_le_iff _ _).2 ?_
    rwa [eLpNorm_congr_ae hg.memLp.coeFn_toLp]
  · have hf' : coeff (hf.memLp.toLp f) = coeff f := coeff_congr hf.memLp.coeFn_toLp
    let F : hardySubmodule ι p := ⟨hf.memLp.toLp f, fun α hα ↦ by
      rw [hf']
      exact hf.coeff_eq_zero α hα⟩
    have hle : ‖(T F : Lp ℂ p (haarT ι))‖ ≤ ‖(F : Lp ℂ p (haarT ι))‖ := by
      simpa using T.le_of_opNorm_le hT F
    refine ⟨(T F : Lp ℂ p (haarT ι)), ⟨Lp.memLp _, (T F).property⟩, ?_, ?_⟩
    · rw [hcoeff, hf']
    · rw [← eLpNorm_congr_ae hf.memLp.coeFn_toLp]
      exact (Lp_norm_le_iff _ _).1 hle

/-- A function with spectrum in the cone is moved by `P_Λ` as by `P_{Λ ∩ cone}`, into `H^p`. -/
private theorem memHardy_of_coeff_eq_indicator {f g : (ι → Circle) → ℂ} {Λ : Set (ι →₀ ℤ)}
    (hf : MemHardy p f) (hg : MemLp g p (haarT ι)) (h : coeff g = Λ.indicator (coeff f)) :
    MemHardy p g :=
  ⟨hg, fun α hα ↦ by simp [h, hf.coeff_eq_zero α hα]⟩

/-- A contractive projection set for `L^p` restricts to one for `H^p`. -/
theorem IsContractiveLp.inter_cone {Λ : Set (ι →₀ ℤ)} (h : IsContractiveLp p Λ) :
    IsContractiveHp p (Λ ∩ cone ι) := by
  intro f hf
  obtain ⟨g, hg, hcoeff, hle⟩ := h f hf.memLp
  refine ⟨g, memHardy_of_coeff_eq_indicator hf hg hcoeff, hcoeff.trans (funext fun α ↦ ?_), hle⟩
  by_cases hα : α ∈ cone ι
  · by_cases hΛ : α ∈ Λ <;> simp [hα, hΛ]
  · have h0 (s : Set (ι →₀ ℤ)) : s.indicator (coeff f) α = 0 :=
      Set.indicator_apply_eq_zero.2 fun _ ↦ hf.coeff_eq_zero α hα
    rw [h0, h0]

/-- Every set is a contractive projection set for `L^2`. -/
theorem isContractiveLp_two (Λ : Set (ι →₀ ℤ)) : IsContractiveLp 2 Λ := by
  classical
  refine (isContractiveLp_iff_trigPoly one_le_two Λ).2 fun c ↦ ?_
  have h := eLpNorm_two_multiplier_le (S := univ) (w := Λ.indicator 1) zero_le_one
    (fun α _ ↦ by by_cases hα : α ∈ Λ <;> simp [hα]) c (subset_univ _)
  rwa [multiplier_indicator, ENNReal.ofReal_one, one_mul] at h

/-- Every set is a contractive projection set for `H^2`. -/
theorem isContractiveHp_two (Γ : Set (ι →₀ ℤ)) : IsContractiveHp 2 Γ := by
  intro f hf
  obtain ⟨g, hg, hcoeff, hle⟩ := isContractiveLp_two Γ f hf.memLp
  exact ⟨g, memHardy_of_coeff_eq_indicator hf hg hcoeff, hcoeff, hle⟩

end HilbertPoints
