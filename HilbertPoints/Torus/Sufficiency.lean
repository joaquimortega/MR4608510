/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Average

/-!
# Cosets are contractive projection sets for `L^p`

The first half of Theorem 1.1, formula (2.2), and Examples 2.1 and 2.2.

Copied from `IdempotentHardy/Sufficiency.lean` (MR4386412), same author; numbers of formulas and
theorems refer to that paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} {p : ℝ≥0∞}

/-- The annihilator `H^⊥ = {z ∈ 𝕋^d : z^α = 1 for every α ∈ H}` of a subgroup `H` of `ℤ^d`. -/
@[expose] def annihilator (H : AddSubgroup (ι →₀ ℤ)) : Subgroup (ι → Circle) where
  carrier := {z | ∀ α ∈ H, mono α z = 1}
  mul_mem' hz hw α hα := by rw [mono_apply_mul, hz α hα, hw α hα, one_mul]
  one_mem' α _ := mono_apply_one α
  inv_mem' {z} hz α hα := by
    have h := mono_apply_mul α z z⁻¹
    rwa [mul_inv_cancel, mono_apply_one, hz α hα, one_mul, eq_comm] at h

/-- The annihilator of a subgroup is closed. -/
theorem isClosed_annihilator (H : AddSubgroup (ι →₀ ℤ)) :
    IsClosed (annihilator H : Set (ι → Circle)) := by
  have h : (annihilator H : Set (ι → Circle)) = ⋂ α ∈ H, {z | mono α z = 1} := by
    ext z
    simp [annihilator]
  rw [h]
  exact isClosed_biInter fun α _ ↦ isClosed_eq (continuous_mono α) continuous_const

instance (H : AddSubgroup (ι →₀ ℤ)) : CompactSpace (annihilator H) :=
  isCompact_iff_compactSpace.mp (isClosed_annihilator H).isCompact

/-- The embedding `ℚ/ℤ → ℝ/ℤ`. -/
private def ratCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
    exact ⟨1, by simp⟩)

/-- The map `ℚ/ℤ → ℝ/ℤ` is injective. -/
private theorem ratCircle_injective : Function.Injective ratCircle := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Rat.coe_castHom] at hn ⊢
    exact_mod_cast hn

/-- A character of `ℤ^d`, with values in `ℝ/ℤ`, is evaluation of monomials at a point. -/
private theorem mono_toCircle (ψ : (ι →₀ ℤ) →+ AddCircle (1 : ℝ)) (β : ι →₀ ℤ) :
    mono β (fun i ↦ AddCircle.toCircle (ψ (Finsupp.single i 1))) =
      (AddCircle.toCircle (ψ β) : ℂ) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [mono_zero, AddCircle.toCircle_zero]
  | add a b ha hb =>
    rw [mono_add, ha, hb, map_add, AddCircle.toCircle_add, Circle.coe_mul]
  | single i n =>
    have h : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by simp
    rw [mono_single, h, map_zsmul, AddCircle.toCircle_zsmul, Circle.coe_zpow]

/-- The annihilator separates the points of `ℤ^d / H`. -/
theorem exists_mem_annihilator_mono_ne_one {H : AddSubgroup (ι →₀ ℤ)} {α : ι →₀ ℤ} (hα : α ∉ H) :
    ∃ ζ ∈ annihilator H, mono α ζ ≠ 1 := by
  have h0 : (α : (ι →₀ ℤ) ⧸ H) ≠ 0 := fun h ↦ hα ((QuotientAddGroup.eq_zero_iff _).mp h)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h0
  set ψ : (ι →₀ ℤ) →+ AddCircle (1 : ℝ) := ratCircle.comp (c.comp (QuotientAddGroup.mk' H))
  refine ⟨fun i ↦ AddCircle.toCircle (ψ (Finsupp.single i 1)), fun β hβ ↦ ?_, fun h ↦ ?_⟩
  · have : ψ β = 0 := by
      have : (β : (ι →₀ ℤ) ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hβ
      change ratCircle (c (β : (ι →₀ ℤ) ⧸ H)) = 0
      rw [this, map_zero, map_zero]
    rw [mono_toCircle, this, AddCircle.toCircle_zero, Circle.coe_one]
  · rw [mono_toCircle, Circle.coe_eq_one, ← AddCircle.toCircle_zero] at h
    have h' : ratCircle (c (α : (ι →₀ ℤ) ⧸ H)) = 0 :=
      AddCircle.injective_toCircle one_ne_zero h
    exact hc (ratCircle_injective (h'.trans (map_zero _).symm))

variable [Countable ι]

/-- The normalized Haar measure of the annihilator, as a measure on the torus. -/
@[expose] def annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) : Measure (ι → Circle) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (annihilator H))).map Subtype.val

instance (H : AddSubgroup (ι →₀ ℤ)) : IsProbabilityMeasure (annihilatorMeasure H) := by
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (annihilator H))) :=
    ⟨Measure.haarMeasure_self⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr this

/-- `1_H(α) = ∫_{H^⊥} ζ^α dμ(ζ)`. -/
theorem integral_mono_annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) (α : ι →₀ ℤ) :
    ∫ ζ, mono α ζ ∂annihilatorMeasure H = (H : Set (ι →₀ ℤ)).indicator 1 α := by
  by_cases hα : α ∈ H
  · have h : ∀ᵐ ζ ∂annihilatorMeasure H, mono α ζ = 1 := by
      refine (ae_map_iff measurable_subtypeVal.aemeasurable ?_).mpr
        (.of_forall fun ζ ↦ ζ.property α hα)
      exact (isClosed_eq (continuous_mono α) continuous_const).measurableSet
    rw [integral_congr_ae h, Set.indicator_of_mem (by exact hα)]
    simp
  · rw [Set.indicator_of_notMem (by exact hα)]
    obtain ⟨ζ, hζ, hne⟩ := exists_mem_annihilator_mono_ne_one hα
    rw [annihilatorMeasure, integral_map measurable_subtypeVal.aemeasurable
      (continuous_mono α).aestronglyMeasurable]
    have h := integral_mul_left_eq_self
      (μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (annihilator H)))
      (fun x : annihilator H ↦ mono α (x : ι → Circle)) ⟨ζ, hζ⟩
    simp only [Subgroup.coe_mul, mono_apply_mul, integral_const_mul] at h
    exact (mul_left_eq_self₀.mp h).resolve_left hne

/-- Formula (2.2): `P_H f(z) = ∫_{H^⊥} f(ζ z) dμ(ζ)` for a subgroup `H`. -/
theorem coeff_average_annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) {f : (ι → Circle) → ℂ}
    (hf : Integrable f (haarT ι)) :
    coeff (average (annihilatorMeasure H) f) = (H : Set (ι →₀ ℤ)).indicator (coeff f) := by
  funext α
  rw [coeff_average _ hf, integral_mono_annihilatorMeasure]
  by_cases hα : α ∈ (H : Set (ι →₀ ℤ)) <;> simp [hα]

/-- Translating `Λ` keeps it a contractive projection set: multiply by monomials. -/
private theorem IsContractiveLp.translate {Λ : Set (ι →₀ ℤ)} (h : IsContractiveLp p Λ)
    (l : ι →₀ ℤ) : IsContractiveLp p {α | α + l ∈ Λ} := by
  intro f hf
  have hm (β : ι →₀ ℤ) (g : (ι → Circle) → ℂ) (hg : MemLp g p (haarT ι)) :
      MemLp (fun z ↦ mono β z * g z) p (haarT ι) ∧
        eLpNorm (fun z ↦ mono β z * g z) p (haarT ι) = eLpNorm g p (haarT ι) := by
    have hn : ∀ᵐ z ∂haarT ι, ‖mono β z * g z‖ = ‖g z‖ :=
      .of_forall fun z ↦ by rw [norm_mul, norm_mono, one_mul]
    have hs := (continuous_mono β).aestronglyMeasurable.mul hg.aestronglyMeasurable
    exact ⟨hg.congr_norm hs (hn.mono fun z hz ↦ hz.symm),
      eLpNorm_congr_norm_ae hs hg.aestronglyMeasurable hn⟩
  have hc (β α : ι →₀ ℤ) (g : (ι → Circle) → ℂ) :
      coeff (fun z ↦ mono β z * g z) α = coeff g (α - β) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mono_sub, map_mul, Complex.conj_conj]
    ring
  obtain ⟨G, hG, hGc, hGn⟩ := h _ (hm l f hf).1
  refine ⟨_, (hm (-l) G hG).1, ?_, ?_⟩
  · funext α
    rw [hc, hGc, sub_neg_eq_add]
    by_cases hα : α + l ∈ Λ
    · rw [Set.indicator_of_mem hα, Set.indicator_of_mem (show α ∈ {α | α + l ∈ Λ} from hα), hc,
        add_sub_cancel_right]
    · rw [Set.indicator_of_notMem hα,
        Set.indicator_of_notMem (show α ∉ {α | α + l ∈ Λ} from hα)]
  · rw [(hm (-l) G hG).2]
    exact hGn.trans_eq (hm l f hf).2

/-- Formula (2.1): translations of `Λ` do not change its being a contractive projection set. -/
theorem isContractiveLp_translate_iff (Λ : Set (ι →₀ ℤ)) (l : ι →₀ ℤ) :
    IsContractiveLp p {α | α + l ∈ Λ} ↔ IsContractiveLp p Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate l⟩
  simpa using h.translate (-l)

/-- **Theorem 1.1**, sufficiency. -/
theorem IsCoset.isContractiveLp (hp : 1 ≤ p) {Λ : Set (ι →₀ ℤ)} (h : IsCoset Λ) :
    IsContractiveLp p Λ := by
  obtain ⟨H, γ, rfl⟩ := h
  have hH : IsContractiveLp p (H : Set (ι →₀ ℤ)) := fun f hf ↦
    ⟨average (annihilatorMeasure H) f, memLp_average _ hp hf,
      coeff_average_annihilatorMeasure H (hf.integrable hp),
      eLpNorm_average_le _ hp hf.aestronglyMeasurable⟩
  simpa only [sub_eq_add_neg, SetLike.mem_coe] using
    (isContractiveLp_translate_iff (p := p) (H : Set (ι →₀ ℤ)) (-γ)).mpr hH

/-- The Fourier coefficients of a translate. -/
private theorem coeff_translate (w : ι → Circle) (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    coeff (fun z ↦ f (w * z)) α = mono α w * coeff f α := by
  have h : coeff f α = conj (mono α w) * coeff (fun z ↦ f (w * z)) α := by
    rw [coeff, ← integral_mul_left_eq_self _ w, coeff, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mono_apply_mul, map_mul]
    ring
  rw [h, ← mul_assoc, Complex.mul_conj', norm_mono]
  simp

/-- A translate of an integrable function on the torus is integrable. -/
private theorem integrable_translate (w : ι → Circle) {f : (ι → Circle) → ℂ}
    (hf : Integrable f (haarT ι)) : Integrable (fun z ↦ f (w * z)) (haarT ι) :=
  (measurePreserving_mul_left (haarT ι) w).integrable_comp_of_integrable hf

/-- The orthogonality of the characters of `ℤ/kℤ`. -/
private theorem sum_exp_zpow {k : ℕ} (hk : 0 < k) (n : ℤ) :
    ∑ j ∈ Finset.range k, ((Circle.exp (2 * Real.pi * j / k) : ℂ)) ^ n =
      if (k : ℤ) ∣ n then (k : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with hω
  have hprim : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have h (j : ℕ) : ((Circle.exp (2 * Real.pi * j / k) : ℂ)) ^ n = (ω ^ n) ^ j := by
    have : (Circle.exp (2 * Real.pi * j / k) : ℂ) = ω ^ j := by
      rw [Circle.coe_exp, hω, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [this, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [h]
  split_ifs with hd
  · simp [(hprim.zpow_eq_one_iff_dvd n).mpr hd]
  · have h1 : ω ^ n ≠ 1 := fun h1 ↦ hd ((hprim.zpow_eq_one_iff_dvd n).mp h1)
    have hk1 : (ω ^ n) ^ k = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one,
        one_zpow]
    rw [geom_sum_eq h1, hk1, sub_self, zero_div]

/-- Example 2.1: F. Wiener's projection on the arithmetic progression `r + kℤ` is
`(1/k) ∑_{j<k} f(ω^j z) ω^{-jr}` with `ω = e^{2πi/k}`. -/
theorem example_2_1 {f : (Fin 1 → Circle) → ℂ} (hf : Integrable f (haarT (Fin 1))) {k : ℕ}
    (hk : 0 < k) (r : ℤ) :
    coeff (fun z ↦ (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k,
        f (fun i ↦ Circle.exp (2 * Real.pi * j / k) * z i) *
          (Circle.exp (2 * Real.pi * j / k) : ℂ) ^ (-r)) =
      {α | α 0 ≡ r [ZMOD k]}.indicator (coeff f) := by
  funext α
  set w : ℕ → Fin 1 → Circle := fun j _ ↦ Circle.exp (2 * Real.pi * j / k)
  set c : ℕ → ℂ := fun j ↦ (Circle.exp (2 * Real.pi * j / k) : ℂ) ^ (-r)
  have hi (j : ℕ) : Integrable (fun z ↦ f (w j * z) * conj (mono α z) * c j) (haarT (Fin 1)) :=
    (integrable_mul_conj_mono (integrable_translate (w j) hf) α).mul_const _
  have h1 : coeff (fun z ↦ (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, f (w j * z) * c j) α =
      (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, coeff (fun z ↦ f (w j * z)) α * c j := by
    simp only [coeff, ← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ ↦ hi j, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have h2 (j : ℕ) : coeff (fun z ↦ f (w j * z)) α * c j =
      (Circle.exp (2 * Real.pi * j / k) : ℂ) ^ (α 0 - r) * coeff f α := by
    have hm : mono α (w j) = (Circle.exp (2 * Real.pi * j / k) : ℂ) ^ (α 0) := by
      rw [mono, Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _), Fin.prod_univ_one]
    rw [coeff_translate, hm, sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero _)]
    ring
  refine h1.trans ?_
  simp only [h2, ← Finset.sum_mul, sum_exp_zpow hk]
  have hiff : α ∈ {α : Fin 1 →₀ ℤ | α 0 ≡ r [ZMOD k]} ↔ (k : ℤ) ∣ α 0 - r := by
    rw [show (α ∈ {α : Fin 1 →₀ ℤ | α 0 ≡ r [ZMOD k]}) ↔ α 0 ≡ r [ZMOD k] from Iff.rfl,
      Int.modEq_iff_dvd, dvd_sub_comm]
  by_cases hd : (k : ℤ) ∣ α 0 - r
  · rw [ite_eq_left hd, Set.indicator_of_mem (hiff.mpr hd), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_mul]
  · rw [ite_eq_right hd, Set.indicator_of_notMem (mt hiff.mp hd), zero_mul, mul_zero]

/-- Translating by a random diagonal point preserves the Haar measure. -/
private theorem measurePreserving_diagonal_mul (μ : Measure Circle) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Circle × (ι → Circle) ↦ (fun _ ↦ x.1) * x.2)
      (μ.prod (haarT ι)) (haarT ι) := by
  have h := (MeasurePreserving.id μ).skew_product (μc := haarT ι) (μd := haarT ι)
    (g := fun (w : Circle) (z : ι → Circle) ↦ (fun _ ↦ w) * z)
    (Continuous.measurable (by fun_prop))
    (.of_forall fun w ↦ (measurePreserving_mul_left (haarT ι) _).map_eq)
  exact (measurePreserving_snd (μ := μ) (ν := haarT ι)).comp h

/-- Example 2.2: the projection on the `m`-homogeneous terms is
`∫ f(z_1 w, …, z_d w) w^{-m} dm_1(w)`. -/
theorem example_2_2 {ι : Type*} [Fintype ι] {f : (ι → Circle) → ℂ}
    (hf : Integrable f (haarT ι)) (m : ℤ) :
    coeff (fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * (w : ℂ) ^ (-m)
        ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) =
      {α : ι →₀ ℤ | ∑ i, α i = m}.indicator (coeff f) := by
  funext α
  set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  set F : Circle → (ι → Circle) → ℂ := fun w z ↦
    f ((fun _ ↦ w) * z) * conj (mono α z) * (w : ℂ) ^ (-m)
  have hF : Integrable (Function.uncurry F) (μ.prod (haarT ι)) := by
    have h1 : Integrable (fun x : Circle × (ι → Circle) ↦ f ((fun _ ↦ x.1) * x.2))
        (μ.prod (haarT ι)) :=
      (measurePreserving_diagonal_mul μ).integrable_comp_of_integrable hf
    refine (h1.mul_bdd (c := 1) (g := fun x ↦ conj (mono α x.2)) ?_ ?_).mul_bdd (c := 1)
      (g := fun x ↦ (x.1 : ℂ) ^ (-m)) ?_ ?_
    · exact ((Complex.continuous_conj.comp (continuous_mono α)).comp
        continuous_snd).aestronglyMeasurable
    · exact .of_forall fun x ↦ by simp [norm_mono]
    · exact (Measurable.pow_const (by fun_prop) _).aestronglyMeasurable
    · exact .of_forall fun x ↦ by simp
  have hm (w : Circle) : mono α (fun _ ↦ w) = (w : ℂ) ^ (∑ i, α i) := by
    rw [mono, Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _)]
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (Circle.coe_ne_zero w), ih]
  have hw (w : Circle) : ∫ z, F w z ∂haarT ι = (w : ℂ) ^ (∑ i, α i - m) * coeff f α := by
    have h : ∫ z, F w z ∂haarT ι = coeff (fun z ↦ f ((fun _ ↦ w) * z)) α * (w : ℂ) ^ (-m) :=
      integral_mul_const _ _
    rw [h, coeff_translate, hm, sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero w)]
    ring
  have h1 : coeff (fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * (w : ℂ) ^ (-m) ∂μ) α =
      ∫ z, ∫ w, F w z ∂μ ∂haarT ι := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have : (fun i ↦ z i * w) = (fun _ ↦ w) * z := funext fun i ↦ mul_comm _ _
    simp only [F, this]
    ring
  rw [h1, ← integral_integral_swap hF]
  simp only [hw, integral_mul_const, μ, integral_coe_zpow_haarMeasure, sub_eq_zero]
  by_cases hα : ∑ i, α i = m
  · rw [ite_eq_left hα, one_mul,
      Set.indicator_of_mem (show α ∈ {α : ι →₀ ℤ | ∑ i, α i = m} from hα)]
  · rw [ite_eq_right hα, zero_mul,
      Set.indicator_of_notMem (show α ∉ {α : ι →₀ ℤ | ∑ i, α i = m} from hα)]

end HilbertPoints
