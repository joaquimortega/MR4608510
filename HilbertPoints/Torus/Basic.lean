/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Defs

/-!
# Fourier analysis on the torus

Monomials, orthogonality, uniqueness of the Fourier coefficients, and the image of the Haar measure
under a family of independent monomials.

Copied from `IdempotentHardy/Torus.lean` (MR4386412), same author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate Pointwise

public noncomputable section

namespace HilbertPoints

variable {ι κ : Type*}

/-- The map `z ↦ (z^{a_k})_k` between tori given by a family `a` of frequencies. -/
@[expose] def monoMap (a : κ → ι →₀ ℤ) (z : ι → Circle) : κ → Circle :=
  fun k ↦ (a k).prod fun i n ↦ z i ^ n

/-- A monomial is the coercion of a point of the circle. -/
private theorem mono_eq_coe (α : ι →₀ ℤ) (z : ι → Circle) :
    mono α z = ((α.prod fun i n ↦ z i ^ n : Circle) : ℂ) := by
  change _ = Circle.coeHom (α.prod fun i n ↦ z i ^ n)
  rw [map_finsuppProd]
  exact Finsupp.prod_congr fun i _ ↦ (Circle.coe_zpow _ _).symm

/-- The monomial of frequency `0` is `1`. -/
theorem mono_zero (z : ι → Circle) : mono 0 z = 1 := by simp [mono]

/-- Monomials are multiplicative in the frequency. -/
theorem mono_add (α β : ι →₀ ℤ) (z : ι → Circle) : mono (α + β) z = mono α z * mono β z := by
  classical
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    fun i m n ↦ zpow_add₀ (Circle.coe_ne_zero (z i)) m n

/-- The monomial of frequency `-α` is the conjugate of that of `α`. -/
theorem mono_neg (α : ι →₀ ℤ) (z : ι → Circle) : mono (-α) z = conj (mono α z) := by
  have h : ‖mono α z‖ = 1 := by rw [mono_eq_coe, Circle.norm_coe]
  rw [← Complex.inv_eq_conj h]
  exact eq_inv_of_mul_eq_one_left (by rw [← mono_add, neg_add_cancel, mono_zero])

/-- The monomial of a difference of frequencies. -/
theorem mono_sub (α β : ι →₀ ℤ) (z : ι → Circle) :
    mono (α - β) z = mono α z * conj (mono β z) := by
  rw [sub_eq_add_neg, mono_add, mono_neg]

/-- The monomial in one variable. -/
theorem mono_single (i : ι) (n : ℤ) (z : ι → Circle) :
    mono (Finsupp.single i n) z = (z i : ℂ) ^ n := by
  simp [mono]

/-- Monomials are multiplicative on the torus. -/
theorem mono_apply_mul (α : ι →₀ ℤ) (z w : ι → Circle) :
    mono α (z * w) = mono α z * mono α w := by
  simp only [mono, Finsupp.prod, Pi.mul_apply, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

/-- Monomials take the value `1` at the unit of the torus. -/
theorem mono_apply_one (α : ι →₀ ℤ) : mono α (1 : ι → Circle) = 1 := by
  simp [mono, Finsupp.prod]

/-- Monomials are unimodular. -/
theorem norm_mono (α : ι →₀ ℤ) (z : ι → Circle) : ‖mono α z‖ = 1 := by
  rw [mono_eq_coe, Circle.norm_coe]

/-- Monomials are continuous. -/
theorem continuous_mono (α : ι →₀ ℤ) : Continuous (mono α) := by
  unfold mono Finsupp.prod
  exact continuous_finsetProd _ fun i _ ↦
    (continuous_subtypeVal.comp (continuous_apply i)).zpow₀ _
      fun z ↦ Or.inl (Circle.coe_ne_zero (z i))

/-- Trigonometric polynomials are continuous. -/
theorem continuous_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : Continuous (trigPoly c) := by
  unfold trigPoly Finsupp.sum
  exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_mono α)

/-- `trigPoly` is additive in the coefficients. -/
theorem trigPoly_add (c c' : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (c + c') z = trigPoly c z + trigPoly c' z := by
  classical
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- The trigonometric polynomial with one term. -/
theorem trigPoly_single (α : ι →₀ ℤ) (a : ℂ) (z : ι → Circle) :
    trigPoly (Finsupp.single α a) z = a * mono α z := by
  simp [trigPoly]

/-- The monomials at a point, as a character of the group of frequencies. -/
private def monoChar (z : ι → Circle) : AddChar (ι →₀ ℤ) ℂ where
  toFun α := mono α z
  map_zero_eq_one' := mono_zero z
  map_add_eq_mul' α β := mono_add α β z

/-- The maps `monoMap a` are continuous. -/
theorem continuous_monoMap (a : κ → ι →₀ ℤ) : Continuous (monoMap a) := by
  refine continuous_pi fun k ↦ ?_
  unfold monoMap Finsupp.prod
  exact continuous_finsetProd _ fun i _ ↦ (continuous_apply i).zpow _

/-- The monomial of a sum of frequencies. -/
theorem mono_sum {κ : Type*} (s : Finset κ) (a : κ → ι →₀ ℤ) (z : ι → Circle) :
    mono (∑ k ∈ s, a k) z = ∏ k ∈ s, mono (a k) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [mono_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, mono_add, ih]

/-- The components of `monoMap` are monomials. -/
theorem coe_monoMap (a : κ → ι →₀ ℤ) (z : ι → Circle) (k : κ) :
    (monoMap a z k : ℂ) = mono (a k) z :=
  (mono_eq_coe (a k) z).symm

/-- A monomial at a point of one of the coordinate circles. -/
theorem mono_mulSingle [DecidableEq ι] (α : ι →₀ ℤ) (i : ι) (w : Circle) :
    mono α (Pi.mulSingle i w) = (w : ℂ) ^ α i := by
  rw [mono, Finsupp.prod, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, Circle.coe_one, one_zpow]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, zpow_zero]

/-- A trigonometric polynomial is linear in its coefficients. -/
theorem trigPoly_eq_linearCombination (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly c z = Finsupp.linearCombination ℂ (fun α ↦ mono α z) c :=
  rfl

/-- The difference of two trigonometric polynomials. -/
theorem trigPoly_sub (c c' : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (c - c') z = trigPoly c z - trigPoly c' z := by
  classical
  exact Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _

/-- `trigPoly` commutes with finite sums of coefficients. -/
theorem trigPoly_sum {κ : Type*} (s : Finset κ) (c : κ → (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (∑ k ∈ s, c k) z = ∑ k ∈ s, trigPoly (c k) z := by
  classical
  exact (Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _).symm

/-- Composition of a monomial with `monoMap`. -/
theorem mono_monoMap (a : κ → ι →₀ ℤ) (α : κ →₀ ℤ) (z : ι → Circle) :
    mono α (monoMap a z) = mono (α.sum fun k n ↦ n • a k) z := by
  induction α using Finsupp.induction_linear with
  | zero => simp [mono_zero]
  | add α β hα hβ =>
    rw [mono_add, hα, hβ, ← mono_add, Finsupp.sum_add_index' (h := fun k n ↦ n • a k)
      (fun k ↦ zero_smul ℤ (a k)) fun k m n ↦ add_smul m n (a k)]
  | single k n =>
    rw [mono_single, Finsupp.sum_single_index (h := fun k n ↦ n • a k) (zero_smul ℤ (a k)),
      coe_monoMap]
    exact ((monoChar z).map_zsmul_eq_zpow n (a k)).symm

/-- The trigonometric polynomials are uniformly dense in the continuous functions. -/
theorem exists_trigPoly_near {F : (ι → Circle) → ℂ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (ι →₀ ℤ) →₀ ℂ, ∀ z, ‖F z - trigPoly c z‖ < ε := by
  let M : (ι →₀ ℤ) → C(ι → Circle, ℂ) := fun α ↦ ⟨mono α, continuous_mono α⟩
  let A := StarAlgebra.adjoin ℂ (range M)
  have hsep : A.toSubalgebra.SeparatesPoints := by
    intro z w hzw
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hzw
    refine ⟨_, ⟨M (Finsupp.single i 1),
      StarAlgebra.subset_adjoin ℂ _ (mem_range_self _), rfl⟩, ?_⟩
    simpa [M, mono_single, Circle.coe_inj] using hi
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : (⟨F, hF⟩ : C(ι → Circle, ℂ)) ∈ closure (A : Set C(ι → Circle, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA]
    trivial
  obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  have hsub : (Submonoid.closure (range M ∪ star (range M)) : Set C(ι → Circle, ℂ)) ⊆ range M := by
    intro G hG
    induction hG using Submonoid.closure_induction with
    | mem G hG =>
      rcases hG with hG | hG
      · exact hG
      · obtain ⟨α, hα⟩ := Set.mem_star.1 hG
        refine ⟨-α, ?_⟩
        rw [← star_star G, ← hα]
        ext z
        exact mono_neg α z
    | one => exact ⟨0, by ext z; exact mono_zero z⟩
    | mul G H _ _ hG hH =>
      obtain ⟨α, rfl⟩ := hG
      obtain ⟨β, rfl⟩ := hH
      exact ⟨α + β, by ext z; exact mono_add α β z⟩
  have hspan : G ∈ Submodule.span ℂ (range M) := by
    have h : G ∈ A.toSubalgebra.toSubmodule := hG
    rw [StarAlgebra.adjoin_eq_span] at h
    exact Submodule.span_mono hsub h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  refine ⟨c, fun z ↦ ?_⟩
  have := (ContinuousMap.dist_lt_iff hε).1 hdist z
  simpa [dist_eq_norm, trigPoly, Finsupp.sum, M] using this

variable [Countable ι]

/-- `haarT` has total mass one. -/
instance : IsProbabilityMeasure (haarT ι) := ⟨by
  rw [haarT, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self⟩

/-- `haarT` is a Haar measure. -/
instance : (haarT ι).IsHaarMeasure := by
  unfold haarT
  infer_instance

/-- For finitely many variables the Haar measure of the torus is the product measure. -/
theorem haarT_eq_pi (ι : Type*) [Fintype ι] :
    haarT ι = Measure.pi fun _ ↦
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle) := by
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- `haarC` has total mass one. -/
instance : IsProbabilityMeasure haarC :=
  ⟨by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩

/-- `haarC` is a Haar measure. -/
instance : haarC.IsHaarMeasure := by
  unfold haarC
  infer_instance

/-- `AddCircle.toCircle` maps the normalized Haar measure to the normalized Haar measure. -/
theorem measurePreserving_toCircle (T : ℝ) [Fact (0 < T)] :
    MeasurePreserving (AddCircle.toCircle : AddCircle T → Circle) AddCircle.haarAddCircle
      haarC := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have hc : Continuous (AddCircle.toCircle : AddCircle T → Circle) := AddCircle.continuous_toCircle
  refine ⟨hc.measurable, ?_⟩
  have : IsProbabilityMeasure (Measure.map (AddCircle.toCircle : AddCircle T → Circle)
      AddCircle.haarAddCircle) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : (Measure.map (AddCircle.toCircle : AddCircle T → Circle)
      AddCircle.haarAddCircle).IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := (AddCircle.homeomorphCircle hT).surjective a
    rw [AddCircle.homeomorphCircle_apply] at hb
    rw [Measure.map_map (measurable_const_mul a) hc.measurable]
    have h : (a * ·) ∘ (AddCircle.toCircle : AddCircle T → Circle) =
        AddCircle.toCircle ∘ (b + ·) := by
      funext x
      simp [← hb, AddCircle.toCircle_add]
    rw [h, ← Measure.map_map hc.measurable (measurable_const_add b), map_add_left_eq_self]
  rw [haarC, Measure.haarMeasure_unique (Measure.map _ _)
    (⊤ : TopologicalSpace.PositiveCompacts Circle), TopologicalSpace.PositiveCompacts.coe_top,
    measure_univ, one_smul]

/-- `(z, u) ↦ z δ_j(u)` maps `m ⊗ m₁` to `m`. -/
theorem measurePreserving_mul_mulSingle [DecidableEq ι] (j : ι) :
    MeasurePreserving (fun p : (ι → Circle) × Circle ↦ p.1 * Pi.mulSingle j p.2)
      ((haarT ι).prod haarC) (haarT ι) := by
  have h1 : MeasurePreserving (fun p : Circle × (ι → Circle) ↦ (p.1, p.2 * Pi.mulSingle j p.1))
      (haarC.prod (haarT ι)) (haarC.prod (haarT ι)) :=
    (MeasurePreserving.id _).skew_product (g := fun w z ↦ z * Pi.mulSingle j w)
      (measurable_snd.mul ((continuous_mulSingle j).measurable.comp measurable_fst))
      (.of_forall fun w ↦ map_mul_right_eq_self (haarT ι) _)
  exact (measurePreserving_snd.comp h1).comp Measure.measurePreserving_swap

/-- A continuous function on the torus is in every `L^p`. -/
theorem memLp_of_continuous_haarT {E : Type*} [NormedAddCommGroup E] {g : (ι → Circle) → E}
    (hg : Continuous g) (p : ℝ≥0∞) : MemLp g p (haarT ι) :=
  hg.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- A continuous function on the torus is integrable. -/
theorem integrable_of_continuous_haarT {E : Type*} [NormedAddCommGroup E] {g : (ι → Circle) → E}
    (hg : Continuous g) : Integrable g (haarT ι) :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The integral over the torus is the integral of the averages over one variable. -/
theorem integral_eq_integral_integral_mulSingle [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (ι → Circle) → E} (hF : Integrable F (haarT ι)) (j : ι) :
    ∫ z, F z ∂haarT ι = ∫ z, ∫ u, F (z * Pi.mulSingle j u) ∂haarC ∂haarT ι := by
  have hmp := measurePreserving_mul_mulSingle (ι := ι) j
  have h := integral_map (μ := (haarT ι).prod haarC) hmp.measurable.aemeasurable (f := F)
    (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  rw [h]
  exact integral_prod _ (hmp.integrable_comp_of_integrable hF)

/-- `w^k = -1` for `w = e^{iπ/k}`, `k ≠ 0`. -/
private theorem coe_exp_pi_div_zpow {k : ℤ} (hk : k ≠ 0) :
    (Circle.exp (Real.pi / k) : ℂ) ^ k = -1 := by
  rw [Circle.coe_exp, ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
  have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  congr 1
  push_cast
  field_simp

/-- Orthogonality of the characters of the circle. -/
theorem integral_coe_zpow_haarMeasure (n : ℤ) :
    ∫ w : Circle, (w : ℂ) ^ n
      ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle) =
      if n = 0 then 1 else 0 := by
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
    ⟨Measure.haarMeasure_self⟩
  split_ifs with hn
  · simp [hn]
  · refine integral_eq_zero_of_mul_left_eq_neg (g := Circle.exp (Real.pi / n)) fun w ↦ ?_
    rw [Circle.coe_mul, mul_zpow, coe_exp_pi_div_zpow hn, neg_one_mul]

/-- Orthogonality of the monomials. -/
theorem integral_mono (α : ι →₀ ℤ) [Decidable (α = 0)] :
    ∫ z, mono α z ∂haarT ι = if α = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, mono_zero]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
  rw [Finsupp.zero_apply] at hi
  classical
  refine integral_eq_zero_of_mul_left_eq_neg
    (g := Pi.mulSingle i (Circle.exp (Real.pi / α i))) fun z ↦ ?_
  rw [mono_apply_mul, mono_mulSingle, coe_exp_pi_div_zpow hi, neg_one_mul]

/-- The Fourier coefficients of a trigonometric polynomial are its coefficients. -/
theorem coeff_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : coeff (trigPoly c) = c := by
  classical
  funext β
  have hint (α : ι →₀ ℤ) : Integrable (fun z ↦ c α * mono (α - β) z) (haarT ι) :=
    (integrable_of_continuous_haarT (continuous_mono _)).const_mul _
  have h (z : ι → Circle) :
      trigPoly c z * conj (mono β z) = ∑ α ∈ c.support, c α * mono (α - β) z := by
    rw [trigPoly, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [mono_sub, mul_assoc]
  simp_rw [coeff, h]
  rw [integral_finsetSum _ fun α _ ↦ hint α]
  simp_rw [integral_const_mul, integral_mono, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hβ).symm

/-- Parseval's formula for trigonometric polynomials. -/
theorem integral_norm_sq_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) :
    ∫ z, ‖trigPoly c z‖ ^ 2 ∂haarT ι = ∑ α ∈ c.support, ‖c α‖ ^ 2 := by
  have hint (α : ι →₀ ℤ) :
      Integrable (fun z ↦ trigPoly c z * conj (c α * mono α z)) (haarT ι) :=
    integrable_of_continuous_haarT ((continuous_trigPoly c).mul (Complex.continuous_conj.comp
      (continuous_const.mul (continuous_mono α))))
  have h (z : ι → Circle) : ((‖trigPoly c z‖ ^ 2 : ℝ) : ℂ)
      = ∑ α ∈ c.support, trigPoly c z * conj (c α * mono α z) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Finset.mul_sum, ← map_sum]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [h]
  rw [integral_finsetSum _ fun α _ ↦ hint α, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h' (z : ι → Circle) : trigPoly c z * conj (c α * mono α z)
      = conj (c α) * (trigPoly c z * conj (mono α z)) := by
    rw [map_mul]; ring
  simp_rw [h', integral_const_mul]
  rw [← coeff, coeff_trigPoly, Complex.conj_mul', Complex.ofReal_pow]

/-- Functions that agree a.e. have the same Fourier coefficients. -/
theorem coeff_congr {f g : (ι → Circle) → ℂ} (h : f =ᵐ[haarT ι] g) : coeff f = coeff g := by
  funext α
  exact integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])

/-- The integrand of a Fourier coefficient of an integrable function is integrable. -/
theorem integrable_mul_conj_mono {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (α : ι →₀ ℤ) : Integrable (fun z ↦ f z * conj (mono α z)) (haarT ι) :=
  hf.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (continuous_mono α)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [RCLike.norm_conj, norm_mono])

/-- The Fourier coefficients of a difference. -/
theorem coeff_sub {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) : coeff (f - g) = coeff f - coeff g := by
  funext α
  simp only [coeff, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_conj_mono hf α) (integrable_mul_conj_mono hg α)

/-- The Fourier coefficients are bounded by the `L^1` norm. -/
theorem norm_coeff_le (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    ‖coeff f α‖ ≤ ∫ z, ‖f z‖ ∂haarT ι := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp [norm_mono]

/-- A probability measure whose nontrivial Fourier coefficients vanish is the Haar measure. -/
theorem eq_haarT_of_integral_mono {ν : Measure (ι → Circle)} [IsProbabilityMeasure ν]
    (h : ∀ α : ι →₀ ℤ, α ≠ 0 → ∫ z, mono α z ∂ν = 0) : ν = haarT ι := by
  classical
  have hint (μ : Measure (ι → Circle)) [IsFiniteMeasure μ] {F : (ι → Circle) → ℂ}
      (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the two measures agree on trigonometric polynomials
  have hpoly (c : (ι →₀ ℤ) →₀ ℂ) :
      ∫ z, trigPoly c z ∂ν = ∫ z, trigPoly c z ∂haarT ι := by
    simp only [trigPoly, Finsupp.sum]
    rw [integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, integral_mono]
      split_ifs with hα
      · simp [hα, mono_zero]
      · rw [h α hα]
    all_goals exact fun α _ ↦ (hint _ (continuous_mono α)).const_mul _
  -- hence on continuous functions
  have hcont {F : (ι → Circle) → ℂ} (hF : Continuous F) :
      ∫ z, F z ∂ν = ∫ z, F z ∂haarT ι := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨c, hc⟩ := exists_trigPoly_near hF (half_pos hε)
    have key (μ : Measure (ι → Circle)) [IsProbabilityMeasure μ] :
        dist (∫ z, F z ∂μ) (∫ z, trigPoly c z ∂μ) ≤ ε / 2 := by
      rw [dist_eq_norm, ← integral_sub (hint μ hF) (hint μ (continuous_trigPoly c))]
      refine (norm_integral_le_of_norm_le_const (C := ε / 2)
        (ae_of_all _ fun z ↦ (hc z).le)).trans (le_of_eq ?_)
      simp
    calc dist (∫ z, F z ∂ν) (∫ z, F z ∂haarT ι)
        ≤ dist (∫ z, F z ∂ν) (∫ z, trigPoly c z ∂ν)
          + dist (∫ z, F z ∂haarT ι) (∫ z, trigPoly c z ∂haarT ι) := by
          rw [hpoly]; exact dist_triangle_right _ _ _
      _ ≤ ε := by linarith [key ν, key (haarT ι)]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact hcont (Complex.continuous_ofReal.comp F.continuous)

/-- An integrable function that is orthogonal to the continuous functions vanishes a.e. -/
private theorem ae_eq_zero_of_integral_mul_eq_zero {u : (ι → Circle) → ℂ}
    (hu : Integrable u (haarT ι))
    (h : ∀ F : (ι → Circle) → ℂ, Continuous F → ∫ z, u z * F z ∂haarT ι = 0) :
    u =ᵐ[haarT ι] 0 := by
  have hmul {F : (ι → Circle) → ℂ} (hF : Continuous F) :
      Integrable (fun z ↦ u z * F z) (haarT ι) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact hu.mul_bdd hF.aestronglyMeasurable (ae_of_all _ fun z ↦ hC z (mem_univ z))
  -- the integrals of `u` on the closed sets vanish
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hu fun s hs ↦ ?_
  let _ := TopologicalSpace.metrizableSpaceMetric (ι → Circle)
  have hδ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  let φ (n : ℕ) (z : ι → Circle) : ℂ := ((thickenedIndicator (hδ n) s z : ℝ) : ℂ)
  have hφ (n : ℕ) : Continuous (φ n) :=
    Complex.continuous_ofReal.comp
      (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous)
  have hlim : Tendsto (fun n ↦ ∫ z, u z * φ n z ∂haarT ι) atTop
      (𝓝 (∫ z, s.indicator u z ∂haarT ι)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖u z‖)
      (fun n ↦ (hmul (hφ n)).aestronglyMeasurable) hu.norm (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ ?_)
    · rw [norm_mul, Complex.norm_real, NNReal.norm_eq]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (mod_cast thickenedIndicator_le_one (hδ n) s z)
    · have := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat s) z
      have := (Complex.continuous_ofReal.tendsto _).comp (NNReal.tendsto_coe.2 this)
      rw [hs.closure_eq] at this
      have hind : s.indicator u z
          = u z * (((s.indicator (fun _ ↦ 1) z : NNReal) : ℝ) : ℂ) := by
        by_cases hz : z ∈ s <;> simp [hz]
      rw [hind]
      exact this.const_mul (u z)
  rw [← integral_indicator hs.measurableSet]
  exact tendsto_nhds_unique hlim (by simp_rw [h _ (hφ _)]; exact tendsto_const_nhds)

/-- An integrable function is determined by its Fourier coefficients. -/
theorem ae_eq_of_coeff_eq {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) (h : coeff f = coeff g) : f =ᵐ[haarT ι] g := by
  have hh : Integrable (f - g) (haarT ι) := hf.sub hg
  have h0 : coeff (f - g) = 0 := by rw [coeff_sub hf hg, h, sub_self]
  suffices f - g =ᵐ[haarT ι] 0 from this.mono fun z hz ↦ sub_eq_zero.1 hz
  generalize f - g = u at hh h0
  have hmul {F : (ι → Circle) → ℂ} (hF : Continuous F) :
      Integrable (fun z ↦ u z * F z) (haarT ι) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact hh.mul_bdd hF.aestronglyMeasurable (ae_of_all _ fun z ↦ hC z (mem_univ z))
  -- `u` is orthogonal to the trigonometric polynomials
  have hpoly (c : (ι →₀ ℤ) →₀ ℂ) : ∫ z, u z * trigPoly c z ∂haarT ι = 0 := by
    simp only [trigPoly, Finsupp.sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun α _ ↦
      hmul (F := fun z ↦ c α * mono α z) (continuous_const.mul (continuous_mono α))]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h1 : ∫ z, u z * mono α z ∂haarT ι = 0 := by
      have := congrFun h0 (-α)
      simpa only [coeff, mono_neg, Complex.conj_conj, Pi.zero_apply] using this
    simp_rw [mul_left_comm (u _), integral_const_mul, h1, mul_zero]
  -- hence to the continuous functions
  refine ae_eq_zero_of_integral_mul_eq_zero hh fun F hF ↦ ?_
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set δ := ε / (∫ z, ‖u z‖ ∂haarT ι + 1) with hδ
  obtain ⟨c, hc⟩ := exists_trigPoly_near hF (show 0 < δ by positivity)
  have : ∫ z, u z * F z ∂haarT ι = ∫ z, u z * (F z - trigPoly c z) ∂haarT ι := by
    simp_rw [mul_sub]
    rw [integral_sub (hmul hF) (hmul (continuous_trigPoly c)), hpoly, sub_zero]
  rw [this, zero_add]
  refine (norm_integral_le_of_norm_le (hh.norm.mul_const δ) (ae_of_all _ fun z ↦ ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc z).le (norm_nonneg _)
  · rw [integral_mul_const, hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_comm ε (∫ z, ‖u z‖ ∂haarT ι)]

/-- Independent monomials are independent variables with uniform distribution. -/
theorem measurePreserving_monoMap [Countable κ] {a : κ → ι →₀ ℤ} (ha : LinearIndependent ℤ a) :
    MeasurePreserving (monoMap a) (haarT ι) (haarT κ) := by
  classical
  have hm := (continuous_monoMap a).measurable
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure ((haarT ι).map (monoMap a)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine eq_haarT_of_integral_mono fun α hα ↦ ?_
  rw [integral_map hm.aemeasurable (continuous_mono α).aestronglyMeasurable]
  simp_rw [mono_monoMap]
  rw [integral_mono, ite_eq_right]
  intro h
  exact hα (linearIndependent_iff.1 ha α (by rw [Finsupp.linearCombination_apply]; exact h))

/-- The essential supremum of a continuous function is a lower bound for its values. -/
theorem enorm_le_eLpNorm_top {F : (ι → Circle) → ℂ} (hF : Continuous F) (z : ι → Circle) :
    ‖F z‖ₑ ≤ eLpNorm F ∞ (haarT ι) := by
  have ho : IsOpen {w | eLpNorm F ∞ (haarT ι) < ‖F w‖ₑ} :=
    isOpen_lt continuous_const hF.eNorm
  have h0 : haarT ι {w | eLpNorm F ∞ (haarT ι) < ‖F w‖ₑ} = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_)
      (ae_iff.1 (eNorm_ae_le_eLpNormEssSup F (haarT ι)))
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable] at hw
    exact not_le.2 hw
  exact not_lt.1 fun h ↦ (ho.measure_eq_zero_iff (haarT ι)).1 h0 |>.subset h

/-- The Fourier coefficients of a translate. -/
theorem coeff_translate (w : ι → Circle) (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    coeff (fun z ↦ f (w * z)) α = mono α w * coeff f α := by
  have h : coeff f α = conj (mono α w) * coeff (fun z ↦ f (w * z)) α := by
    rw [coeff, ← integral_mul_left_eq_self _ w, coeff, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mono_apply_mul, map_mul]
    ring
  rw [h, ← mul_assoc, Complex.mul_conj', norm_mono]
  simp

end HilbertPoints
