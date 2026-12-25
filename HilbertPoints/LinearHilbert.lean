/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearFormula
public import HilbertPoints.Subharmonic
public import HilbertPoints.Duality
public import HilbertPoints.Torus.Sufficiency

/-!
# Hilbert points among the `1`-homogeneous polynomials

Theorems 1.3 and 1.4, Lemma 3.2, the case of two variables, and Conjecture 3.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι]

/-- The frequencies of degree one form a coset. -/
private theorem isCoset_degreeOne (i₀ : ι) : IsCoset {α : ι →₀ ℤ | ∑ i, α i = 1} := by
  classical
  let σ : (ι →₀ ℤ) →+ ℤ :=
    { toFun := fun α ↦ ∑ i, α i
      map_zero' := by simp
      map_add' := fun α β ↦ by simp [Finset.sum_add_distrib] }
  refine ⟨σ.ker, Finsupp.single i₀ 1, ?_⟩
  ext α
  have h1 : σ (Finsupp.single i₀ 1) = 1 := by
    change ∑ i, Finsupp.single i₀ (1 : ℤ) i = 1
    simp [Finsupp.single_apply]
  rw [mem_ofPred_eq, mem_ofPred_eq, AddMonoidHom.mem_ker, map_sub, h1, sub_eq_zero]
  rfl

/-- `∑ c_j z_j` as a trigonometric polynomial. -/
private theorem lin_eq_trigPoly (c : ι → ℂ) (z : ι → Circle) :
    lin c z = trigPoly (∑ j, Finsupp.single (Finsupp.single j 1) (c j)) z := by
  rw [trigPoly_sum]
  simp only [trigPoly_single, mono_single, zpow_one, lin, linForm]

/-- If `f̂` vanishes outside the cone, the coefficients of `∑ f̂(e_j) z_j` are those of `f` at the
frequencies of degree one. -/
private theorem coeff_lin_coeff {f : (ι → Circle) → ℂ} (hf : ∀ α ∉ cone ι, coeff f α = 0) :
    coeff (lin fun j ↦ coeff f (Finsupp.single j 1)) =
      {α : ι →₀ ℤ | ∑ i, α i = 1}.indicator (coeff f) := by
  classical
  have hsum : ∀ j : ι, ∑ i, Finsupp.single j (1 : ℤ) i = 1 := fun j ↦ by
    simp [Finsupp.single_apply]
  rw [funext (lin_eq_trigPoly _), coeff_trigPoly]
  funext α
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ j, Finsupp.single j (1 : ℤ) = α
  · obtain ⟨j, rfl⟩ := h
    rw [indicator_of_mem (hsum j), Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Finsupp.single_eq_of_ne]
      exact fun e ↦ hi (Finsupp.single_left_injective one_ne_zero e).symm
    · simp
  rw [Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun e ↦ h ⟨j, e.symm⟩]
  refine (indicator_apply_eq_zero.2 fun hα ↦ hf α fun hc ↦ h ?_).symm
  have hα1 : ∑ i, α i = 1 := hα
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, α j ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hα1]; exact one_ne_zero)
  have hrest := Finset.add_sum_erase Finset.univ (fun i ↦ α i) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, α i := Finset.sum_nonneg fun i _ ↦ hc i
  have hj1 : α j = 1 := by
    have := hc j
    omega
  have h0 : ∑ i ∈ Finset.univ.erase j, α i = 0 := by omega
  refine ⟨j, ?_⟩
  ext i
  rcases eq_or_ne i j with rfl | hi
  · rw [Finsupp.single_eq_same, hj1]
  · rw [Finsupp.single_eq_of_ne hi]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).1 h0 i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)).symm

/-- `‖∑ c_j z_j‖_2^2 = ∑ |c_j|^2`. -/
private theorem sq_eLpNorm_two_lin (c : ι → ℂ) :
    eLpNorm (lin c) 2 (haarT ι) ^ 2 = ENNReal.ofReal (∑ j, ‖c j‖ ^ 2) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ j, Finsupp.single (Finsupp.single j (1 : ℤ)) (c j) := ⟨_, rfl⟩
  have hi : ∫ z, ‖lin c z‖ ^ 2 ∂haarT ι = ∑ j, ‖c j‖ ^ 2 := by
    have hca : ∀ j, a (Finsupp.single j 1) = c j := by
      intro j
      rw [← coeff_lin_single c j, funext (lin_eq_trigPoly c), coeff_trigPoly, ← ha]
    simp_rw [lin_eq_trigPoly c, ← ha]
    rw [integral_norm_sq_trigPoly]
    have hsub : a.support ⊆ Finset.univ.image fun j : ι ↦ Finsupp.single j (1 : ℤ) := by
      rw [ha]
      refine Finsupp.support_finsetSum.trans (Finset.biUnion_subset.2 fun j _ ↦ ?_)
      refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [Finset.sum_subset hsub fun α _ hα ↦ by simp [Finsupp.notMem_support_iff.1 hα],
      Finset.sum_image fun i _ j _ e ↦ Finsupp.single_left_injective one_ne_zero e]
    simp only [hca]
  have hm : MemLp (lin c) 2 (haarT ι) := (memHardy_lin c 2).memLp
  have hsq := hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hsq
  rw [hsq, hi, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-! ### The substitution `z ↦ z^m` -/

section

variable [Countable ι]

omit [Fintype ι] in
/-- `z ↦ z^m` preserves the Haar measure of the torus. -/
private theorem measurePreserving_powMap {m : ℕ} (hm : 0 < m) :
    MeasurePreserving (monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) (haarT ι) (haarT ι) := by
  refine measurePreserving_monoMap ?_
  have h := (Finsupp.basisSingleOne (R := ℤ) (ι := ι)).linearIndependent
  have hinj : LinearMap.ker (LinearMap.lsmul ℤ (ι →₀ ℤ) (m : ℤ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (smul_right_injective (ι →₀ ℤ) (by exact_mod_cast hm.ne'))
  have h2 := h.map' _ hinj
  have e : ⇑(LinearMap.lsmul ℤ (ι →₀ ℤ) (m : ℤ)) ∘ ⇑(Finsupp.basisSingleOne (R := ℤ) (ι := ι)) =
      fun k : ι ↦ Finsupp.single k (m : ℤ) := by
    funext k
    simp
  rwa [e] at h2

omit [Fintype ι] in
/-- Equality a.e. with `0` is preserved by `z ↦ z^m`. -/
private theorem ae_comp_monoMap_iff {m : ℕ} (hm : 0 < m) {G : (ι → Circle) → ℂ}
    (hG : AEStronglyMeasurable G (haarT ι)) :
    G ∘ monoMap (fun k : ι ↦ Finsupp.single k (m : ℤ)) =ᵐ[haarT ι] 0 ↔ G =ᵐ[haarT ι] 0 := by
  have hmp := measurePreserving_powMap (ι := ι) hm
  have h1 := eLpNorm_comp_measurePreserving (p := 1) hG hmp
  rw [← eLpNorm_eq_zero_iff one_ne_zero, h1, eLpNorm_eq_zero_iff one_ne_zero]

omit [Fintype ι] in
/-- The Fourier coefficients of `G(z^m)`. -/
private theorem coeff_comp_monoMap {m : ℕ} (hm : 0 < m) {G : (ι → Circle) → ℂ}
    (hG : AEStronglyMeasurable G (haarT ι)) (β : ι →₀ ℤ) :
    coeff (G ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) ((m : ℤ) • β) = coeff G β := by
  have hmp := measurePreserving_powMap (ι := ι) hm
  have hmono : ∀ z, mono ((m : ℤ) • β) z =
      mono β (monoMap (fun k : ι ↦ Finsupp.single k (m : ℤ)) z) := by
    intro z
    rw [mono_monoMap]
    congr 2
    conv_lhs => rw [← Finsupp.sum_single β]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun k _ ↦ ?_
    simp [mul_comm]
  have hmeas : AEStronglyMeasurable (fun w ↦ G w * conj (mono β w))
      (Measure.map (monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) (haarT ι)) := by
    rw [hmp.map_eq]
    exact hG.mul (Complex.continuous_conj.comp (continuous_mono β)).aestronglyMeasurable
  have h := integral_map hmp.measurable.aemeasurable hmeas
  rw [hmp.map_eq] at h
  simp only [coeff, Function.comp_apply, hmono]
  exact h.symm

omit [Fintype ι] in
/-- The Fourier coefficients of `G(z^m)` vanish outside `m ℤ^d`. -/
private theorem coeff_comp_monoMap_of_not_dvd {m : ℕ} (hm : 0 < m) (G : (ι → Circle) → ℂ)
    {α : ι →₀ ℤ} {j : ι} (hj : ¬ (m : ℤ) ∣ α j) :
    coeff (G ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) α = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  set w : Circle := ZMod.toCircle (1 : ZMod m) with hw
  have hwpow : ∀ n : ℤ, w ^ n = ZMod.toCircle (n : ZMod m) := by
    intro n
    rw [hw, ← AddChar.map_zsmul_eq_zpow, zsmul_one]
  have hwm : w ^ m = 1 := by
    rw [← zpow_natCast, hwpow]
    simp
  have hwα : w ^ α j ≠ 1 := by
    rw [hwpow, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := m)), ne_eq,
      ZMod.injective_toCircle.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hj
  set u : ι → Circle := Pi.mulSingle j w with hu
  have hM : ∀ z, monoMap (fun k : ι ↦ Finsupp.single k (m : ℤ)) (z * u) =
      monoMap (fun k : ι ↦ Finsupp.single k (m : ℤ)) z := by
    intro z
    funext k
    refine Circle.ext ?_
    have h1 : (u k) ^ m = 1 := by
      rcases eq_or_ne k j with rfl | hk
      · rw [hu, Pi.mulSingle_eq_same, hwm]
      · rw [hu, Pi.mulSingle_eq_of_ne hk, one_pow]
    simp only [coe_monoMap, mono_single, zpow_natCast, Pi.mul_apply, ← Circle.coe_pow, mul_pow,
      h1, mul_one]
  set I := coeff (G ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) α with hI
  have hinv : I = I * conj ((w ^ α j : Circle) : ℂ) := by
    have h := integral_mul_right_eq_self (μ := haarT ι) (fun z ↦
      (G ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) z * conj (mono α z)) u
    conv_lhs => rw [hI, coeff, ← h]
    rw [hI, coeff, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, hM, mono_apply_mul, map_mul]
    rw [hu, mono_mulSingle, Circle.coe_zpow, mul_assoc]
  by_contra hne
  refine hwα (Circle.ext ?_)
  have h1 : conj ((w ^ α j : Circle) : ℂ) = 1 :=
    mul_left_cancel₀ hne (hinv.symm.trans (mul_one I).symm)
  simpa using congrArg conj h1

omit [Fintype ι] in
/-- `H^p` is preserved by `z ↦ z^m`. -/
private theorem memHardy_comp_monoMap {m : ℕ} (hm : 0 < m) {G : (ι → Circle) → ℂ} {p : ℝ≥0∞}
    (hG : MemHardy p G) (hp : 1 ≤ p) :
    MemHardy p (G ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) := by
  refine ⟨hG.memLp.comp_measurePreserving (measurePreserving_powMap hm), fun α hα ↦ ?_⟩
  by_cases h : ∀ j, (m : ℤ) ∣ α j
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact coeff_comp_monoMap_of_not_dvd hm G hj
  obtain ⟨β, rfl⟩ : ∃ β : ι →₀ ℤ, (m : ℤ) • β = α := by
    refine ⟨α.mapRange (· / (m : ℤ)) (by simp), ?_⟩
    ext j
    simp [Int.mul_ediv_cancel' (h j)]
  rw [coeff_comp_monoMap hm (hG.memLp.integrable hp).aestronglyMeasurable]
  refine hG.coeff_eq_zero β fun hβ ↦ hα fun j ↦ ?_
  simpa using mul_nonneg (Int.natCast_nonneg m) (hβ j)

omit [Fintype ι] in
/-- The Riesz projection commutes with `z ↦ z^m`. -/
private theorem isRieszProj_comp_monoMap {m : ℕ} (hm : 0 < m) {ψ χ : (ι → Circle) → ℂ}
    (h : IsRieszProj ψ χ) :
    IsRieszProj (ψ ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ))
      (χ ∘ monoMap fun k : ι ↦ Finsupp.single k (m : ℤ)) := by
  have hmp := measurePreserving_powMap (ι := ι) hm
  refine ⟨hmp.integrable_comp_of_integrable h.integrable,
    hmp.integrable_comp_of_integrable h.integrable_proj, funext fun α ↦ ?_⟩
  by_cases hd : ∀ j, (m : ℤ) ∣ α j
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hd
    rw [coeff_comp_monoMap_of_not_dvd hm _ hj, eq_comm, indicator_apply_eq_zero]
    exact fun _ ↦ coeff_comp_monoMap_of_not_dvd hm _ hj
  obtain ⟨β, rfl⟩ : ∃ β : ι →₀ ℤ, (m : ℤ) • β = α := by
    refine ⟨α.mapRange (· / (m : ℤ)) (by simp), ?_⟩
    ext j
    simp [Int.mul_ediv_cancel' (hd j)]
  have hβ : (m : ℤ) • β ∈ cone ι ↔ β ∈ cone ι := by
    refine forall_congr' fun j ↦ ?_
    simpa using mul_nonneg_iff_of_pos_left (b := β j) (Int.natCast_pos.2 hm)
  classical
  simp only [indicator_apply, coeff_comp_monoMap hm h.integrable.aestronglyMeasurable,
    coeff_comp_monoMap hm h.integrable_proj.aestronglyMeasurable, hβ, h.coeff_eq]

end

/-- The common form of the two sides of (3.10): `P(|φ|^{p-2} φ) = l φ` in terms of the
coefficients. -/
private theorem isRieszProj_mul_lin_iff {p : ℝ} (hp : 1 ≤ p) (c : ι → ℂ) (l : ℝ) :
    IsRieszProj (dualFun p (lin c)) (fun z ↦ l * lin c z) ↔ ∀ j, rieszCoeff p c j = l * c j := by
  have hlin : (fun z : ι → Circle ↦ (l : ℂ) * lin c z) = lin fun j ↦ (l : ℂ) * c j := by
    funext z
    simp only [lin, linForm, Finset.mul_sum, mul_assoc]
  rw [hlin]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (coeff_congr ((isRieszProj_lin hp c).ae_eq h)) (Finsupp.single j 1)
    rwa [coeff_lin_single, coeff_lin_single] at this
  · rw [← funext h]
    exact isRieszProj_lin hp c

/-- (3.10): `φ(z) = ∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`, `1 ≤ p < ∞`, if and only if the
integrals of Theorem 1.2 with `c_j ≠ 0` are equal. -/
theorem isHilbertPoint_lin_iff [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    IsHilbertPoint (.ofReal p) (lin c) ↔
      ∀ i j, c i ≠ 0 → c j ≠ 0 → radialMean (p - 2) c i = radialMean (p - 2) c j := by
  have h0 : ¬ lin c =ᵐ[haarT ι] 0 := by rwa [lin_ae_eq_zero_iff]
  rw [theorem_2_2_a (by simpa using hp) ENNReal.ofReal_ne_top (memHardy_lin c _) h0,
    ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  simp_rw [isRieszProj_mul_lin_iff hp, rieszCoeff_eq hp]
  constructor
  · rintro ⟨l, -, h⟩ i j hi hj
    have key : ∀ k, c k ≠ 0 → p / 2 * radialMean (p - 2) c k = l := by
      intro k hk
      have h1 : (((p / 2 * radialMean (p - 2) c k : ℝ)) : ℂ) * c k = (l : ℂ) * c k := by
        rw [← h k]
        push_cast
        ring
      exact_mod_cast mul_right_cancel₀ hk h1
    exact mul_left_cancel₀ (show p / 2 ≠ 0 by positivity) ((key i hi).trans (key j hj).symm)
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    refine ⟨p / 2 * radialMean (p - 2) c i,
      mul_pos (by positivity) (radialMean_pos (by linarith) hi), fun j ↦ ?_⟩
    rcases eq_or_ne (c j) 0 with hj | hj
    · simp [hj]
    · rw [h j i hj hi]
      push_cast
      ring

/-- **Theorem 1.3.** If the nonzero coefficients of `φ(z) = ∑ c_j z_j`, `φ ≠ 0`, all have the same
modulus, then `φ` is a Hilbert point in `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem theorem_1_3 {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) (h : SameModulus c) :
    IsHilbertPoint p (lin c) := by
  classical
  have key : ∀ q : ℝ, 1 ≤ q → IsHilbertPoint (.ofReal q) (lin c) := fun q hq ↦
    (isHilbertPoint_lin_iff hq hc).2 fun i j hi hj ↦ radialMean_eq_of_norm_eq (h i j hi hj)
  rcases eq_or_ne p ∞ with rfl | hpt
  · refine isHilbertPoint_top_of_eventually (memHardy_lin c ∞) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using key n (by exact_mod_cast hn)
  · have := key p.toReal (by simpa using ENNReal.toReal_mono hpt hp)
    rwa [ENNReal.ofReal_toReal hpt] at this

/-- **Lemma 3.2.** The orthogonal projection `P₁` on the `1`-homogeneous polynomials,
`P₁ f = ∑ f̂(e_j) z_j`, is a contraction on `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem lemma_3_2 {p : ℝ≥0∞} (hp : 1 ≤ p) {f : (ι → Circle) → ℂ} (hf : MemHardy p f) :
    eLpNorm (lin fun j ↦ coeff f (Finsupp.single j 1)) p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : lin (fun j ↦ coeff f (Finsupp.single j 1)) = (0 : (ι → Circle) → ℂ) := by
      funext z
      simp [lin, linForm]
    simp [this]
  obtain ⟨g, hg, hgc, hle⟩ := (isCoset_degreeOne i₀).isContractiveLp hp f hf.memLp
  have : lin (fun j ↦ coeff f (Finsupp.single j 1)) =ᵐ[haarT ι] g := by
    refine ae_eq_of_coeff_eq ((memHardy_lin _ 1).memLp.integrable le_rfl) (hg.integrable hp) ?_
    rw [hgc, coeff_lin_coeff hf.coeff_eq_zero]
  rw [eLpNorm_congr_ae this]
  exact hle

/-- The formula `P₁ f(z) = ∫ f(z₁ ζ, …, z_d ζ) conj(ζ) dm₁(ζ)` in the proof of Lemma 3.2. -/
theorem lin_coeff_eq_integral {f : (ι → Circle) → ℂ} (hf : MemHardy 1 f) :
    lin (fun j ↦ coeff f (Finsupp.single j 1)) =ᵐ[haarT ι]
      fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * conj (w : ℂ) ∂haarC := by
  classical
  have hfi : Integrable f (haarT ι) := hf.memLp.integrable le_rfl
  have hF : Integrable (fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * conj (w : ℂ) ∂haarC)
      (haarT ι) := by
    have hsk : MeasurePreserving (fun x : Circle × (ι → Circle) ↦ (x.1, x.2 * fun _ ↦ x.1))
        (haarC.prod (haarT ι)) (haarC.prod (haarT ι)) :=
      (MeasurePreserving.id haarC).skew_product (g := fun w z ↦ z * fun _ ↦ w)
        (by fun_prop) (.of_forall fun w ↦ map_mul_right_eq_self (haarT ι) _)
    have h1 : Integrable (fun x : Circle × (ι → Circle) ↦ f (x.2 * fun _ ↦ x.1))
        (haarC.prod (haarT ι)) :=
      (measurePreserving_snd.comp hsk).integrable_comp_of_integrable hfi
    have h2 : Integrable (fun x : Circle × (ι → Circle) ↦
        f (x.2 * fun _ ↦ x.1) * conj (x.1 : ℂ)) (haarC.prod (haarT ι)) :=
      h1.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x ↦ by simp)
    exact h2.integral_prod_right
  refine ae_eq_of_coeff_eq ((memHardy_lin _ 1).memLp.integrable le_rfl) hF ?_
  have h := example_2_2 hfi 1
  have hw : (fun z : ι → Circle ↦ ∫ w : Circle, f (fun i ↦ z i * w) * (w : ℂ) ^ (-1 : ℤ)
      ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) =
      fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * conj (w : ℂ) ∂haarC := by
    funext z
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [zpow_neg_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rw [hw] at h
  rw [h, coeff_lin_coeff hf.coeff_eq_zero]

/-- `‖∑ c_j z_j‖_∞ = ∑ |c_j|`. -/
theorem eLpNorm_top_lin (c : ι → ℂ) :
    eLpNorm (lin c) ∞ (haarT ι) = ENNReal.ofReal (∑ j, ‖c j‖) := by
  have hn : ∀ z : ι → Circle, ‖lin c z‖ ≤ ∑ j, ‖c j‖ := fun z ↦
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp)
  refine le_antisymm ?_ ?_
  · rw [eLpNorm_exponent_top (memHardy_lin c 1).memLp.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hn)
  have hu : ∀ j, ∃ u : Circle, c j * u = ‖c j‖ := by
    intro j
    refine ⟨Circle.exp (-(c j).arg), ?_⟩
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (c j)]
    rw [Circle.coe_exp, mul_assoc, ← Complex.exp_add]
    simp
  choose u hu using hu
  have hz : lin c u = ((∑ j, ‖c j‖ : ℝ) : ℂ) := by
    simp [lin, linForm, hu]
  have hcont : Continuous (lin c) := by
    unfold lin linForm
    fun_prop
  refine le_of_eq_of_le ?_ (enorm_le_eLpNorm_top hcont u)
  rw [hz, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- The norm of `φ(z) = ∑ c_j z_j` in `(H^∞(𝕋^d))*` is `max |c_j|`. -/
theorem dualNorm_top_lin (c : ι → ℂ) : dualNorm ∞ (lin c) = ⨆ j, ‖c j‖ₑ := by
  classical
  have hφ : Integrable (lin c) (haarT ι) := (memHardy_lin c 1).memLp.integrable le_rfl
  have hcoeff : coeff (lin c) = coeff (trigPoly (∑ j, Finsupp.single (Finsupp.single j 1) (c j))) :=
    congrArg coeff (funext (lin_eq_trigPoly c))
  rw [coeff_trigPoly] at hcoeff
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup_le fun j ↦ ?_)
  · have hpair : pairing (trigPoly a) (lin c) =
        ∑ j, a (Finsupp.single j 1) * conj (c j) := by
      have hself : pairing (trigPoly a) (lin c) =
          ∑ α ∈ a.support, a α * conj (coeff (lin c) α) := pairing_trigPoly hφ a
      rw [hself, hcoeff]
      simp only [Finsupp.finsetSum_apply, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (Finsupp.single j 1)]
      · simp
      · intro α _ hα
        simp [Ne.symm hα]
      · intro h
        simp [Finsupp.notMem_support_iff.1 h]
    have hP := lemma_3_2 le_top (memHardy_trigPoly ha ∞)
    rw [coeff_trigPoly, eLpNorm_top_lin] at hP
    refine ENNReal.div_le_of_le_mul ?_
    calc ‖pairing (trigPoly a) (lin c)‖ₑ
        ≤ ∑ j, ‖a (Finsupp.single j 1) * conj (c j)‖ₑ := by
          rw [hpair]
          exact eNorm_sum_le _ _
      _ ≤ ∑ j, (⨆ i, ‖c i‖ₑ) * ‖a (Finsupp.single j 1)‖ₑ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [eNorm_mul, RCLike.eNorm_conj, mul_comm]
          gcongr
          exact le_iSup (fun i ↦ ‖c i‖ₑ) j
      _ = (⨆ i, ‖c i‖ₑ) * ENNReal.ofReal (∑ j, ‖a (Finsupp.single j 1)‖) := by
          rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
          simp only [ofReal_norm]
      _ ≤ _ := by gcongr
  · set a : (ι →₀ ℤ) →₀ ℂ := Finsupp.single (Finsupp.single j 1) 1 with ha
    have han : IsAnalytic a := by
      intro α hα
      rw [Finset.mem_coe] at hα
      have := Finset.mem_singleton.1 (Finsupp.support_single_subset hα)
      subst this
      intro i
      exact Finsupp.single_nonneg.2 zero_le_one i
    refine le_iSup₂_of_le a han ?_
    have hpair : pairing (trigPoly a) (lin c) = conj (c j) := by
      rw [pairing_trigPoly hφ, ha, Finsupp.sum_single_index (by simp), one_mul]
      exact congrArg conj (coeff_lin_single c j)
    have hle : eLpNorm (trigPoly a) ∞ (haarT ι) ≤ 1 := by
      rw [eLpNorm_exponent_top (continuous_trigPoly a).aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun z ↦ ?_)).trans (by simp)
      rw [ha, trigPoly_single, one_mul, norm_mono]
    rw [hpair, RCLike.eNorm_conj]
    calc ‖c j‖ₑ = ‖c j‖ₑ / 1 := (div_one _).symm
      _ ≤ _ := ENNReal.div_le_div_left hle _

/-- **Theorem 1.4.** Let `2 < p ≤ ∞`. If `φ(z) = ∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`, then
the nonzero coefficients of `φ` all have the same modulus. -/
theorem theorem_1_4 {p : ℝ≥0∞} (hp : 2 < p) {c : ι → ℂ} (h : IsHilbertPoint p (lin c)) :
    SameModulus c := by
  classical
  have h0 : ¬ lin c =ᵐ[haarT ι] 0 := h.ne_zero
  have hc : c ≠ 0 := by rwa [ne_eq, ← lin_ae_eq_zero_iff]
  rcases eq_or_ne p ∞ with rfl | hpt
  · have h2 := (theorem_2_2_b le_top (memHardy_lin c ∞) (memHardy_lin c 2) h0).1 h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun j ↦ ‖c j‖
    have hsup : ⨆ j, ‖c j‖ₑ = ENNReal.ofReal ‖c m‖ := by
      rw [ofReal_norm]
      refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup (fun j ↦ ‖c j‖ₑ) m)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hm j)
    rw [eLpNorm_top_lin, dualNorm_top_lin, hsup, sq_eLpNorm_two_lin,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), Finset.sum_mul] at h2
    have hz : ∑ j, ‖c j‖ * (‖c m‖ - ‖c j‖) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← sq, h2, sub_self]
    have key : ∀ j, c j ≠ 0 → ‖c j‖ = ‖c m‖ := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (norm_nonneg (c i)) (sub_nonneg.2 (hm i))).1 hz j (Finset.mem_univ j)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (norm_eq_zero.1 h) hj
      · linarith
    intro i j hi hj
    rw [key i hi, key j hj]
  · have hq : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
    rw [← ENNReal.ofReal_toReal hpt] at h
    rw [isHilbertPoint_lin_iff (by linarith) hc] at h
    intro i j hi hj
    rcases lt_trichotomy ‖c i‖ ‖c j‖ with hlt | heq | hlt
    · exact absurd (h j i hj hi) (radialMean_lt hq hi hlt).ne
    · exact heq
    · exact absurd (h i j hi hj) (radialMean_lt hq hj hlt).ne

/-- For `d = 2` the conclusion of Theorem 1.4 holds also for `1 ≤ p < 2`. -/
theorem sameModulus_of_isHilbertPoint_two_variables {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≠ 2)
    {c : Fin 2 → ℂ} (h : IsHilbertPoint p (lin c)) : SameModulus c := by
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  swap
  · exact theorem_1_4 hgt h
  have hpt : p ≠ ∞ := (hlt.trans_le le_top).ne
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq2 : p.toReal < 2 := by simpa using (ENNReal.toReal_lt_toReal hpt (by simp)).2 hlt
  have hc : c ≠ 0 := by
    rw [ne_eq, ← lin_ae_eq_zero_iff]
    exact h.ne_zero
  rw [← ENNReal.ofReal_toReal hpt, isHilbertPoint_lin_iff hq hc] at h
  have main : c 0 ≠ 0 → c 1 ≠ 0 → ‖c 0‖ = ‖c 1‖ := by
    intro h0 h1
    have heq := h 0 1 h0 h1
    have hcongr : ∀ j, radialMean (p.toReal - 2) c j =
        radialMean (p.toReal - 2) ![(‖c 0‖ : ℂ), ‖c 1‖] j := fun j ↦
      radialMean_congr (fun i ↦ by fin_cases i <;> simp) j
    rw [hcongr, hcongr] at heq
    rcases lt_trichotomy ‖c 0‖ ‖c 1‖ with hlt' | he | hlt'
    · have h3 := lemma_3_3 hq hq2 (norm_pos_iff.2 h0) hlt'
      have hsw : ![(‖c 1‖ : ℂ), ‖c 0‖] = ![(‖c 0‖ : ℂ), ‖c 1‖] ∘ Equiv.swap 0 1 := by
        funext i
        fin_cases i <;> simp
      rw [hsw, radialMean_comp_equiv, radialMean_comp_equiv, Equiv.swap_apply_right,
        Equiv.swap_apply_left, heq] at h3
      exact absurd h3 (lt_irrefl _)
    · exact he
    · have h3 := lemma_3_3 hq hq2 (norm_pos_iff.2 h1) hlt'
      rw [heq] at h3
      exact absurd h3 (lt_irrefl _)
  intro i j hi hj
  fin_cases i <;> fin_cases j
  · rfl
  · exact main hi hj
  · exact (main hj hi).symm
  · rfl

/-- **Conjecture 3.1** of the paper: Theorem 1.4 holds for `1 ≤ p < 2`. It is true for `d = 2`
(`sameModulus_of_isHilbertPoint_two_variables`) and **false** for `d = 3`
(`not_conjecture31`). -/
@[expose] def Conjecture31 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ p → p < 2 → ∀ c : Fin d → ℂ,
    IsHilbertPoint (.ofReal p) (lin c) → SameModulus c

/-- The polynomials `∑ c_j z_j` whose coefficients have the same positive modulus maximize
`‖φ‖_∞ / ‖φ‖₂` among all the `1`-homogeneous polynomials (after Theorem 1.3). -/
theorem sum_norm_le_sqrt_card_mul_norm2 (c : ι → ℂ) :
    ∑ j, ‖c j‖ ≤ √(Fintype.card ι) * norm2 c ∧
      (∑ j, ‖c j‖ = √(Fintype.card ι) * norm2 c ↔ ∀ i j, ‖c i‖ = ‖c j‖) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set S := ∑ j, ‖c j‖ with hS
  set T := ∑ j, ‖c j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hR : √n * norm2 c = √(n * T) := (Real.sqrt_mul hn0 _).symm
  have key : ∑ i, ∑ j, (‖c i‖ - ‖c j‖) ^ 2 = 2 * (n * T - S ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hn, ← hS, ← hT]
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, (‖c i‖ - ‖c j‖) ^ 2 := by positivity
  have hle : S ^ 2 ≤ n * T := by linarith
  have hnT : 0 ≤ n * T := (sq_nonneg S).trans hle
  rw [hR]
  refine ⟨Real.le_sqrt_of_sq_le hle, ?_⟩
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq hnT hS0]
  have hz : (∑ i, ∑ j, (‖c i‖ - ‖c j‖) ^ 2 = 0) ↔ ∀ i j, ‖c i‖ = ‖c j‖ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun i ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity]
    simp [sub_eq_zero]
  rw [← hz, key]
  constructor <;> intro h <;> linarith

/-- The remark after Theorem 6.1: `∑ c_j z_j^m`, `m ≥ 1`, is a Hilbert point in `H^p(𝕋^d)` for every
`1 ≤ p ≤ ∞`, if the nonzero coefficients have the same modulus. -/
theorem isHilbertPoint_sum_pow {p : ℝ≥0∞} (hp : 1 ≤ p) {m : ℕ} (hm : 0 < m) {c : ι → ℂ}
    (hc : c ≠ 0) (h : SameModulus c) :
    IsHilbertPoint p fun z : ι → Circle ↦ ∑ j, c j * (z j : ℂ) ^ m := by
  classical
  set M := monoMap (fun k : ι ↦ Finsupp.single k (m : ℤ)) with hMdef
  have hM : ∀ (z : ι → Circle) k, M z k = z k ^ m := by
    intro z k
    refine Circle.ext ?_
    rw [hMdef, coe_monoMap, mono_single, zpow_natCast, Circle.coe_pow]
  have hF : (fun z : ι → Circle ↦ ∑ j, c j * (z j : ℂ) ^ m) = lin c ∘ M := by
    funext z
    simp [lin, linForm, hM]
  rw [hF]
  have key : ∀ q : ℝ, 1 ≤ q → IsHilbertPoint (.ofReal q) (lin c ∘ M) := by
    intro q hq
    have h1 := theorem_1_3 (p := .ofReal q) (by simpa using hq) hc h
    have h0 : ¬ lin c =ᵐ[haarT ι] 0 := h1.ne_zero
    rw [theorem_2_2_a (by simpa using hq) ENNReal.ofReal_ne_top (memHardy_lin c _) h0] at h1
    obtain ⟨l, hl, hr⟩ := h1
    refine (theorem_2_2_a (by simpa using hq) ENNReal.ofReal_ne_top
      (memHardy_comp_monoMap hm (memHardy_lin c _) (by simpa using hq))
      (fun h2 ↦ h0 ?_)).2 ⟨l, hl, isRieszProj_comp_monoMap hm hr⟩
    exact (ae_comp_monoMap_iff hm (memHardy_lin c 1).memLp.aestronglyMeasurable).1 h2
  rcases eq_or_ne p ∞ with rfl | hpt
  · refine isHilbertPoint_top_of_eventually
      (memHardy_comp_monoMap hm (memHardy_lin c ∞) le_top) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using key n (by exact_mod_cast hn)
  · have := key p.toReal (by simpa using ENNReal.toReal_mono hpt hp)
    rwa [ENNReal.ofReal_toReal hpt] at this

end HilbertPoints
