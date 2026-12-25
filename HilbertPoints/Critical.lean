/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert

/-!
# Critical points of Khinchin's functional

Lemma 1.5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-! ### Lemmas on `norm2` and on the Hilbert points, also used for the dynamics -/

/-- `norm2` is the norm of the Euclidean space. -/
theorem norm2_eq_norm (c : ι → ℂ) : norm2 c = ‖WithLp.toLp 2 c‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- `norm2 c > 0` for `c ≠ 0`. -/
theorem norm2_pos {c : ι → ℂ} (hc : c ≠ 0) : 0 < norm2 c := by
  rw [norm2_eq_norm, norm_pos_iff]
  simpa using hc

/-- `norm2` is homogeneous. -/
theorem norm2_const_mul (a : ℂ) (c : ι → ℂ) : norm2 (fun j ↦ a * c j) = ‖a‖ * norm2 c := by
  rw [norm2_eq_norm, norm2_eq_norm, ← norm_smul]
  rfl

/-- `norm2 c ^ 2 = ∑ |c_j|²`. -/
theorem sq_norm2 (c : ι → ℂ) : norm2 c ^ 2 = ∑ j, ‖c j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `c ≠ 0`, `∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`, `1 ≤ p < ∞`, if and only if the
coefficients of `P(|φ|^{p-2} φ)` are a positive multiple of `c`. -/
theorem isHilbertPoint_lin_iff_rieszCoeff (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    IsHilbertPoint (.ofReal p) (lin c) ↔
      ∃ l : ℝ, 0 < l ∧ ∀ j, rieszCoeff p c j = l * c j := by
  have h1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have h0 : ¬ lin c =ᵐ[haarT ι] 0 := fun h ↦ hc (lin_ae_eq_zero_iff.1 h)
  have hr := isRieszProj_lin hp c
  have hlin : ∀ l : ℝ, (fun z ↦ (l : ℂ) * lin c z) = lin fun j ↦ (l : ℂ) * c j := fun l ↦ by
    funext z
    simp only [lin, linForm, Finset.mul_sum, mul_assoc]
  rw [theorem_2_2_a h1 ENNReal.ofReal_ne_top (memHardy_lin c _) h0,
    ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hae := hr.ae_eq h
    rw [hlin] at hae
    have hsub : lin (fun j ↦ rieszCoeff p c j - l * c j) =ᵐ[haarT ι] 0 := by
      filter_upwards [hae] with z hz
      simp only [lin, linForm, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hz ⊢
      rw [hz, sub_self]
    exact sub_eq_zero.1 (congrFun (lin_ae_eq_zero_iff.1 hsub) j)
  · rwa [hlin, ← funext h]

/-! ### The functional `𝒦_p` -/

/-- `𝒦_p` is a norm. -/
theorem khinchin_smul (p : ℝ) (a : ℂ) (c : ι → ℂ) : khinchin p (a • c) = ‖a‖ * khinchin p c := by
  have h : lin (a • c) = a • lin c := by
    funext z
    simp only [lin, linForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [khinchin, khinchin, h, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- `𝒦_p(c)^p = ∫ |∑ c_j z_j|^p dm_d`. -/
theorem khinchin_rpow (hp : 0 < p) (c : ι → ℂ) :
    khinchin p c ^ p = ∫ z, ‖lin c z‖ ^ p ∂haarT ι := by
  have h0 : 0 ≤ ∫ z, ‖lin c z‖ ^ p ∂haarT ι :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [khinchin, (memHardy_lin c (.ofReal p)).memLp.eLpNorm_eq_integral_rpow_norm
    (by simpa using hp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_rpow h0 hp.ne']

/-- `𝒦_p(c) > 0` for `c ≠ 0`. -/
theorem khinchin_pos (hp : 0 < p) {c : ι → ℂ} (hc : c ≠ 0) : 0 < khinchin p c := by
  have hm := (memHardy_lin c (.ofReal p)).memLp
  refine ENNReal.toReal_pos (fun h ↦ hc (lin_ae_eq_zero_iff.1 ?_)) hm.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff (by simpa using hp)).1 h

/-! ### The derivative -/

/-- The `ℝ`-linear map `x ↦ ∑ x_j z_j`. -/
private def linCLM (z : ι → Circle) : (ι → ℂ) →L[ℝ] ℂ :=
  ∑ j, (ContinuousLinearMap.mul ℝ ℂ (z j : ℂ)).comp (ContinuousLinearMap.proj j)

private lemma linCLM_apply (z : ι → Circle) (x : ι → ℂ) : linCLM z x = lin x z := by
  simp [linCLM, lin, linForm, mul_comm]

private lemma continuous_linCLM : Continuous (linCLM : (ι → Circle) → (ι → ℂ) →L[ℝ] ℂ) :=
  continuous_finsetSum _ fun j _ ↦
    (((ContinuousLinearMap.compL ℝ (ι → ℂ) ℂ ℂ).flip (ContinuousLinearMap.proj j)).continuous.comp
      ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply j))))

private lemma continuous_lin (x : ι → ℂ) : Continuous (lin x) :=
  continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_subtypeVal.comp (continuous_apply j))

private lemma norm_lin_le (x : ι → ℂ) (z : ι → Circle) : ‖lin x z‖ ≤ Fintype.card ι * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  rw [norm_mul, Circle.norm_coe, mul_one]
  exact norm_le_pi_norm x j

private lemma abs_rpow_sub_rpow_le (hp : 1 ≤ p) {M a b : ℝ} (ha : a ∈ Icc 0 M)
    (hb : b ∈ Icc 0 M) : |a ^ p - b ^ p| ≤ p * M ^ (p - 1) * |a - b| := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine (convex_Icc 0 M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ t ^ p) (f' := fun t ↦ p * t ^ (p - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt) (fun t ht ↦ ?_) hb ha
  rw [Real.norm_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg ht.1 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hp0

/-- The derivative of `x ↦ |∑ x_j z_j|^p` at a point where the sum does not vanish. -/
private lemma hasFDerivAt_norm_lin_rpow (p : ℝ) {c : ι → ℂ} {z : ι → Circle}
    (h : lin c z ≠ 0) :
    HasFDerivAt (fun x ↦ ‖lin x z‖ ^ p)
      ((p * ‖lin c z‖ ^ (p - 2)) • (innerSL ℝ (lin c z)).comp (linCLM z)) c := by
  have hsq : ∀ w : ℂ, ∀ q : ℝ, (‖w‖ ^ 2) ^ (q / 2) = ‖w‖ ^ q := fun w q ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
    congr 1
    push_cast
    ring
  have h1 := ((linCLM z).hasFDerivAt (x := c)).norm_sq
  have h2 := h1.rpow_const (p := p / 2) (Or.inl (by simpa [linCLM_apply] using h))
  simp only [linCLM_apply, hsq] at h2
  refine h2.congr_fderiv ?_
  have e : (‖lin c z‖ ^ 2) ^ (p / 2 - 1) = ‖lin c z‖ ^ (p - 2) := by
    rw [← hsq (lin c z) (p - 2)]
    congr 1
    ring
  rw [e, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

private lemma integrable_lin_mul_conj_dualFun (hp : 1 ≤ p) (c v : ι → ℂ) :
    Integrable (fun z ↦ lin v z * conj (dualFun p (lin c) z)) (haarT ι) := by
  have : IsFiniteMeasure (haarT ι) := by unfold haarT; infer_instance
  have hm : Measurable (dualFun p (lin c)) := by
    have := (continuous_lin c).measurable
    unfold dualFun
    fun_prop
  refine Integrable.of_bound ((continuous_lin v).aestronglyMeasurable.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable))
    (Fintype.card ι * ‖v‖ * (∑ j, ‖c j‖) ^ (p - 1)) (.of_forall fun z ↦ ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (norm_lin_le v z) (norm_dualFun_lin_le hp c z) (norm_nonneg _) (by positivity)

/-- `⟨∑ v_j z_j, |φ|^{p-2} φ⟩ = ∑ v_j conj(r_j)`, `φ(z) = ∑ c_j z_j`. -/
private lemma integral_lin_mul_conj_dualFun (hp : 1 ≤ p) (c v : ι → ℂ) :
    ∫ z, lin v z * conj (dualFun p (lin c) z) ∂haarT ι =
      ∑ j, conj (rieszCoeff p c j) * v j := by
  classical
  have hmono : ∀ (j : ι) (z : ι → Circle), mono (Finsupp.single j 1) z = z j := fun j z ↦ by
    simp [mono]
  have hsum : ∀ z, lin v z * conj (dualFun p (lin c) z) =
      ∑ j, v j * (lin (Pi.single j 1) z * conj (dualFun p (lin c) z)) := fun z ↦ by
    simp [lin, linForm, Pi.single_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_lin_mul_conj_dualFun hp c _).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_comm]
  congr 1
  rw [rieszCoeff, coeff, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [lin, linForm, Pi.single_apply, hmono, mul_comm]

/-- The derivative of `𝒦_p^p`: `v ↦ p Re ⟨∑ v_j z_j, |φ|^{p-2} φ⟩`, `φ(z) = ∑ c_j z_j`. -/
theorem exists_hasFDerivAt_khinchin_rpow (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ L : (ι → ℂ) →L[ℝ] ℝ, HasFDerivAt (fun x ↦ khinchin p x ^ p) L c ∧
      ∀ v, L v = p * (∑ j, conj (rieszCoeff p c j) * v j).re := by
  have : IsFiniteMeasure (haarT ι) := by unfold haarT; infer_instance
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set F' : (ι → Circle) → (ι → ℂ) →L[ℝ] ℝ := fun z ↦
    (p * ‖lin c z‖ ^ (p - 2)) • (innerSL ℝ (lin c z)).comp (linCLM z) with hF'
  set M : ℝ := Fintype.card ι * (‖c‖ + 1)
  have hcont : ∀ x : ι → ℂ, Continuous fun z ↦ ‖lin x z‖ ^ p := fun x ↦
    (continuous_lin x).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hF'm : AEStronglyMeasurable F' (haarT ι) := by
    have hm : Measurable fun z ↦ p * ‖lin c z‖ ^ (p - 2) := by
      have := (continuous_lin c).measurable
      fun_prop
    exact hm.aestronglyMeasurable.smul
      (((innerSL ℝ).continuous.comp (continuous_lin c)).clm_comp
        continuous_linCLM).aestronglyMeasurable
  have hlip : ∀ z : ι → Circle, LipschitzOnWith
      (Real.nnabs (p * M ^ (p - 1) * Fintype.card ι)) (fun x ↦ ‖lin x z‖ ^ p)
      (Metric.ball c 1) := fun z ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hmem : ∀ w ∈ Metric.ball c 1, ‖lin w z‖ ∈ Icc 0 M := fun w hw ↦ by
      refine ⟨norm_nonneg _, (norm_lin_le w z).trans ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := norm_le_norm_add_norm_sub' w c
      rw [mem_ball_iff_norm] at hw
      linarith
    have h0 : 0 ≤ p * M ^ (p - 1) := by positivity
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg h0 (Nat.cast_nonneg _)), Real.dist_eq,
      mul_assoc (p * M ^ (p - 1)), dist_eq_norm]
    refine (abs_rpow_sub_rpow_le hp (hmem x hx) (hmem y hy)).trans
      (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) h0)
    rw [← linCLM_apply, ← linCLM_apply, ← map_sub, linCLM_apply]
    exact norm_lin_le _ _
  obtain ⟨hint, hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := haarT ι)
    (F := fun x z ↦ ‖lin x z‖ ^ p) (F' := F') (x₀ := c) (Metric.ball_mem_nhds c one_pos)
    (.of_forall fun x ↦ (hcont x).aestronglyMeasurable)
    ((hcont c).integrable_of_hasCompactSupport (.of_compactSpace _)) hF'm
    (.of_forall hlip) (integrable_const _)
    (by
      filter_upwards [ae_lin_ne_zero hc] with z hz
      exact hasFDerivAt_norm_lin_rpow p hz)
  refine ⟨∫ z, F' z ∂haarT ι,
    hder.congr_of_eventuallyEq (.of_forall fun x ↦ khinchin_rpow hp0 x), fun v ↦ ?_⟩
  have hpt : ∀ z, F' z v = p * (lin v z * conj (dualFun p (lin c) z)).re := fun z ↦ by
    simp only [hF', smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, linCLM_apply, Complex.inner, smul_eq_mul, dualFun, map_mul,
      Complex.conj_ofReal]
    rw [mul_left_comm (lin v z), Complex.re_ofReal_mul, mul_assoc]
  rw [ContinuousLinearMap.integral_apply hint]
  simp_rw [hpt]
  rw [integral_const_mul, ← integral_lin_mul_conj_dualFun hp]
  exact congrArg (p * ·) (integral_re (integrable_lin_mul_conj_dualFun hp c v))

/-- `𝒦_p` is differentiable at `c ≠ 0`, `p ≥ 1`. -/
theorem exists_hasFDerivAt_khinchin (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ L : (ι → ℂ) →L[ℝ] ℝ, HasFDerivAt (khinchin p) L c ∧
      ∀ v, L v = khinchin p c ^ (1 - p) * (∑ j, conj (rieszCoeff p c j) * v j).re := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hK := khinchin_pos hp0 hc
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_khinchin_rpow hp hc
  have h := hL.rpow_const (p := p⁻¹) (Or.inl (Real.rpow_pos_of_pos hK p).ne')
  have e : (khinchin p c ^ p) ^ (p⁻¹ - 1) = khinchin p c ^ (1 - p) := by
    rw [← Real.rpow_mul hK.le, mul_sub, mul_inv_cancel₀ hp0.ne', mul_one]
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_), fun v ↦ ?_⟩
  · exact (Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne').symm
  · rw [e, smul_apply, hLv, smul_eq_mul]
    field_simp

/-! ### Lemma 1.5 -/

/-- **Lemma 1.5.** For `1 ≤ p < ∞`, a point `c` of the unit sphere of `ℂ^d` is a critical point of
`𝒦_p` on the sphere if and only if `∑ c_j z_j` is a Hilbert point in `H^p(𝕋^d)`. -/
theorem lemma_1_5 (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1) :
    IsCriticalOnSphere (khinchin p) c ↔ IsHilbertPoint (.ofReal p) (lin c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc0 : c ≠ 0 := fun h ↦ by simp [h, norm2] at hc
  have hK := khinchin_pos hp0 hc0
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_khinchin hp hc0
  have hcrit : IsCriticalOnSphere (khinchin p) c ↔
      ∀ v : ι → ℂ, (∑ j, conj (c j) * v j).re = 0 →
        (∑ j, conj (rieszCoeff p c j) * v j).re = 0 := by
    have key : ∀ v, L v = 0 ↔ (∑ j, conj (rieszCoeff p c j) * v j).re = 0 := fun v ↦ by
      rw [hLv, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hK _).ne']
    constructor
    · rintro ⟨L', hL', h⟩ v hv
      rw [← key, hL.unique hL']
      exact h v hv
    · exact fun h ↦ ⟨L, hL, fun v hv ↦ (key v).2 (h v hv)⟩
  rw [hcrit, isHilbertPoint_lin_iff_rieszCoeff hp hc0]
  constructor
  · intro h
    set l : ℝ := (∑ j, conj (c j) * rieszCoeff p c j).re with hl
    set v : ι → ℂ := fun j ↦ rieszCoeff p c j - l * c j with hv
    have hcc : (∑ j, conj (c j) * c j).re = 1 := by
      have : (∑ j, conj (c j) * c j) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' _
      rw [this, Complex.ofReal_re, ← sq_norm2, hc, one_pow]
    have h1 : (∑ j, conj (c j) * v j).re = 0 := by
      simp only [hv, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (l : ℂ), ← Finset.mul_sum,
        Complex.sub_re, Complex.re_ofReal_mul]
      rw [hcc, mul_one, ← hl, sub_self]
    have h2 := h v h1
    have h3 : (∑ j, ‖v j‖ ^ 2) = 0 := by
      have e : ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) =
          (∑ j, conj (rieszCoeff p c j) * v j) - l * ∑ j, conj (c j) * v j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.conj_mul']
        simp only [hv, map_sub, map_mul, Complex.conj_ofReal]
        ring
      have := congrArg Complex.re e
      rwa [Complex.ofReal_re, Complex.sub_re, Complex.re_ofReal_mul, h1, h2, mul_zero,
        sub_zero] at this
    have hv0 : ∀ j, rieszCoeff p c j = l * c j := fun j ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h3 j (Finset.mem_univ _)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    refine ⟨l, ?_, hv0⟩
    have hpair := pairing_dualFun (p := .ofReal p) (ENNReal.one_le_ofReal.2 hp)
      ENNReal.ofReal_ne_top (lin c)
    rw [ENNReal.toReal_ofReal hp0.le, pairing, integral_lin_mul_conj_dualFun hp,
      ← khinchin_rpow hp0] at hpair
    have : l = khinchin p c ^ p := by
      rw [← Complex.ofReal_re (khinchin p c ^ p), ← hpair, hl, ← Complex.conj_re, map_sum]
      simp [mul_comm]
    rw [this]
    exact Real.rpow_pos_of_pos hK p
  · rintro ⟨l, -, h⟩ v hv
    simp only [h, map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum,
      Complex.re_ofReal_mul, hv, mul_zero]

/-- A maximum point of `𝒦_p` on the unit sphere is a critical point. -/
theorem isCriticalOnSphere_of_isMaxOn (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1)
    (hmax : ∀ x : ι → ℂ, norm2 x = 1 → khinchin p x ≤ khinchin p c) :
    IsCriticalOnSphere (khinchin p) c := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h, norm2] at hc
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_khinchin hp hc0
  refine ⟨L, hL, fun v hv ↦ ?_⟩
  have hle : ∀ x : ι → ℂ, khinchin p x ≤ khinchin p c * norm2 x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 := khinchin_smul p 0 (0 : ι → ℂ)
      rw [zero_smul, norm_zero, zero_mul] at h0
      simp [h0, norm2]
    have hn := norm2_pos hx
    set y : ι → ℂ := fun j ↦ ((norm2 x)⁻¹ : ℝ) * x j with hy
    have hy1 : norm2 y = 1 := by
      rw [hy, norm2_const_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne']
    have hxy : x = (norm2 x : ℂ) • y := by
      funext j
      simp [hy, hn.ne']
    calc khinchin p x = norm2 x * khinchin p y := by
          conv_lhs => rw [hxy]
          rw [khinchin_smul, Complex.norm_real, Real.norm_of_nonneg hn.le]
      _ ≤ norm2 x * khinchin p c := mul_le_mul_of_nonneg_left (hmax y hy1) hn.le
      _ = _ := mul_comm _ _
  set S : ℝ := ∑ j, ‖v j‖ ^ 2
  have hnorm : ∀ t : ℝ, norm2 (c + t • v) = √(1 + t ^ 2 * S) := fun t ↦ by
    have e : ∀ j, ‖(c + t • v) j‖ ^ 2 =
        ‖c j‖ ^ 2 + 2 * t * (conj (c j) * v j).re + t ^ 2 * ‖v j‖ ^ 2 := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [norm2]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
    rw [hv, ← sq_norm2, hc, one_pow, mul_zero, add_zero]
  have h1 : HasDerivAt (fun t : ℝ ↦ khinchin p (c + t • v)) (L v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ c + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
    exact hL.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2 * S)) 0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const S).const_add 1).sqrt (by simp)
    simpa using this
  have h3 := h1.sub (h2.const_mul (khinchin p c))
  rw [mul_zero, sub_zero] at h3
  refine IsLocalMax.hasDerivAt_eq_zero (.of_forall fun t ↦ ?_) h3
  have h0 : khinchin p (c + (0 : ℝ) • v) - khinchin p c * √(1 + 0 ^ 2 * S) = 0 := by simp
  simp only [Pi.sub_apply, h0, sub_nonpos]
  rw [← hnorm]
  exact hle _

end HilbertPoints
