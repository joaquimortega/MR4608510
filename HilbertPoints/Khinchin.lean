/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Critical
public import HilbertPoints.SteinhausLimit

/-!
# Khinchin's inequality for Steinhaus variables

Section 5: Lemma 5.1 and Theorem 5.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- `𝒦_p(c)` depends only on the moduli of the coefficients. -/
theorem khinchin_congr (p : ℝ) {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) :
    khinchin p c = khinchin p c' := by
  choose u hcu using fun i ↦ exists_eq_mul_circle_of_norm_eq (h i)
  have hlin : lin c' = lin c ∘ (u * ·) := by
    funext z
    simp only [Function.comp, lin, linForm, Pi.mul_apply, Circle.coe_mul, ← mul_assoc, ← hcu]
  rw [khinchin, khinchin, hlin, eLpNorm_comp_measurePreserving
    (continuous_lin c).aestronglyMeasurable (measurePreserving_mul_left (haarT ι) u)]

/-- Variables with coefficient `0` can be removed, and the others can be permuted. -/
theorem khinchin_comp_injective (p : ℝ) {κ : Type*} [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) {c : ι → ℂ} (h : ∀ i ∉ range e, c i = 0) :
    khinchin p (c ∘ e) = khinchin p c := by
  let R : (ι → Circle) →* (κ → Circle) :=
    { toFun := fun z k ↦ z (e k)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective R := fun w ↦
    ⟨Function.extend e w 1, funext fun k ↦ he.extend_apply w 1 k⟩
  have hR : MeasurePreserving R (haarT ι) (haarT κ) :=
    R.measurePreserving (continuous_pi fun k ↦ continuous_apply (e k)) hsurj (by simp)
  have hlin : lin c = lin (c ∘ e) ∘ R := by
    funext z
    exact (Fintype.sum_of_injective e he (fun k ↦ c (e k) * (z (e k) : ℂ))
      (fun i ↦ c i * (z i : ℂ)) (fun i hi ↦ by simp [h i hi]) fun _ ↦ rfl).symm
  rw [khinchin, khinchin, hlin, eLpNorm_comp_measurePreserving
    (continuous_lin (c ∘ e)).aestronglyMeasurable hR]

/-- The norm does not change if variables with coefficient `0` are added. -/
theorem khinchin_snoc_zero (p : ℝ) {d : ℕ} (c : Fin d → ℂ) :
    khinchin p (Fin.snoc c 0 : Fin (d + 1) → ℂ) = khinchin p c := by
  have h := khinchin_comp_injective p (Fin.castSucc_injective d)
    (c := (Fin.snoc c 0 : Fin (d + 1) → ℂ)) fun i hi ↦ by
      induction i using Fin.lastCases with
      | last => simp
      | cast j => exact absurd (mem_range_self j) hi
  have e : (Fin.snoc c 0 : Fin (d + 1) → ℂ) ∘ Fin.castSucc = c := by
    funext j
    simp
  rw [← h, e]

/-- The derivative of `Φ(t) = ‖φ_t‖_p^p` in the proof of Lemma 5.1, for `φ_t = ∑ √(s_j(t)) z_j`:
`Φ'(t) = (p²/4) ∑ s_j'(t) ∫₀¹ ∫ |(φ_t)_j(ζ, r)|^{p-2} dm_d(ζ) 2r dr`. -/
theorem hasDerivAt_khinchin_sqrt [DecidableEq ι] (hp : 1 ≤ p) {s : ι → ℝ → ℝ} {s' : ι → ℝ} {t : ℝ}
    (hs : ∀ j, HasDerivAt (s j) (s' j) t) (h0 : ∀ j, 0 < s j t) :
    HasDerivAt (fun t ↦ khinchin p (fun j ↦ (√(s j t) : ℂ)) ^ p)
      (p ^ 2 / 4 * ∑ j, s' j * radialMean (p - 2) (fun j ↦ (√(s j t) : ℂ)) j) t := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (fun t ↦ khinchin p (fun j ↦ (√(s j t) : ℂ)) ^ p) = fun _ ↦ 0 := by
      funext t
      have : lin (fun j ↦ (√(s j t) : ℂ)) = 0 := by
        funext z
        simp [lin, linForm]
      rw [khinchin, this, eLpNorm_zero, ENNReal.toReal_zero, Real.zero_rpow hp0.ne']
    rw [h]
    simpa using hasDerivAt_const t (0 : ℝ)
  have hc0 : (fun j ↦ (√(s j t) : ℂ)) ≠ 0 := by
    obtain ⟨j⟩ := hι
    intro h
    have := congrFun h j
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (Real.sqrt_pos.2 (h0 j)).ne' this
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_khinchin_rpow hp hc0
  have hc : HasDerivAt (fun t ↦ fun j ↦ (√(s j t) : ℂ))
      (fun j ↦ ((s' j / (2 * √(s j t)) : ℝ) : ℂ)) t :=
    hasDerivAt_pi.2 fun j ↦ ((hs j).sqrt (h0 j).ne').ofReal_comp
  refine (hL.comp_hasDerivAt t hc).congr_deriv ?_
  rw [hLv, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsj : √(s j t) ≠ 0 := (Real.sqrt_pos.2 (h0 j)).ne'
  have e := rieszCoeff_of_eq_ofReal hp (c := fun j ↦ (√(s j t) : ℂ)) (j := j) rfl
  rw [e, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp
  ring

/-- The squares of the coefficients on the path of the proof of Lemma 5.1: `(1 - t) / d` for the
first `d` variables and `t` for the last one. -/
private def pathSq (d : ℕ) (j : Fin (d + 1)) (t : ℝ) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin d ↦ (1 - t) / d) t j

/-- The coefficients on the path of the proof of Lemma 5.1. -/
private def pathCoeff (d : ℕ) (t : ℝ) (j : Fin (d + 1)) : ℂ := (√(pathSq d j t) : ℂ)

/-- The value of `pathSq` at the last variable. -/
private lemma pathSq_last (d : ℕ) (t : ℝ) : pathSq d (Fin.last d) t = t := by
  simp [pathSq]

/-- The value of `pathSq` at the other variables. -/
private lemma pathSq_castSucc (d : ℕ) (j : Fin d) (t : ℝ) :
    pathSq d j.castSucc t = (1 - t) / d := by
  simp [pathSq]

/-- `Φ(t) = 𝒦_p(c(t))^p` is continuous on `[0, 1 / (d + 1)]`. -/
private lemma continuousOn_khinchin_path (hp : 1 ≤ p) {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (fun t ↦ khinchin p (pathCoeff d t) ^ p) (Icc 0 (1 / (d + 1))) := by
  intro t ht
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ht1 : t < 1 := ht.2.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hc0 : pathCoeff d t ≠ 0 := by
    intro h
    have h1 := congrFun h (⟨0, hd⟩ : Fin d).castSucc
    simp only [pathCoeff, pathSq_castSucc, Pi.zero_apply, Complex.ofReal_eq_zero] at h1
    exact (Real.sqrt_pos.2 (div_pos (by linarith) hd0)).ne' h1
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_khinchin_rpow hp hc0
  have hcc : Continuous (pathCoeff d) := by
    refine continuous_pi fun j ↦ Complex.continuous_ofReal.comp (Continuous.sqrt ?_)
    induction j using Fin.lastCases with
    | last => rw [funext (pathSq_last d)]; exact continuous_id'
    | cast j => rw [funext (pathSq_castSucc d j)]; fun_prop
  exact (hL.continuousAt.comp (f := pathCoeff d) hcc.continuousAt).continuousWithinAt

/-- `Φ'(t) > 0` for `0 < t < 1 / (d + 1)`, by the formula for `Φ'` and Lemma 3.1. -/
private lemma deriv_khinchin_path_pos (hp : 2 < p) {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / (d + 1))) :
    0 < deriv (fun t ↦ khinchin p (pathCoeff d t) ^ p) t := by
  have hp1 : 1 ≤ p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have htd : t < (1 - t) / d := by
    rw [lt_div_iff₀ hd0]
    have := ht.2
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hpos : ∀ j, 0 < pathSq d j t := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [pathSq_last]; exact ht.1
    | cast j => rw [pathSq_castSucc]; exact ht.1.trans htd
  set s' : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin d ↦ -1 / (d : ℝ)) 1 with hs'
  have hds : ∀ j, HasDerivAt (pathSq d j) (s' j) t := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [funext (pathSq_last d), hs', Fin.snoc_last]
      exact hasDerivAt_id' t
    | cast j =>
      rw [funext (pathSq_castSucc d j), hs', Fin.snoc_castSucc]
      exact ((hasDerivAt_id' t).const_sub 1).div_const _
  have h : HasDerivAt (fun t ↦ khinchin p (pathCoeff d t) ^ p)
      (p ^ 2 / 4 * ∑ j, s' j * radialMean (p - 2) (pathCoeff d t) j) t :=
    hasDerivAt_khinchin_sqrt hp1 hds hpos
  rw [h.deriv]
  set I := radialMean (p - 2) (pathCoeff d t)
  have hI1 : ∀ j : Fin d, I j.castSucc = I (⟨0, hd⟩ : Fin d).castSucc := fun j ↦
    radialMean_eq_of_norm_eq (by simp only [pathCoeff, pathSq_castSucc])
  have hlt : I (⟨0, hd⟩ : Fin d).castSucc < I (Fin.last d) := by
    refine radialMean_lt hp ?_ ?_
    · simp only [pathCoeff, pathSq_last, ne_eq, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 ht.1).ne'
    · simp only [pathCoeff, pathSq_last, pathSq_castSucc, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_lt_sqrt ht.1.le htd
  have hsum : ∑ j, s' j * I j = I (Fin.last d) - I (⟨0, hd⟩ : Fin d).castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [hs', Fin.snoc_castSucc, Fin.snoc_last, hI1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hsum]
  exact mul_pos (by positivity) (sub_pos.2 hlt)

/-- The inductive step of Lemma 5.1. -/
private lemma khinchin_lt_succ (hp : 2 < p) {d : ℕ} (hd : 1 ≤ d) :
    khinchin p (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) <
      khinchin p (fun _ : Fin (d + 1) ↦ ((√(d + 1 : ℕ))⁻¹ : ℂ)) := by
  set T : ℝ := 1 / (d + 1) with hT
  have hT0 : 0 < T := by positivity
  have h := strictMonoOn_of_deriv_pos (convex_Icc 0 T)
    (continuousOn_khinchin_path (by linarith : 1 ≤ p) hd)
    (fun t ht ↦ deriv_khinchin_path_pos hp hd (by rwa [interior_Icc] at ht))
    (left_mem_Icc.2 hT0.le) (right_mem_Icc.2 hT0.le) hT0
  have h0 : pathCoeff d 0 = Fin.snoc (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) 0 := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [pathCoeff, pathSq_last]
    | cast j => simp [pathCoeff, pathSq_castSucc]
  have h1 : pathCoeff d T = fun _ ↦ ((√(d + 1 : ℕ))⁻¹ : ℂ) := by
    have e : (1 - T) / d = T := by
      have : (d : ℝ) ≠ 0 := by positivity
      rw [hT]
      field_simp
      ring
    have e' : √T = (√(d + 1 : ℕ))⁻¹ := by
      rw [hT, one_div, Real.sqrt_inv, Nat.cast_add_one]
    funext j
    induction j using Fin.lastCases with
    | last => simp only [pathCoeff, pathSq_last, e', Complex.ofReal_inv]
    | cast j => simp only [pathCoeff, pathSq_castSucc, e, e', Complex.ofReal_inv]
  simp only [h0, h1, khinchin_snoc_zero] at h
  exact (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by linarith : 0 < p)).1 h

/-- **Lemma 5.1.** For `2 < p < ∞`, `d ↦ ‖d^{-1/2} ∑_{j=1}^d z_j‖_p` is strictly increasing for
`d ≥ 1`. -/
theorem lemma_5_1 (hp : 2 < p) :
    StrictMonoOn (fun d : ℕ ↦ khinchin p fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) (Ici 1) := by
  intro a ha b _ hab
  induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
  | base => exact khinchin_lt_succ hp ha
  | succ n hn ih =>
    have h1 : 1 ≤ n := le_trans ha (Nat.le_of_succ_le hn)
    exact (ih h1 hn).trans (khinchin_lt_succ hp h1)

/-- `‖d^{-1/2} ∑_{j=1}^d z_j‖_p → Γ(1 + p/2)^{1/p}` as `d → ∞`. -/
theorem tendsto_khinchin (hp : 0 < p) :
    Tendsto (fun d : ℕ ↦ khinchin p fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) atTop
      (𝓝 (Real.Gamma (1 + p / 2) ^ p⁻¹)) := by
  have h := (tendsto_integral_norm_rpow hp).rpow_const (p := p⁻¹)
    (Or.inr (inv_nonneg.2 hp.le))
  refine h.congr fun d ↦ ?_
  rw [← khinchin_rpow hp]
  exact Real.rpow_rpow_inv ENNReal.toReal_nonneg hp.ne'

/-- The norm of a normalized sum is at most the limit `Γ(1 + p/2)^{1/p}`. -/
private lemma khinchin_inv_sqrt_le (hp : 2 < p) {m : ℕ} (hm : 1 ≤ m) :
    khinchin p (fun _ : Fin m ↦ ((√m)⁻¹ : ℂ)) ≤ Real.Gamma (1 + p / 2) ^ p⁻¹ := by
  refine ge_of_tendsto (tendsto_khinchin (by linarith : 0 < p)) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (lemma_5_1 hp).monotoneOn hm (le_trans hm hn) hn

/-- The unit sphere for `norm2` is compact. -/
private lemma isCompact_setOf_norm2_eq_one : IsCompact {x : ι → ℂ | norm2 x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq ?_ continuous_const) ?_
  · unfold norm2
    fun_prop
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := 1)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : ‖x i‖ ^ 2 ≤ norm2 x ^ 2 := by
    rw [sq_norm2]
    exact Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  rw [show norm2 x = 1 from hx] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by simpa using h1)

/-- Theorem 5.2 on the unit sphere if the nonzero coefficients have the same modulus. -/
private lemma khinchin_le_of_sameModulus (hp : 2 < p) {x : ι → ℂ} (hx1 : norm2 x = 1)
    (hsame : SameModulus x) : khinchin p x ≤ Real.Gamma (1 + p / 2) ^ p⁻¹ := by
  classical
  set m := Fintype.card {i // x i ≠ 0}
  let e : Fin m → ι := fun k ↦ ((Fintype.equivFin {i // x i ≠ 0}).symm k).val
  have he : Function.Injective e := fun a b h ↦
    (Fintype.equivFin {i // x i ≠ 0}).symm.injective (Subtype.ext h)
  have hxe : ∀ k, x (e k) ≠ 0 := fun k ↦ ((Fintype.equivFin {i // x i ≠ 0}).symm k).property
  have hrange : ∀ i ∉ range e, x i = 0 := fun i hi ↦ by
    by_contra h
    exact hi ⟨Fintype.equivFin {i // x i ≠ 0} ⟨i, h⟩, by simp [e]⟩
  have hm1 : 1 ≤ m := by
    have hx0 : x ≠ 0 := fun h ↦ by simp [h, norm2] at hx1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
  have hmod : ∀ k, ‖x (e k)‖ = ‖(((√m)⁻¹ : ℂ))‖ := fun k ↦ by
    rw [norm_eq_inv_sqrt_card_of_sameModulus hx1 hsame (hxe k), norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card]
  rw [← khinchin_comp_injective p he hrange,
    khinchin_congr p (c := x ∘ e) (c' := fun _ ↦ ((√m)⁻¹ : ℂ)) hmod]
  exact khinchin_inv_sqrt_le hp hm1

/-- **Theorem 5.2** (Khinchin's inequality for Steinhaus variables). For `2 < p < ∞`,
`‖∑ c_j z_j‖_p ≤ Γ(1 + p/2)^{1/p} (∑ |c_j|²)^{1/2}`. -/
theorem theorem_5_2 (hp : 2 < p) (c : ι → ℂ) :
    khinchin p c ≤ Real.Gamma (1 + p / 2) ^ p⁻¹ * norm2 c := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : khinchin p (0 : ι → ℂ) = 0 := by
      simpa using khinchin_smul p 0 (0 : ι → ℂ)
    simp [h0, norm2]
  -- the maximum on the unit sphere
  have hn := norm2_pos hc
  set c₁ : ι → ℂ := ((norm2 c)⁻¹ : ℂ) • c with hc₁
  have hc₁S : norm2 c₁ = 1 := by
    change norm2 (fun j ↦ ((norm2 c)⁻¹ : ℂ) * c j) = 1
    rw [norm2_const_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
      inv_mul_cancel₀ hn.ne']
  have hcont : ContinuousOn (khinchin p) {x : ι → ℂ | norm2 x = 1} := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by simp [h, norm2] at hx
    obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_khinchin hp1 hx0
    exact hL.continuousAt.continuousWithinAt
  obtain ⟨x, hx1, hmax⟩ := isCompact_setOf_norm2_eq_one.exists_isMaxOn ⟨c₁, hc₁S⟩ hcont
  replace hx1 : norm2 x = 1 := hx1
  -- the maximum is a Hilbert point
  have hcrit := isCriticalOnSphere_of_isMaxOn hp1 hx1 fun y hy ↦ hmax hy
  have hH := (lemma_1_5 hp1 hx1).1 hcrit
  have h2 : (2 : ℝ≥0∞) < .ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  have hc1 : khinchin p c₁ ≤ Real.Gamma (1 + p / 2) ^ p⁻¹ :=
    (hmax hc₁S).trans (khinchin_le_of_sameModulus hp hx1 (theorem_1_4 h2 hH))
  -- homogeneity
  have hcc : c = (norm2 c : ℂ) • c₁ := by
    rw [hc₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hn.ne'), one_smul]
  conv_lhs => rw [hcc]
  rw [khinchin_smul, Complex.norm_real, Real.norm_of_nonneg hn.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hc1 hn.le

/-- **Theorem 5.2**, optimality: `Γ(1 + p/2)^{1/p}` is the smallest constant in Khinchin's
inequality for all `d`. -/
theorem theorem_5_2_isLeast (hp : 2 < p) :
    IsLeast {C : ℝ | ∀ (d : ℕ) (c : Fin d → ℂ), khinchin p c ≤ C * norm2 c}
      (Real.Gamma (1 + p / 2) ^ p⁻¹) := by
  refine ⟨fun d c ↦ theorem_5_2 hp c, fun C hC ↦ ?_⟩
  refine le_of_tendsto (tendsto_khinchin (by linarith : 0 < p)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h : norm2 (fun _ : Fin d ↦ ((√d)⁻¹ : ℂ)) = 1 := by
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    simp [norm2, hd0]
  simpa [h] using hC d fun _ ↦ ((√d)⁻¹ : ℂ)

/-- `𝒦_p` increases with `p`. -/
private lemma khinchin_mono_exponent {q : ℝ} (hqp : q ≤ p) (c : ι → ℂ) :
    khinchin q c ≤ khinchin p c := by
  refine ENNReal.toReal_mono (memHardy_lin c (.ofReal p)).memLp.eLpNorm_ne_top ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp)

/-- `𝒦_2(c) = ‖c‖₂`. -/
private lemma khinchin_two (c : ι → ℂ) : khinchin 2 c = norm2 c := by
  have h := khinchin_rpow (p := 2) two_pos c
  simp only [Real.rpow_two] at h
  rw [integral_norm_lin_sq] at h
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).1 h

/-- (1.6) for `p ≥ 2`, with `a_p = min(1, Γ(1 + p/2)^{1/p})` and
`b_p = max(1, Γ(1 + p/2)^{1/p})`. -/
theorem eq_1_6 (hp : 2 ≤ p) (c : ι → ℂ) :
    min 1 (Real.Gamma (1 + p / 2) ^ p⁻¹) * norm2 c ≤ khinchin p c ∧
      khinchin p c ≤ max 1 (Real.Gamma (1 + p / 2) ^ p⁻¹) * norm2 c := by
  have hn : 0 ≤ norm2 c := Real.sqrt_nonneg _
  have h2 : norm2 c ≤ khinchin p c := khinchin_two c ▸ khinchin_mono_exponent hp c
  refine ⟨(mul_le_of_le_one_left hn (min_le_left _ _)).trans h2, ?_⟩
  rcases hp.eq_or_lt with rfl | hp
  · rw [khinchin_two]
    exact le_mul_of_one_le_left hn (le_max_left _ _)
  · exact (theorem_5_2 hp c).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

/-- The upper estimate in (1.6) for `p ≤ 2` (`1 ≤ p ≤ 2` in the paper), a consequence of Hölder's
inequality. -/
theorem khinchin_le_norm2 (hp2 : p ≤ 2) (c : ι → ℂ) : khinchin p c ≤ norm2 c :=
  khinchin_two c ▸ khinchin_mono_exponent hp2 c

end HilbertPoints
