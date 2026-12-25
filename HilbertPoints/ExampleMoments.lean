/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs
import HilbertPoints.DiscMeans

/-!
# Computations for Theorem 6.2

The integral of `|w₁ + w₂ + w₃|^{2k}` with the weight of (6.4), the integrability of
`|ζ₁ + ζ₂ + ζ₃|^{-1/2}` on the torus, the estimate for `p = ∞` and the identities of multinomial
coefficients of (6.3) and (6.4).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-! ### One disc -/

/-- The integrals `∫_𝔻 w^a conj(w)^b g(|w|) dA(w)` vanish if `a ≠ b`. -/
private theorem integral_areaD_pow_mul_conj_pow_ne {a b : ℕ} (h : a ≠ b) (g : ℝ → ℝ) :
    ∫ w, w ^ a * conj w ^ b * (g ‖w‖ : ℂ) ∂areaD = 0 := by
  set u : Circle := Circle.exp (Real.pi / ((a : ℤ) - b : ℤ)) with hu
  have hab : ((a : ℤ) - b : ℤ) ≠ 0 := by omega
  have hu1 : (u : ℂ) ^ a * conj (u : ℂ) ^ b = -1 := by
    have e : u ^ ((a : ℤ) - b) = Circle.exp Real.pi := by
      have hab' : (((a : ℤ) - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hab
      rw [hu, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hab']
    have e' : (u : ℂ) ^ ((a : ℤ) - b) = -1 := by
      rw [← Circle.coe_zpow, e, Circle.coe_exp, Complex.exp_pi_mul_I]
    rwa [zpow_sub₀ (Circle.coe_ne_zero u), zpow_natCast, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, Complex.inv_eq_conj (Circle.norm_coe u)] at e'
  have key := (measurePreserving_rotation_areaD u).integral_comp (measurableEmbedding_rotation u)
    fun w ↦ w ^ a * conj w ^ b * (g ‖w‖ : ℂ)
  have e : ∀ w : ℂ, ((u : ℂ) * w) ^ a * conj ((u : ℂ) * w) ^ b * (g ‖(u : ℂ) * w‖ : ℂ) =
      -(w ^ a * conj w ^ b * (g ‖w‖ : ℂ)) := by
    intro w
    rw [norm_mul, Circle.norm_coe, one_mul, map_mul, mul_pow, mul_pow]
    linear_combination (w ^ a * conj w ^ b * (g ‖w‖ : ℂ)) * hu1
  simp only [e, integral_neg] at key
  linear_combination -(1 / 2 : ℂ) * key

/-- A continuous function is integrable on the disc. -/
private theorem integrable_areaD_of_continuous {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) : Integrable g areaD :=
  ((hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    Metric.ball_subset_closedBall).smul_measure
    (ENNReal.inv_ne_top.2 (by simpa using Real.pi_pos))

/-- The integrals `∫_𝔻 |w|^{2a} g(|w|) dA(w)` in polar coordinates. -/
private theorem integral_areaD_pow_mul_conj_pow_self (a : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ w, w ^ a * conj w ^ a * (g ‖w‖ : ℂ) ∂areaD =
      ((∫ r in (0 : ℝ)..1, r ^ (2 * a) * g r * (2 * r) : ℝ) : ℂ) := by
  have e (w : ℂ) : w ^ a * conj w ^ a * (g ‖w‖ : ℂ) = ((‖w‖ ^ (2 * a) * g ‖w‖ : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj', ← pow_mul]
    push_cast
    ring
  have hint : Integrable (fun w : ℂ ↦ ‖w‖ ^ (2 * a) * g ‖w‖) areaD :=
    integrable_areaD_of_continuous (by fun_prop)
  simp only [e]
  rw [integral_complex_ofReal, integral_areaD hint]
  refine congrArg _ (intervalIntegral.integral_congr fun r hr ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hr
  simp [Real.norm_of_nonneg hr.1]

/-- `∫_𝔻 |w|^{2a} dA(w) = 1 / (a + 1)`. -/
private theorem integral_radial_one (a : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * a) * 1 * (2 * r) = (1 / (a + 1) : ℝ) := by
  have e : ∀ r : ℝ, r ^ (2 * a) * 1 * (2 * r) = 2 * r ^ (2 * a + 1) := fun r ↦ by ring
  simp only [e, intervalIntegral.integral_const_mul, integral_pow]
  have h : (a : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by omega), show 2 * (a : ℝ) + 1 + 1 = 2 * (a + 1) by ring]
  field_simp
  ring

/-- `∫_𝔻 |w|^{2a} 3 (1 - |w|²)² dA(w) = 6 / ((a + 1) (a + 2) (a + 3))`. -/
private theorem integral_radial_weight (a : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * a) * (3 * (1 - r ^ 2) ^ 2) * (2 * r) =
      (6 / ((a + 1) * (a + 2) * (a + 3)) : ℝ) := by
  have e : ∀ r : ℝ, r ^ (2 * a) * (3 * (1 - r ^ 2) ^ 2) * (2 * r) =
      6 * r ^ (2 * a + 1) - 12 * r ^ (2 * a + 3) + 6 * r ^ (2 * a + 5) := fun r ↦ by ring
  have hi (c : ℝ) (n : ℕ) : IntervalIntegrable (fun r : ℝ ↦ c * r ^ n) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [e]
  rw [intervalIntegral.integral_add ((hi _ _).sub (hi _ _)) (hi _ _),
    intervalIntegral.integral_sub (hi _ _) (hi _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  have h1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (a : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (a : ℝ) + 3 ≠ 0 := by positivity
  have z (n : ℕ) : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
  simp only [one_pow, z, sub_zero]
  push_cast
  rw [show 2 * (a : ℝ) + 1 + 1 = 2 * (a + 1) by ring,
    show 2 * (a : ℝ) + 3 + 1 = 2 * (a + 2) by ring,
    show 2 * (a : ℝ) + 5 + 1 = 2 * (a + 3) by ring]
  field_simp
  ring

/-! ### The polydisc -/

/-- The radial weights of the three discs in (6.4). -/
private def radialWeight : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, fun r ↦ 3 * (1 - r ^ 2) ^ 2]

/-- The radial weights are continuous. -/
private theorem continuous_radialWeight (i : Fin 3) : Continuous (radialWeight i) := by
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun r : ℝ ↦ 3 * (1 - r ^ 2) ^ 2
    fun_prop

/-- A monomial in `w` and `conj w` times the weight, as a product of functions of one variable. -/
private theorem integrable_prod_radialWeight (α β : Fin 3 → ℕ) :
    Integrable (fun w : Fin 3 → ℂ ↦
        ∏ i, (w i ^ α i * conj (w i) ^ β i * (radialWeight i ‖w i‖ : ℂ)))
      (Measure.pi fun _ ↦ areaD) := by
  refine Integrable.fintype_prod (f := fun i (z : ℂ) ↦
    z ^ α i * conj z ^ β i * (radialWeight i ‖z‖ : ℂ)) fun i ↦ ?_
  have := continuous_radialWeight i
  exact integrable_areaD_of_continuous (((continuous_id.pow _).mul
    (Complex.continuous_conj.pow _)).mul
    (Complex.continuous_ofReal.comp (this.comp continuous_norm)))

/-- Orthogonality of the monomials in the polydisc with the weight of (6.4). -/
private theorem integral_prod_radialWeight (α β : Fin 3 → ℕ) :
    ∫ w : Fin 3 → ℂ, ∏ i, (w i ^ α i * conj (w i) ^ β i * (radialWeight i ‖w i‖ : ℂ))
        ∂(Measure.pi fun _ ↦ areaD) =
      if α = β then
        ((6 / ((α 0 + 1) * (α 1 + 1) * (α 2 + 1) * (α 2 + 2) * (α 2 + 3)) : ℝ) : ℂ)
      else 0 := by
  rw [integral_fintype_prod_eq_prod (f := fun i (z : ℂ) ↦
    z ^ α i * conj z ^ β i * (radialWeight i ‖z‖ : ℂ))]
  split_ifs with h
  · subst h
    simp only [Fin.prod_univ_three,
      integral_areaD_pow_mul_conj_pow_self _ (continuous_radialWeight _)]
    have w0 : radialWeight 0 = fun _ ↦ 1 := rfl
    have w1 : radialWeight 1 = fun _ ↦ 1 := rfl
    have w2 : radialWeight 2 = fun r ↦ 3 * (1 - r ^ 2) ^ 2 := rfl
    simp only [w0, w1, w2, integral_radial_one, integral_radial_weight]
    have h1 (i : Fin 3) : (α i : ℂ) + 1 ≠ 0 := by exact_mod_cast (α i).succ_ne_zero
    have h2 : (α 2 : ℂ) + 2 ≠ 0 := by exact_mod_cast (α 2 + 1).succ_ne_zero
    have h3 : (α 2 : ℂ) + 3 ≠ 0 := by exact_mod_cast (α 2 + 2).succ_ne_zero
    have := h1 0
    have := h1 1
    have := h1 2
    push_cast
    field_simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_areaD_pow_mul_conj_pow_ne hi (radialWeight i))

/-- The integral of `|w₁ + w₂ + w₃|^{2k}` over `𝔻³` with the weight `3 (1 - |w₃|²)²`. -/
theorem integral_areaD_norm_sum_pow (k : ℕ) :
    ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (2 * k) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
        ∂(Measure.pi fun _ ↦ areaD) =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) k,
        (Nat.multinomial Finset.univ γ : ℝ) ^ 2 *
          (6 / ((γ 0 + 1) * (γ 1 + 1) * (γ 2 + 1) * (γ 2 + 2) * (γ 2 + 3))) := by
  set S := Finset.piAntidiag (Finset.univ : Finset (Fin 3)) k
  set M : (Fin 3 → ℕ) → ℂ := fun α ↦ (Nat.multinomial Finset.univ α : ℂ) with hM
  have e (w : Fin 3 → ℂ) :
      ((‖w 0 + w 1 + w 2‖ ^ (2 * k) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2) : ℝ) : ℂ) =
        ∑ α ∈ S, ∑ β ∈ S, M α * M β *
          ∏ i, (w i ^ α i * conj (w i) ^ β i * (radialWeight i ‖w i‖ : ℂ)) := by
    have hw : ∏ i, (radialWeight i ‖w i‖ : ℂ) = ((3 * (1 - ‖w 2‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
      rw [Fin.prod_univ_three]
      simp [radialWeight]
    have hp : (∑ i, w i) ^ k = ∑ α ∈ S, M α * ∏ i, w i ^ α i :=
      Finset.sum_pow_eq_sum_piAntidiag _ _ _
    have hq : conj (∑ i, w i) ^ k = ∑ β ∈ S, M β * ∏ i, conj (w i) ^ β i := by
      rw [← map_pow, hp, map_sum]
      simp only [hM, map_mul, map_natCast, map_prod, map_pow]
    have hn : ((‖w 0 + w 1 + w 2‖ ^ (2 * k) : ℝ) : ℂ) =
        (∑ i, w i) ^ k * conj (∑ i, w i) ^ k := by
      rw [← mul_pow, Complex.mul_conj', ← pow_mul, Fin.sum_univ_three]
      push_cast
      rfl
    rw [Complex.ofReal_mul, hn, hp, hq, Finset.sum_mul_sum, ← hw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Finset.prod_mul_distrib]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [e]
  have hint (α β : Fin 3 → ℕ) := (integrable_prod_radialWeight α β).const_mul (M α * M β)
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ hint α β]
  simp only [integral_const_mul, integral_prod_radialWeight, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq S α, ite_eq_left hα]
  simp only [hM]
  push_cast
  ring

/-! ### The integrability of `|ζ₁ + ζ₂ + ζ₃|^{-1/2}` -/

/-- `x ↦ x^{-1/2}` is antitone on `[0, ∞]`. -/
private theorem rpow_neg_half_le_rpow_neg_half {a b : ℝ≥0∞} (h : a ≤ b) :
    b ^ (-(1 / 2) : ℝ) ≤ a ^ (-(1 / 2) : ℝ) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by norm_num))

/-- `|y|^{-1/2}` is integrable on `[-1, 1]`. -/
private theorem integrableOn_abs_rpow_neg_half :
    IntegrableOn (fun y : ℝ ↦ |y| ^ (-(1 / 2) : ℝ)) (Icc (-1) 1) := by
  have h1 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2))
      (by norm_num)).congr fun y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hy
    simp only [abs_of_pos hy.1]
  have h2 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-(1 / 2) : ℝ)) volume (-1) 0 := by
    have h := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h1).symm
    simpa only [abs_neg, neg_zero] using h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (h2.trans h1)

/-- `|Im w|^{-1/2}` is integrable on the disc. -/
private theorem lintegral_areaD_im_rpow_lt_top :
    ∫⁻ w : ℂ, (ENNReal.ofReal |w.im|) ^ (-(1 / 2) : ℝ) ∂areaD < ∞ := by
  set f : ℝ → ℝ≥0∞ := fun y ↦ (ENNReal.ofReal |y|) ^ (-(1 / 2) : ℝ)
  have hfm : Measurable f := by fun_prop
  have hI : ∫⁻ y in Icc (-1 : ℝ) 1, f y < ∞ := by
    have e : ∀ᵐ y ∂volume.restrict (Icc (-1 : ℝ) 1),
        f y = ENNReal.ofReal (|y| ^ (-(1 / 2) : ℝ)) := by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with y hy
      exact ENNReal.ofReal_rpow_of_pos (abs_pos.2 hy)
    rw [lintegral_congr_ae e]
    exact integrableOn_abs_rpow_neg_half.lintegral_lt_top
  set Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 with hQ
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Complex.measurableEquivRealProd ⁻¹' Q := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw.le)
    exact ⟨h1, h2⟩
  have hball : ∫⁻ w in Metric.ball (0 : ℂ) 1, f w.im < ∞ := by
    refine (lintegral_mono_set hsub).trans_lt ?_
    have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun x : ℝ × ℝ ↦ f x.2) Q
    simp only [Complex.measurableEquivRealProd_apply] at h
    rw [h, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop)]
    dsimp only
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hI (by simp)
  rw [areaD, lintegral_smul_measure]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2
    (by simpa using Real.pi_pos))) hball

/-- `|Im z|^{-1/2}` is integrable on the circle. -/
private theorem lintegral_haarC_im_rpow_lt_top :
    ∫⁻ z : Circle, (ENNReal.ofReal |(z : ℂ).im|) ^ (-(1 / 2) : ℝ) ∂haarC < ∞ := by
  set I := ∫⁻ z : Circle, (ENNReal.ofReal |(z : ℂ).im|) ^ (-(1 / 2) : ℝ) ∂haarC
  have h := lintegral_areaD_im_rpow_lt_top
  rw [lintegral_areaD (by fun_prop)] at h
  have h2 : ∫⁻ r in Ioc (0 : ℝ) 1, I * ENNReal.ofReal (2 * r) < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_) h
    refine mul_le_mul' (lintegral_mono fun z ↦ ?_) le_rfl
    refine rpow_neg_half_le_rpow_neg_half (ENNReal.ofReal_le_ofReal ?_)
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hr.2
  rw [lintegral_const_mul _ (by fun_prop)] at h2
  have h3 : ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * r) ≠ 0 := by
    rw [Ne, lintegral_eq_zero_iff (by fun_prop)]
    intro h0
    have : ∀ᵐ _ ∂volume.restrict (Ioc (0 : ℝ) 1), False := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioc] with _ hr hr'
      rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hr
      linarith [hr'.1]
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at this
    simp at this
  refine lt_top_iff_ne_top.2 fun ht ↦ ?_
  rw [ht, ENNReal.top_mul h3] at h2
  exact lt_irrefl _ h2

/-- `∫_𝕋 |z + c|^{-1/2} dm(z)` is bounded uniformly in `c`. -/
private theorem lintegral_haarC_norm_add_rpow_le (c : ℂ) :
    ∫⁻ z : Circle, ENNReal.ofReal (‖(z : ℂ) + c‖ ^ (-(1 / 2) : ℝ)) ∂haarC ≤
      ∫⁻ z : Circle, (ENNReal.ofReal |(z : ℂ).im|) ^ (-(1 / 2) : ℝ) ∂haarC := by
  set u : Circle := Circle.exp c.arg with hu
  have hc : c = ‖c‖ * u := by
    rw [hu, Circle.coe_exp]
    exact (Complex.norm_mul_exp_arg_mul_I c).symm
  rw [← lintegral_mul_left_eq_self (fun z : Circle ↦
    (ENNReal.ofReal |(z : ℂ).im|) ^ (-(1 / 2) : ℝ)) u⁻¹]
  refine lintegral_mono fun z ↦ ?_
  have h1 : |((u⁻¹ * z : Circle) : ℂ).im| ≤ ‖(z : ℂ) + c‖ := by
    have e : (z : ℂ) + c = u * (((u⁻¹ * z : Circle) : ℂ) + ‖c‖) := by
      rw [mul_add, ← Circle.coe_mul, mul_inv_cancel_left, mul_comm (u : ℂ), ← hc]
    rw [e, norm_mul, Circle.norm_coe, one_mul]
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp
  rcases (norm_nonneg ((z : ℂ) + c)).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
    exact zero_le
  · rw [← ENNReal.ofReal_rpow_of_pos h]
    exact rpow_neg_half_le_rpow_neg_half (ENNReal.ofReal_le_ofReal h1)

/-- The integral on a product of three copies of a space as an iterated integral, the first
variable inside. -/
theorem lintegral_pi_fin_three {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {F : (Fin 3 → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ y, ∫⁻ x, F (Fin.cons x y) ∂μ ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ X) 0).symm
      (μ.prod (Measure.pi fun _ : Fin 2 ↦ μ)) (Measure.pi fun _ : Fin 3 ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0).symm _
  rw [← hmp.lintegral_comp hF, lintegral_prod_symm _ (by fun_prop)]
  simp

/-- `|ζ₁ + ζ₂ + ζ₃|^{-1/2}` is integrable on `𝕋³`. -/
theorem integrable_norm_add_three_rpow_neg_half :
    Integrable (fun z : Fin 3 → Circle ↦ ‖(z 0 : ℂ) + z 1 + z 2‖ ^ (-(1 / 2) : ℝ))
      (haarT (Fin 3)) := by
  have hm : Measurable (fun z : Fin 3 → Circle ↦
      ‖(z 0 : ℂ) + z 1 + z 2‖ ^ (-(1 / 2) : ℝ)) :=
    Measurable.pow_const (Continuous.measurable (by fun_prop)) _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hT : haarT (Fin 3) = Measure.pi fun _ ↦ haarC := haarT_eq_pi (Fin 3)
  rw [hT, lintegral_pi_fin_three haarC hm.ennreal_ofReal]
  simp only [Fin.cons_zero, Fin.cons_one, show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ,
    add_assoc]
  refine (lintegral_mono fun y : Fin 2 → Circle ↦
    lintegral_haarC_norm_add_rpow_le ((y 0 : ℂ) + y 1)).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact lintegral_haarC_im_rpow_lt_top

/-! ### The estimate for `p = ∞` -/

/-- A unimodular number `c` with `|1 + c| > 2 - 2/1000` is close to `1`. -/
private theorem norm_sub_one_le_of_lt_norm_one_add {c : ℂ} (hc : ‖c‖ = 1)
    (h : 2 - 2 / 1000 < ‖1 + c‖) : ‖c - 1‖ ≤ 9 / 100 := by
  have hp := parallelogram_law_with_norm ℝ (1 : ℂ) c
  rw [norm_one, hc, norm_sub_rev] at hp
  nlinarith [norm_nonneg (c - 1), norm_nonneg (1 + c)]

/-- The estimate for `p = ∞` when the two unimodular numbers are close to `1`. -/
private theorem norm_one_add_add_sub_le_of_near_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (da : ‖a - 1‖ ≤ 9 / 100) (db : ‖b - 1‖ ≤ 9 / 100) :
    ‖1 + a + b - (1 / 1000 : ℝ) * (conj a * b ^ 3)‖ ≤ 3 - 1 / 4000 := by
  set u := conj a * b ^ 3 with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, RCLike.norm_conj, norm_pow, ha, hb]; norm_num
  have du : ‖u - 1‖ ≤ 36 / 100 := by
    have e : u - 1 = conj (a - 1) * b ^ 3 + (b - 1) * (b ^ 2 + b + 1) := by
      rw [hu, map_sub, map_one]; ring
    have h3 : ‖b ^ 2 + b + 1‖ ≤ 3 := by
      refine (norm_add₃_le).trans ?_
      rw [norm_pow, hb, norm_one]; norm_num
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, hb, one_pow, mul_one]
    have := mul_le_mul db h3 (norm_nonneg _) (by norm_num)
    linarith
  set S := 1 + a + b with hS
  have dS : ‖S - 3‖ ≤ 18 / 100 := by
    rw [show S - 3 = (a - 1) + (b - 1) by rw [hS]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hre : 1 ≤ (S * conj u).re := by
    have e : S * conj u - 3 = (S - 3) * conj u + 3 * conj (u - 1) := by
      rw [map_sub, map_one]; ring
    have h3 : ‖S * conj u - 3‖ ≤ 2 := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hu1, RCLike.norm_ofNat]
      linarith
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
    rw [Complex.sub_re, show (3 : ℂ).re = 3 from rfl] at h4
    linarith
  have hS3 : ‖S‖ ≤ 3 := by
    refine (norm_add₃_le).trans ?_
    rw [ha, hb, norm_one]; norm_num
  have key : ‖S - (1 / 1000 : ℝ) * u‖ ^ 2 =
      ‖S‖ ^ 2 - 2 / 1000 * (S * conj u).re + (1 / 1000) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu1, Complex.normSq_ofReal, map_mul,
      Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  rw [key]
  nlinarith [norm_nonneg S]

/-- The estimate for two unimodular numbers in the proof of Theorem 6.2 for `p = ∞`. -/
private theorem norm_one_add_add_sub_le {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖1 + a + b - (1 / 1000 : ℝ) * (conj a * b ^ 3)‖ ≤ 3 - 1 / 4000 := by
  set u := conj a * b ^ 3 with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, RCLike.norm_conj, norm_pow, ha, hb]; norm_num
  have hε : ‖((1 / 1000 : ℝ) : ℂ) * u‖ = 1 / 1000 := by
    rw [norm_mul, hu1, Complex.norm_real]; norm_num
  have hsmall : ∀ c d : ℂ, ‖d‖ = 1 → ‖1 + c‖ ≤ 2 - 2 / 1000 →
      ‖1 + c + d - (1 / 1000 : ℝ) * u‖ ≤ 3 - 1 / 4000 := by
    intro c d hd h
    have h1 := norm_sub_le (1 + c + d) ((1 / 1000 : ℝ) * u)
    have h2 := norm_add_le (1 + c) d
    linarith
  rcases le_or_gt ‖1 + a‖ (2 - 2 / 1000) with h1 | h1
  · exact hsmall a b hb h1
  rcases le_or_gt ‖1 + b‖ (2 - 2 / 1000) with h2 | h2
  · rw [show 1 + a + b = 1 + b + a by ring]
    exact hsmall b a ha h2
  exact norm_one_add_add_sub_le_of_near_one ha hb (norm_sub_one_le_of_lt_norm_one_add ha h1)
    (norm_sub_one_le_of_lt_norm_one_add hb h2)

/-- The bound `‖φ - ε z₃³‖ ≤ 3 - 1/4000` on the torus, `ε = 1/1000`. -/
theorem norm_cubic_sub_le (z : Fin 3 → Circle) :
    ‖cubic z - (1 / 1000 : ℝ) * (z 2 : ℂ) ^ 3‖ ≤ 3 - 1 / 4000 := by
  have h0 : (z 0 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h1 : (z 1 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  set a : ℂ := (z 1 : ℂ) ^ 3 / (z 0 : ℂ) ^ 3 with ha
  set b : ℂ := (z 1 : ℂ) * z 2 / (z 0 : ℂ) ^ 2 with hb
  have na : ‖a‖ = 1 := by simp [ha]
  have nb : ‖b‖ = 1 := by simp [hb]
  have e : cubic z - (1 / 1000 : ℝ) * (z 2 : ℂ) ^ 3 =
      (z 0 : ℂ) ^ 3 * (1 + a + b - (1 / 1000 : ℝ) * (conj a * b ^ 3)) := by
    rw [← Complex.inv_eq_conj na, ha, hb, cubic]
    field_simp
  rw [e, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact norm_one_add_add_sub_le na nb

/-! ### The multinomial coefficients of (6.3) and (6.4) -/

/-- The multinomial coefficient of `(β₀ - 1, β₁ - 1, β₂ + 3)`. -/
private theorem multinomial_shift {n : ℕ} {β α : Fin 3 → ℕ} (hβ : ∑ i, β i = n)
    (hα : ∑ i, α i = n + 1) (h0 : α 0 + 1 = β 0) (h1 : α 1 + 1 = β 1) (h2 : α 2 = β 2 + 3) :
    (Nat.multinomial Finset.univ α : ℂ) = (n + 1) * Nat.multinomial Finset.univ β *
      (β 0 * β 1) / ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) := by
  have eα := Nat.multinomial_spec Finset.univ α
  have eβ := Nat.multinomial_spec Finset.univ β
  rw [hα, Fin.prod_univ_three, h2] at eα
  rw [hβ, Fin.prod_univ_three, ← h0, ← h1] at eβ
  rw [eq_div_iff (by
    have (k : ℕ) (hk : 0 < k) : ((β 2 : ℂ) + k) ≠ 0 := by
      exact_mod_cast (show β 2 + k ≠ 0 by omega)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact_mod_cast this 1 one_pos
    · exact_mod_cast this 2 two_pos
    · exact_mod_cast this 3 three_pos), ← h0, ← h1]
  have f0 : ((α 0).factorial : ℂ) ≠ 0 := by exact_mod_cast (α 0).factorial_ne_zero
  have f1 : ((α 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (α 1).factorial_ne_zero
  have f2 : ((β 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (β 2).factorial_ne_zero
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero f0 f1) f2) ?_
  have cα := congrArg (Nat.cast : ℕ → ℂ) eα
  have cβ := congrArg (Nat.cast : ℕ → ℂ) eβ
  rw [Nat.factorial_succ n] at cα
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at cα cβ ⊢
  linear_combination cα - (n + 1 : ℂ) * cβ

/-- The sum over `α` in the Fourier coefficient of `ψ^{n+1} conj(ψ)^n` at `(-1, -1, 3)`. -/
theorem sum_multinomial_shift {n : ℕ} {β : Fin 3 → ℕ} (hβ : ∑ i, β i = n) :
    (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) (n + 1),
      if α 0 + 1 = β 0 ∧ α 1 + 1 = β 1 ∧ α 2 = β 2 + 3 then
        (Nat.multinomial Finset.univ α : ℂ) else 0) =
      (n + 1) * Nat.multinomial Finset.univ β * (β 0 * β 1) /
        ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) := by
  have hsum : β 0 + β 1 + β 2 = n := by rw [← hβ, Fin.sum_univ_three]
  by_cases h : 1 ≤ β 0 ∧ 1 ≤ β 1
  · set α₀ : Fin 3 → ℕ := ![β 0 - 1, β 1 - 1, β 2 + 3]
    have v0 : α₀ 0 = β 0 - 1 := rfl
    have v1 : α₀ 1 = β 1 - 1 := rfl
    have v2 : α₀ 2 = β 2 + 3 := rfl
    have hs : ∑ i, α₀ i = n + 1 := by rw [Fin.sum_univ_three, v0, v1, v2]; omega
    rw [Finset.sum_eq_single α₀]
    · rw [ite_eq_left (by omega)]
      exact multinomial_shift hβ hs (by omega) (by omega) v2
    · intro α _ hne
      refine ite_eq_right fun hc ↦ hne ?_
      ext i
      fin_cases i
      · change α 0 = α₀ 0; omega
      · change α 1 = α₀ 1; omega
      · change α 2 = α₀ 2; omega
    · exact fun hm ↦ absurd (Finset.mem_piAntidiag.2 ⟨hs, fun _ _ ↦ Finset.mem_univ _⟩) hm
  · have hz : (β 0 : ℂ) * β 1 = 0 := by
      rcases (show β 0 = 0 ∨ β 1 = 0 by omega) with h0 | h0 <;> simp [h0]
    rw [hz, mul_zero, zero_div]
    exact Finset.sum_eq_zero fun α _ ↦ ite_eq_right fun hc ↦ h (by omega)

/-- `β₁ β₂ (β choose) = n (n - 1) (γ choose)` for `β = γ + (1, 1, 0)`. -/
private theorem multinomial_add_one_one {k : ℕ} {γ : Fin 3 → ℕ} (hγ : ∑ i, γ i = k) :
    Nat.multinomial Finset.univ (γ + ![1, 1, 0]) * ((γ 0 + 1) * (γ 1 + 1)) =
      (k + 2) * (k + 1) * Nat.multinomial Finset.univ γ := by
  have hs : ∑ i, (γ + ![1, 1, 0] : Fin 3 → ℕ) i = k + 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hγ]
    simp [Fin.sum_univ_three]
  have v0 : (γ + ![1, 1, 0] : Fin 3 → ℕ) 0 = γ 0 + 1 := rfl
  have v1 : (γ + ![1, 1, 0] : Fin 3 → ℕ) 1 = γ 1 + 1 := rfl
  have v2 : (γ + ![1, 1, 0] : Fin 3 → ℕ) 2 = γ 2 := rfl
  have eβ := Nat.multinomial_spec Finset.univ (γ + ![1, 1, 0] : Fin 3 → ℕ)
  have eγ := Nat.multinomial_spec Finset.univ γ
  rw [hs, Fin.prod_univ_three, v0, v1, v2] at eβ
  rw [hγ, Fin.prod_univ_three] at eγ
  simp only [Nat.factorial_succ] at eβ
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (γ 0).factorial_pos
    (γ 1).factorial_pos) (γ 2).factorial_pos) ?_
  linear_combination eβ - (k + 2) * (k + 1) * eγ

/-- The sum of the formula (6.3) for `n = k + 2`, written with `γ = β - (1, 1, 0)`. -/
theorem sum_multinomial_sq_shift (k : ℕ) :
    ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) (k + 2),
        (Nat.multinomial Finset.univ β : ℝ) ^ 2 * (β 0 * β 1) /
          ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) =
      ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2 / 6 *
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) k,
          (Nat.multinomial Finset.univ γ : ℝ) ^ 2 *
            (6 / ((γ 0 + 1) * (γ 1 + 1) * (γ 2 + 1) * (γ 2 + 2) * (γ 2 + 3))) := by
  set e : Fin 3 → ℕ := ![1, 1, 0] with he
  have hsub : (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) k).map
        (addRightEmbedding e) ⊆ Finset.piAntidiag Finset.univ (k + 2) := by
    intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hβ
    refine Finset.mem_piAntidiag.2 ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    simp only [addRightEmbedding_apply, Pi.add_apply, Finset.sum_add_distrib,
      (Finset.mem_piAntidiag.1 hγ).1]
    simp [he, Fin.sum_univ_three]
  rw [← Finset.sum_subset hsub, Finset.sum_map, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have h := multinomial_add_one_one (Finset.mem_piAntidiag.1 hγ).1
    rw [← he] at h
    have v0 : (γ + e) 0 = γ 0 + 1 := rfl
    have v1 : (γ + e) 1 = γ 1 + 1 := rfl
    have v2 : (γ + e) 2 = γ 2 := rfl
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    simp only [addRightEmbedding_apply, v0, v1, v2, Nat.cast_add, Nat.cast_one]
    set A : ℝ := ((Nat.multinomial Finset.univ (γ + e) : ℕ) : ℝ)
    set B : ℝ := ((Nat.multinomial Finset.univ γ : ℕ) : ℝ)
    have hA : A = (k + 2) * (k + 1) * B / ((γ 0 + 1) * (γ 1 + 1)) := by
      rw [eq_div_iff (by positivity)]; exact h'
    rw [hA]
    field_simp
  · intro β hβ hne
    have hz : β 0 = 0 ∨ β 1 = 0 := by
      by_contra hc
      rw [not_or] at hc
      refine hne (Finset.mem_map.2 ⟨β - e, Finset.mem_piAntidiag.2 ⟨?_,
        fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩)
      · have h := (Finset.mem_piAntidiag.1 hβ).1
        rw [Fin.sum_univ_three] at h ⊢
        change (β 0 - 1) + (β 1 - 1) + (β 2 - 0) = k
        omega
      · ext i
        fin_cases i
        · change β 0 - 1 + 1 = β 0; omega
        · change β 1 - 1 + 1 = β 1; omega
        · rfl
    rcases hz with h | h <;> simp [h, zero_div]

end HilbertPoints
