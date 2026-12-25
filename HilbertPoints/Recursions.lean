/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearFormula
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# The Fourier coefficients of `|φ|^{p-2} φ` for `φ(ζ) = ζ_1 + ⋯ + ζ_d`

The end of Section 6: the formula (6.6) for `d = 2` and the recursions for `d = 2, 3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The integral for the Haar measure of the circle is the circle average. -/
theorem recursions_integral_haarC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℂ → E} (hs : AEStronglyMeasurable (fun w : Circle ↦ h w) haarC) :
    ∫ w : Circle, h w ∂haarC = Real.circleAverage h 0 1 := by
  have hm : Measurable fun t : UnitAddCircle ↦ AddCircle.toCircle t :=
    AddCircle.continuous_toCircle.measurable
  set μ := Measure.map (fun t : UnitAddCircle ↦ AddCircle.toCircle t) AddCircle.haarAddCircle
    with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  have : μ.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s : UnitAddCircle, AddCircle.toCircle s = g := by
      refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm g, ?_⟩
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    rw [hμ, Measure.map_map (measurable_const_mul _) hm]
    have e : (fun x ↦ AddCircle.toCircle s * x) ∘ (fun t : UnitAddCircle ↦ AddCircle.toCircle t)
        = (fun t : UnitAddCircle ↦ AddCircle.toCircle t) ∘ (fun t ↦ s + t) := by
      funext t
      simp [AddCircle.toCircle_add]
    rw [e, ← Measure.map_map hm (measurable_const_add s), map_add_left_eq_self]
  have hC : μ = haarC := by
    rw [haarC, Measure.haarMeasure_unique μ ⊤, TopologicalSpace.PositiveCompacts.coe_top,
      measure_univ, one_smul]
  rw [← hC, hμ, integral_map hm.aemeasurable (by rw [← hμ, hC]; exact hs)]
  simpa only [Complex.ofReal_one, one_mul, add_zero] using
    AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) h 0 1

/-- `∫₀^{π/2} cos^a = √π Γ((a+1)/2) / (2 Γ(a/2+1))` for `a > -1`. -/
-- Copied from MR4198688, `SchwarzConverse/Binomial.lean` (`integral_cos_rpow`), with `a > -1`.
private theorem recursions_integral_cos_rpow {a : ℝ} (ha : -1 < a) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ a =
      1 / 2 * (√Real.pi * Real.Gamma ((a + 1) / 2) / Real.Gamma (a / 2 + 1)) := by
  have h := Complex.integral_sin_cpow_mul_cos_cpow (a := ((1 / 2 : ℝ) : ℂ))
    (b := (((a + 1) / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; linarith)
  have e1 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) - 1 = 0 := by push_cast; ring
  have e2 : (2 : ℂ) * (((a + 1) / 2 : ℝ) : ℂ) - 1 = (a : ℂ) := by push_cast; ring
  have e3 : ((1 / 2 : ℝ) : ℂ) + (((a + 1) / 2 : ℝ) : ℂ) = ((a / 2 + 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3] at h
  simp only [Complex.cpow_zero, one_mul, Complex.Gamma_ofReal, Real.Gamma_one_half_eq] at h
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ : ℂ) ^ (a : ℂ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.cos θ ^ a : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact (Complex.ofReal_cpow hc a).symm
  rw [hcongr, intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  ring

/-- `∫₀^π |cos|^a = 2 ∫₀^{π/2} cos^a` for `a > -1`. -/
private theorem recursions_integral_abs_cos_rpow {a : ℝ} (ha : -1 < a) :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ^ a =
      √Real.pi * Real.Gamma ((a + 1) / 2) / Real.Gamma (a / 2 + 1) := by
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| ^ a =
      1 / 2 * (√Real.pi * Real.Gamma ((a + 1) / 2) / Real.Gamma (a / 2 + 1)) := by
    rw [← recursions_integral_cos_rpow ha]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    simp only [abs_of_nonneg hc]
  have hne : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| ^ a ≠ 0 := by
    have g1 : 0 < Real.Gamma ((a + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have g2 : 0 < Real.Gamma (a / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    have := Real.sqrt_pos.2 Real.pi_pos
    rw [h1]
    positivity
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero hne
  have hs : (fun x ↦ |Real.cos (Real.pi - x)| ^ a) = fun x ↦ |Real.cos x| ^ a := by
    funext x
    rw [Real.cos_pi_sub, abs_neg]
  have e2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  have hi2 : IntervalIntegrable (fun x ↦ |Real.cos x| ^ a) volume (Real.pi / 2) Real.pi := by
    have := (hi.comp_sub_left Real.pi).symm
    rwa [hs, sub_zero, e2] at this
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| ^ a =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| ^ a := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun x ↦ |Real.cos x| ^ a) Real.pi
    rw [hs, sub_zero, e2] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2, h2, h1]
  ring

private lemma recursions_one_add_circleMap (θ : ℝ) :
    1 + circleMap 0 1 θ = Complex.exp ((θ / 2 : ℝ) * Complex.I) *
      (2 * Real.cos (θ / 2) : ℝ) := by
  have h2 : (((2 * Real.cos (θ / 2) : ℝ)) : ℂ) =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) + Complex.exp (-(θ / 2 : ℝ) * Complex.I) := by
    push_cast
    rw [Complex.two_cos]
  rw [h2, mul_add, ← Complex.exp_add, ← Complex.exp_add, circleMap_zero, Complex.ofReal_one,
    one_mul, add_comm]
  congr 1
  · congr 1; push_cast; ring
  · rw [← Complex.exp_zero]; congr 1; ring

/-- `∫_𝕋 |1 + w|^a dm₁ = Γ(a + 1) / Γ(a/2 + 1)²` for `a > -1`. -/
private theorem recursions_integral_norm_one_add_rpow {a : ℝ} (ha : -1 < a) :
    ∫ w : Circle, ‖1 + (w : ℂ)‖ ^ a ∂haarC =
      Real.Gamma (a + 1) / Real.Gamma (a / 2 + 1) ^ 2 := by
  have hm : Measurable fun w : Circle ↦ ‖1 + (w : ℂ)‖ ^ a := by fun_prop
  rw [recursions_integral_haarC (h := fun w : ℂ ↦ ‖1 + w‖ ^ a)
    hm.aestronglyMeasurable, Real.circleAverage_def]
  have hn (θ : ℝ) : ‖1 + circleMap 0 1 θ‖ ^ a = 2 ^ a * |Real.cos (θ / 2)| ^ a := by
    have e := recursions_one_add_circleMap θ
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_two, Real.mul_rpow two_pos.le (abs_nonneg _)]
  simp only [hn]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x ↦ |Real.cos x| ^ a) two_ne_zero, zero_div,
    mul_div_cancel_left₀ _ two_ne_zero, recursions_integral_abs_cos_rpow ha]
  have hd := Real.Gamma_mul_Gamma_add_half ((a + 1) / 2)
  rw [show (a + 1) / 2 + 1 / 2 = a / 2 + 1 by ring, show 2 * ((a + 1) / 2) = a + 1 by ring,
    show 1 - (a + 1) = -a by ring, Real.rpow_neg two_pos.le] at hd
  have : 0 < Real.Gamma (a / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have : (0 : ℝ) < 2 ^ a := by positivity
  have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hd' : Real.Gamma (a + 1) =
      2 ^ a * (Real.Gamma ((a + 1) / 2) * Real.Gamma (a / 2 + 1)) / √Real.pi := by
    rw [hd]
    field_simp
  rw [hd', smul_eq_mul]
  field_simp
  simp only [smul_eq_mul]
  linear_combination (2 * Real.Gamma ((a + 1) / 2) / Real.Gamma ((a + 2) / 2)) * hsq

omit [Fintype ι] in
/-- `∫ |z_i + z_j|^a dm = Γ(a + 1) / Γ(a/2 + 1)²` for `i ≠ j` and `a > -1`. -/
theorem recursions_integral_norm_add_rpow [Finite ι] {a : ℝ} (ha : -1 < a) {i j : ι} (hij : i ≠ j) :
    ∫ z, ‖(z i : ℂ) + z j‖ ^ a ∂haarT ι =
      Real.Gamma (a + 1) / Real.Gamma (a / 2 + 1) ^ 2 := by
  classical
  let f : (ι → Circle) →* Circle :=
    Pi.evalMonoidHom (fun _ ↦ Circle) j * (Pi.evalMonoidHom (fun _ ↦ Circle) i)⁻¹
  have hf (z : ι → Circle) : f z = z j * (z i)⁻¹ := rfl
  have : haarC.IsHaarMeasure := by unfold haarC; infer_instance
  have hC : haarC univ = 1 := by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self
  have hmp : MeasurePreserving f (haarT ι) haarC := by
    refine MonoidHom.measurePreserving ?_ (fun w ↦ ⟨Pi.mulSingle j w, ?_⟩)
      (by rw [measure_univ, hC])
    · exact (continuous_apply j).mul (continuous_apply i).inv
    · rw [hf, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, inv_one, mul_one]
  have hm : Measurable fun w : Circle ↦ ‖1 + (w : ℂ)‖ ^ a := by fun_prop
  rw [← recursions_integral_norm_one_add_rpow ha, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have e : (z i : ℂ) + z j = z i * (1 + (f z : ℂ)) := by
    rw [hf, Circle.coe_mul, Circle.coe_inv]
    have := Circle.coe_ne_zero (z i)
    field_simp
  simp only [e, norm_mul, Circle.norm_coe, one_mul]

private lemma recursions_mono_const (w : Circle) (α : ι →₀ ℤ) :
    mono α (fun _ ↦ w) = ((w ^ ∑ j, α j : Circle) : ℂ) := by
  have h (s : Finset ι) : ∏ j ∈ s, w ^ α j = w ^ ∑ j ∈ s, α j := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  rw [mono, Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _), ← h]
  simp only [← Circle.coe_zpow]
  exact (map_prod Circle.coeHom (fun j ↦ w ^ α j) Finset.univ).symm

/-- The coefficients (6.5) of `|ζ_1 + ⋯ + ζ_d|^{p-2} (ζ_1 + ⋯ + ζ_d)` vanish unless
`α_1 + ⋯ + α_d = 1`. -/
theorem coeff_dualFun_sum_eq_zero (p : ℝ) {α : ι →₀ ℤ} (hα : ∑ j, α j ≠ 1) :
    coeff (dualFun p (lin 1)) α = 0 := by
  set k : ℤ := 1 - ∑ j, α j with hk
  have hk0 : k ≠ 0 := by omega
  set w : Circle := Circle.exp (Real.pi / k) with hw
  have hwk : ((w ^ k : Circle) : ℂ) = -1 := by
    rw [Circle.coe_zpow, hw, Circle.coe_exp, ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
    have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk0
    congr 1
    push_cast
    field_simp
  have hlin (z : ι → Circle) : lin 1 ((fun _ ↦ w) * z) = w * lin 1 z := by
    simp [lin, linForm, Finset.mul_sum]
  have h (z : ι → Circle) :
      dualFun p (lin 1) ((fun _ ↦ w) * z) * conj (mono α ((fun _ ↦ w) * z)) =
        -(dualFun p (lin 1) z * conj (mono α z)) := by
    have e : (w : ℂ) * conj (mono α fun _ ↦ w) = -1 := by
      rw [← hwk, recursions_mono_const, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, hk,
        zpow_sub, zpow_one]
    rw [mono_apply_mul, map_mul, dualFun, dualFun, hlin, norm_mul, Circle.norm_coe, one_mul]
    linear_combination (((‖lin 1 z‖ ^ (p - 2) : ℝ) : ℂ) * lin 1 z * conj (mono α z)) * e
  have h2 := integral_mul_left_eq_self (μ := haarT ι)
    (fun z ↦ dualFun p (lin 1) z * conj (mono α z)) (fun _ ↦ w)
  simp only [h, integral_neg] at h2
  rw [coeff]
  linear_combination -h2 / 2

/-- The recursion for the coefficients (6.5), for every `d`:
`c_{p+2}(α) = ∑_{i,j} c_p(α - e_i + e_j)`. -/
theorem coeff_dualFun_sum_add_two (hp : 1 ≤ p) (α : ι →₀ ℤ) :
    coeff (dualFun (p + 2) (lin 1)) α = ∑ i, ∑ j,
      coeff (dualFun p (lin 1)) (α - Finsupp.single i 1 + Finsupp.single j 1) := by
  have hint (β : ι →₀ ℤ) : Integrable (fun z ↦ dualFun p (lin 1) z * conj (mono β z))
      (haarT ι) := integrable_mul_conj_mono (isRieszProj_lin hp 1).integrable β
  simp only [coeff]
  have hsum (i : ι) : ∑ j, ∫ z, dualFun p (lin 1) z *
      conj (mono (α - Finsupp.single i 1 + Finsupp.single j 1) z) ∂haarT ι =
      ∫ z, ∑ j, dualFun p (lin 1) z *
        conj (mono (α - Finsupp.single i 1 + Finsupp.single j 1) z) ∂haarT ι :=
    (integral_finsetSum _ fun j _ ↦ hint _).symm
  simp only [hsum]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hterm (i j : ι) : dualFun p (lin 1) z *
      conj (mono (α - Finsupp.single i 1 + Finsupp.single j 1) z) =
      dualFun p (lin 1) z * conj (mono α z) * ((z i : ℂ) * conj (z j : ℂ)) := by
    rw [mono_add, mono_sub, mono_single, mono_single, zpow_one, zpow_one, map_mul, map_mul,
      Complex.conj_conj]
    ring
  have hsq : (∑ i, (z i : ℂ)) * ∑ j, conj (z j : ℂ) = ((‖lin 1 z‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : lin (1 : ι → ℂ) z = ∑ i, (z i : ℂ) := by simp [lin, linForm]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', h1, map_sum]
  have hd : dualFun (p + 2) (lin 1) z = dualFun p (lin 1) z * ((‖lin 1 z‖ ^ 2 : ℝ) : ℂ) := by
    rcases eq_or_ne (lin (1 : ι → ℂ) z) 0 with h | h
    · simp [dualFun, h]
    · rw [dualFun, dualFun, show p + 2 - 2 = p - 2 + (2 : ℕ) by push_cast; ring,
        Real.rpow_add (norm_pos_iff.2 h), Real.rpow_natCast, Complex.ofReal_mul]
      ring
  simp only [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hsq, hd]
  ring

/-- `∫ |ζ₁ + ζ₂|^a dm₂ = Γ(a + 1) / Γ(a/2 + 1)²` for `a > -1`. -/
theorem integral_norm_sum_two_rpow {a : ℝ} (ha : -1 < a) :
    ∫ z, ‖lin (1 : Fin 2 → ℂ) z‖ ^ a ∂haarT (Fin 2) =
      Real.Gamma (a + 1) / Real.Gamma (a / 2 + 1) ^ 2 := by
  have h (z : Fin 2 → Circle) : lin (1 : Fin 2 → ℂ) z = z 0 + z 1 := by
    simp [lin, linForm, Fin.sum_univ_two]
  simp only [h]
  exact recursions_integral_norm_add_rpow ha (by decide)

/-- The formula (6.7), for `p = 2n + 2`: the coefficients are those of the row `2n + 1` of Pascal's
triangle. -/
theorem eq_6_7 (n j : ℕ) :
    coeff (dualFun (2 * (n + 1)) (lin (1 : Fin 2 → ℂ)))
      (Finsupp.single 0 (n + 1 - j : ℤ) + Finsupp.single 1 (j - n : ℤ)) =
        ((2 * n + 1).choose j : ℂ) := by
  set α : Fin 2 →₀ ℤ := Finsupp.single 0 (n + 1 - j : ℤ) + Finsupp.single 1 (j - n : ℤ) with hα
  set β : ℕ → Fin 2 →₀ ℤ := fun k ↦
    Finsupp.single 0 (k - n : ℤ) + Finsupp.single 1 (n + 1 - k : ℤ) with hβ
  have hfun (z : Fin 2 → Circle) : dualFun (2 * (n + 1)) (lin 1) z =
      ∑ k ∈ Finset.range (2 * n + 1 + 1), ((2 * n + 1).choose k : ℂ) * mono (β k) z := by
    have h1 : lin (1 : Fin 2 → ℂ) z = z 0 + z 1 := by simp [lin, linForm, Fin.sum_univ_two]
    have h0 := Circle.coe_ne_zero (z 0)
    have h0' := Circle.coe_ne_zero (z 1)
    have hconj : conj ((z 0 : ℂ) + z 1) = (z 0 + z 1) * (z 0 : ℂ)⁻¹ * (z 1 : ℂ)⁻¹ := by
      rw [map_add, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        Circle.coe_inv]
      field_simp
      ring
    have h2 : dualFun (2 * (n + 1)) (lin 1) z =
        ((z 0 : ℂ) + z 1) ^ (n + 1) * conj ((z 0 : ℂ) + z 1) ^ n := by
      rw [dualFun, h1, show (2 * (n + 1) : ℝ) - 2 = (2 * n : ℕ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.mul_conj', mul_pow]
      ring
    have h3 : dualFun (2 * (n + 1)) (lin 1) z =
        ((z 0 : ℂ) + z 1) ^ (2 * n + 1) * ((z 0 : ℂ)⁻¹ ^ n * (z 1 : ℂ)⁻¹ ^ n) := by
      rw [h2, hconj, mul_pow, mul_pow, show 2 * n + 1 = (n + 1) + n by ring,
        pow_add _ (n + 1) n]
      ring
    rw [h3, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have : k ≤ 2 * n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hm : mono (β k) z = (z 0 : ℂ) ^ k * (z 1 : ℂ) ^ (2 * n + 1 - k) *
        ((z 0 : ℂ)⁻¹ ^ n * (z 1 : ℂ)⁻¹ ^ n) := by
      rw [hβ, mono_add, mono_single, mono_single,
        show (n + 1 - k : ℤ) = ((2 * n + 1 - k : ℕ) : ℤ) - n by omega,
        zpow_sub₀ h0, zpow_sub₀ h0', zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
        inv_pow, inv_pow]
      ring
    rw [hm]
    ring
  have hβα (k : ℕ) (hj : j ≤ 2 * n + 1) : β k - α = 0 ↔ k = 2 * n + 1 - j := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have := DFunLike.congr_fun h 0
      simp [hα, hβ] at this
      omega
    · intro h
      simp only [hα, hβ]
      congr 2 <;> omega
  have hcoeff : coeff (dualFun (2 * (n + 1)) (lin (1 : Fin 2 → ℂ))) α =
      ∑ k ∈ Finset.range (2 * n + 1 + 1),
        ((2 * n + 1).choose k : ℂ) * if β k - α = 0 then 1 else 0 := by
    have hi (k : ℕ) : Integrable (fun z ↦ ((2 * n + 1).choose k : ℂ) * mono (β k - α) z)
        (haarT (Fin 2)) := by
      refine (Integrable.of_bound ?_ 1 (Eventually.of_forall fun z ↦ ?_)).const_mul _
      · have : Continuous fun z : Fin 2 → Circle ↦ mono (β k - α) z := by
          unfold mono Finsupp.prod
          exact continuous_finsetProd _ fun i _ ↦
            (continuous_subtypeVal.comp (continuous_apply i)).zpow₀ _
              fun _ ↦ Or.inl (Circle.coe_ne_zero _)
        exact this.aestronglyMeasurable
      · simp [mono, Finsupp.prod, norm_prod]
    simp only [← integral_mono, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ hi k, coeff]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hfun, Finset.sum_mul, mono_sub, mul_assoc]
  rw [hcoeff]
  rcases le_or_gt j (2 * n + 1) with hj | hj
  · rw [Finset.sum_eq_single (2 * n + 1 - j)]
    · rw [ite_eq_left ((hβα _ hj).2 rfl), mul_one,
        Nat.choose_symm hj]
    · intro k _ hne
      rw [ite_eq_right (mt (hβα k hj).1 hne), mul_zero]
    · exact fun h ↦ (h (Finset.mem_range.2 (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right, mul_zero]
    intro h
    have := DFunLike.congr_fun (sub_eq_zero.1 h) 0
    simp [hα, hβ] at this
    omega

/-- The integrand of Cauchy's beta integral for the coefficient of `ζ₁^{1-k} ζ₂^k`. -/
private abbrev recursions_beta (p : ℝ) (k : ℤ) (θ : ℝ) : ℝ :=
  (2 * Real.cos (θ / 2)) ^ (p - 1) * Real.cos ((k - 1 / 2) * θ)

private lemma continuous_recursions_beta {p : ℝ} (hp : 1 ≤ p) (k : ℤ) :
    Continuous (recursions_beta p k) := by
  unfold recursions_beta
  have : Continuous fun θ : ℝ ↦ (2 * Real.cos (θ / 2)) ^ (p - 1) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ 2 * Real.cos (θ / 2)).rpow_const
      fun _ ↦ Or.inr (by linarith)
  exact this.mul (by fun_prop)

/-- The integration by parts that gives the recursion for the integrals. -/
private lemma recursions_beta_rec {p : ℝ} (hp : 1 ≤ p) (k : ℤ) :
    (p / 2 + k) * ∫ θ in (-Real.pi)..Real.pi, recursions_beta p (k + 1) θ =
      (p / 2 - k) * ∫ θ in (-Real.pi)..Real.pi, recursions_beta p k θ := by
  have hd (θ : ℝ) (hθ : θ ∈ uIcc (-Real.pi) Real.pi) :
      HasDerivAt (fun t ↦ (2 * Real.cos (t / 2)) ^ p * Real.sin (k * t))
        ((k - p / 2) * recursions_beta p k θ + (k + p / 2) * recursions_beta p (k + 1) θ) θ := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hc : 0 ≤ 2 * Real.cos (θ / 2) := mul_nonneg two_pos.le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have h1 : HasDerivAt (fun t ↦ 2 * Real.cos (t / 2)) (-Real.sin (θ / 2)) θ := by
      have := (((hasDerivAt_id θ).div_const 2).cos).const_mul 2
      exact this.congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (Real.cos (k * θ) * k) θ := by
      have := ((hasDerivAt_id θ).const_mul (k : ℝ)).sin
      exact this.congr_deriv (by simp)
    refine ((h1.rpow_const (p := p) (Or.inr hp)).mul h2).congr_deriv ?_
    have e : (2 * Real.cos (θ / 2)) ^ p =
        (2 * Real.cos (θ / 2)) ^ (p - 1) * (2 * Real.cos (θ / 2)) := by
      conv_rhs => arg 2; rw [← Real.rpow_one (2 * Real.cos (θ / 2))]
      rw [← Real.rpow_add_of_nonneg hc (by linarith) one_pos.le, sub_add_cancel]
    have e1 : Real.cos ((k - 1 / 2) * θ) = Real.cos (k * θ) * Real.cos (θ / 2) +
        Real.sin (k * θ) * Real.sin (θ / 2) := by
      rw [← Real.cos_sub]; congr 1; ring
    have e2 : Real.cos (((k + 1 : ℤ) - 1 / 2) * θ) = Real.cos (k * θ) * Real.cos (θ / 2) -
        Real.sin (k * θ) * Real.sin (θ / 2) := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    simp only [recursions_beta, e, e1, e2]
    ring
  have hi (j : ℤ) := (continuous_recursions_beta hp j).intervalIntegrable
    (μ := volume) (-Real.pi) Real.pi
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hi k).const_mul _).add ((hi (k + 1)).const_mul _))
  have hz : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hp0 : p ≠ 0 := by linarith
  rw [intervalIntegral.integral_add ((hi k).const_mul _) ((hi (k + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, neg_div,
    Real.cos_neg, hz, mul_zero, Real.zero_rpow hp0, zero_mul, zero_mul, sub_zero] at h
  linear_combination h

/-- The coefficient of `ζ₁^{1-k} ζ₂^k` is an integral on the circle. -/
private lemma recursions_coeff_eq_circle {p : ℝ} {α : Fin 2 →₀ ℤ} (hα : α 0 + α 1 = 1) :
    coeff (dualFun p (lin 1)) α = ∫ w : Circle,
      ((‖1 + (w : ℂ)‖ ^ (p - 2) : ℝ) : ℂ) * (1 + w) * (w : ℂ) ^ (-α 1) ∂haarC := by
  let f : (Fin 2 → Circle) →* Circle :=
    Pi.evalMonoidHom (fun _ ↦ Circle) 1 * (Pi.evalMonoidHom (fun _ ↦ Circle) 0)⁻¹
  have hf (z : Fin 2 → Circle) : f z = z 1 * (z 0)⁻¹ := rfl
  have : haarC.IsHaarMeasure := by unfold haarC; infer_instance
  have hC : haarC univ = 1 := by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self
  have hmp : MeasurePreserving f (haarT (Fin 2)) haarC := by
    refine MonoidHom.measurePreserving ?_ (fun w ↦ ⟨Pi.mulSingle 1 w, ?_⟩)
      (by rw [measure_univ, hC])
    · exact (continuous_apply 1).mul (continuous_apply 0).inv
    · rw [hf, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), inv_one, mul_one]
  have hm : Measurable fun w : Circle ↦
      ((‖1 + (w : ℂ)‖ ^ (p - 2) : ℝ) : ℂ) * (1 + w) * (w : ℂ) ^ (-α 1) := by fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, coeff]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have h0 := Circle.coe_ne_zero (z 0)
  have h1 := Circle.coe_ne_zero (z 1)
  have hlin : lin (1 : Fin 2 → ℂ) z = z 0 * (1 + (f z : ℂ)) := by
    rw [hf, Circle.coe_mul, Circle.coe_inv]
    simp [lin, linForm, Fin.sum_univ_two]
    field_simp
  have hmono : conj (mono α z) = (z 0 : ℂ)⁻¹ * (f z : ℂ) ^ (-α 1) := by
    have hαs : α = Finsupp.single 0 (1 - α 1) + Finsupp.single 1 (α 1) := by
      ext i
      fin_cases i <;> simp; omega
    conv_lhs => rw [hαs]
    rw [mono_add, mono_single, mono_single, map_mul, map_zpow₀, map_zpow₀,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_inv, hf,
      Circle.coe_mul, Circle.coe_inv, zpow_neg, mul_zpow, inv_zpow, inv_zpow, zpow_sub₀ h0,
      zpow_one]
    field_simp
    rw [one_div, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ h0)]
  simp only [dualFun, hlin, hmono, norm_mul, Circle.norm_coe, one_mul]
  field_simp

private lemma recursions_circle_value (p : ℝ) (k : ℤ) {θ : ℝ} (h1 : -Real.pi < θ)
    (h2 : θ < Real.pi) :
    ((‖1 + circleMap 0 1 θ‖ ^ (p - 2) : ℝ) : ℂ) * (1 + circleMap 0 1 θ) *
        circleMap 0 1 θ ^ (-k) =
      (recursions_beta p k θ : ℂ) -
        (((2 * Real.cos (θ / 2)) ^ (p - 1) * Real.sin ((k - 1 / 2) * θ) : ℝ) : ℂ) *
          Complex.I := by
  have hc : 0 < 2 * Real.cos (θ / 2) := mul_pos two_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have e := recursions_one_add_circleMap θ
  have hn : ‖1 + circleMap 0 1 θ‖ = 2 * Real.cos (θ / 2) := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_of_nonneg hc.le]
  have hr : (2 * Real.cos (θ / 2)) ^ (p - 1) =
      (2 * Real.cos (θ / 2)) ^ (p - 2) * (2 * Real.cos (θ / 2)) := by
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hc.ne']
  have hexp : Complex.exp ((θ / 2 : ℝ) * Complex.I) * circleMap 0 1 θ ^ (-k) =
      Complex.exp ((-((k - 1 / 2) * θ) : ℝ) * Complex.I) := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_intCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcs : Complex.exp ((-((k - 1 / 2) * θ) : ℝ) * Complex.I) =
      (Real.cos ((k - 1 / 2) * θ) : ℂ) - (Real.sin ((k - 1 / 2) * θ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hn, e, recursions_beta]
  rw [show ∀ a b c d : ℂ, a * (b * c) * d = (a * c) * (b * d) by intros; ring, hexp, hcs,
    ← Complex.ofReal_mul, ← hr]
  push_cast
  ring

private lemma recursions_coeff_eq_beta {p : ℝ} (hp : 1 ≤ p) {α : Fin 2 →₀ ℤ}
    (hα : α 0 + α 1 = 1) :
    coeff (dualFun p (lin 1)) α =
      (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, recursions_beta p (α 1) θ : ℝ) : ℂ) := by
  set k := α 1 with hk
  let g : ℂ → ℂ := fun w ↦ ((‖1 + w‖ ^ (p - 2) : ℝ) : ℂ) * (1 + w) * w ^ (-k)
  have hm : Measurable fun w : Circle ↦ g w := by
    unfold g
    fun_prop
  rw [recursions_coeff_eq_circle hα, ← hk]
  change ∫ w : Circle, g w ∂haarC = _
  rw [recursions_integral_haarC hm.aestronglyMeasurable, Real.circleAverage_def]
  have hper := (periodic_circleMap 0 1).comp g
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  simp only [Function.comp_def] at hshift
  rw [hshift, Complex.ofReal_mul, Complex.real_smul]
  congr 1
  let s : ℝ → ℝ := fun θ ↦ (2 * Real.cos (θ / 2)) ^ (p - 1) * Real.sin ((k - 1 / 2) * θ)
  have hs : Continuous s := by
    have : Continuous fun θ : ℝ ↦ (2 * Real.cos (θ / 2)) ^ (p - 1) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ 2 * Real.cos (θ / 2)).rpow_const
        fun _ ↦ Or.inr (by linarith)
    exact this.mul (by fun_prop)
  have hodd : ∫ θ in (-Real.pi)..Real.pi, s θ = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) s
    have e : (fun θ ↦ s (-θ)) = fun θ ↦ -s θ := by
      funext θ
      simp only [s, neg_div, Real.cos_neg, mul_neg, Real.sin_neg]
    rw [e, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have hae : ∀ᵐ θ : ℝ, θ ∈ uIoc (-Real.pi) Real.pi → g (circleMap 0 1 θ) =
      (recursions_beta p k θ : ℂ) - (s θ : ℂ) * Complex.I := by
    filter_upwards [Measure.ae_ne volume Real.pi] with θ hne hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ' : θ < Real.pi := lt_of_le_of_ne hθ.2 hne
    exact recursions_circle_value p k hθ.1 hθ'
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, zero_mul, sub_zero]
  · exact (Complex.continuous_ofReal.comp (continuous_recursions_beta hp k)).intervalIntegrable
      _ _
  · exact ((Complex.continuous_ofReal.comp hs).mul continuous_const).intervalIntegrable _ _

/-- The first coefficient, `k = 1`. -/
private lemma recursions_beta_one {p : ℝ} (hp : 1 ≤ p) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, recursions_beta p 1 θ =
      Real.Gamma p / (Real.Gamma (p / 2 + (1 - 1 : ℤ)) * Real.Gamma (p / 2 + (1 : ℤ))) := by
  have hm : Measurable fun w : Circle ↦ ‖1 + (w : ℂ)‖ ^ p := by fun_prop
  have h := recursions_integral_norm_one_add_rpow (a := p) (by linarith)
  rw [recursions_integral_haarC (h := fun w : ℂ ↦ ‖1 + w‖ ^ p)
    hm.aestronglyMeasurable, Real.circleAverage_def] at h
  have hper := (periodic_circleMap 0 1).comp fun w : ℂ ↦ ‖1 + w‖ ^ p
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  simp only [Function.comp_def] at hshift
  have hcongr : ∫ θ in (-Real.pi)..Real.pi, ‖1 + circleMap 0 1 θ‖ ^ p =
      ∫ θ in (-Real.pi)..Real.pi, 2 * recursions_beta p 1 θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hc : 0 ≤ 2 * Real.cos (θ / 2) := mul_nonneg two_pos.le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have e : (2 * Real.cos (θ / 2)) ^ p =
        (2 * Real.cos (θ / 2)) ^ (p - 1) * (2 * Real.cos (θ / 2)) := by
      conv_rhs => arg 2; rw [← Real.rpow_one (2 * Real.cos (θ / 2))]
      rw [← Real.rpow_add_of_nonneg hc (by linarith) one_pos.le, sub_add_cancel]
    have e1 : Real.cos (((1 : ℤ) - 1 / 2) * θ) = Real.cos (θ / 2) := by
      congr 1; push_cast; ring
    simp only [recursions_beta, e1]
    rw [recursions_one_add_circleMap, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_of_nonneg hc, e]
    ring
  rw [hshift, hcongr, intervalIntegral.integral_const_mul, smul_eq_mul] at h
  have hp2 : p / 2 ≠ 0 := by linarith
  have h1 : (p / 2 + ((1 - 1 : ℤ) : ℝ)) = p / 2 := by simp
  have h2 : (p / 2 + ((1 : ℤ) : ℝ)) = p / 2 + 1 := by simp
  have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp0 : p ≠ 0 := by linarith
  rw [h1, h2]
  rw [Real.Gamma_add_one hp0, Real.Gamma_add_one hp2] at h
  rw [Real.Gamma_add_one hp2]
  field_simp at h ⊢
  linear_combination h

/-- The formula (6.6): for `1 ≤ p < ∞` and `α₁ + α₂ = 1`, the coefficient of `ζ^α` in
`|ζ₁ + ζ₂|^{p-2} (ζ₁ + ζ₂)` is `Γ(p) / (Γ(p/2 + α₁) Γ(p/2 + α₂))` (it is `0` at the poles). -/
theorem eq_6_6 (hp : 1 ≤ p) {α : Fin 2 →₀ ℤ} (hα : α 0 + α 1 = 1) :
    coeff (dualFun p (lin 1)) α =
      ((Real.Gamma p / (Real.Gamma (p / 2 + α 0) * Real.Gamma (p / 2 + α 1)) : ℝ) : ℂ) := by
  set b : ℤ → ℝ := fun k ↦
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, recursions_beta p k θ with hb
  set t : ℤ → ℝ := fun k ↦
    Real.Gamma p / (Real.Gamma (p / 2 + (1 - k : ℤ)) * Real.Gamma (p / 2 + k)) with ht
  have hsymm (k : ℤ) : b (1 - k) = b k := by
    have : recursions_beta p (1 - k) = recursions_beta p k := by
      funext θ
      rw [recursions_beta, recursions_beta, ← Real.cos_neg ((k - 1 / 2) * θ)]
      congr 2
      push_cast
      ring
    simp only [hb, this]
  have htsymm (k : ℤ) : t (1 - k) = t k := by
    simp only [ht, sub_sub_cancel, mul_comm]
  have hbase : b 1 = t 1 := recursions_beta_one hp
  have hstep (k : ℤ) (hk : 1 ≤ k) (ih : b k = t k) : b (k + 1) = t (k + 1) := by
    have hpk : (0 : ℝ) < p / 2 + k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hrec : (p / 2 + k) * b (k + 1) = (p / 2 - k) * b k := by
      simp only [hb]
      linear_combination (2 * Real.pi)⁻¹ * recursions_beta_rec hp k
    have htrec : (p / 2 + k) * t (k + 1) = (p / 2 - k) * t k := by
      have h1 : Real.Gamma (p / 2 + (k + 1 : ℤ)) = (p / 2 + k) * Real.Gamma (p / 2 + k) := by
        rw [← Real.Gamma_add_one hpk.ne']
        push_cast
        ring_nf
      have h2 : (p / 2 + ((1 - (k + 1) : ℤ) : ℝ)) = p / 2 - k := by push_cast; ring
      have h3 : (p / 2 + ((1 - k : ℤ) : ℝ)) = p / 2 - k + 1 := by push_cast; ring
      simp only [ht, h1, h2, h3]
      rcases eq_or_ne (p / 2 - k) 0 with h0 | h0
      · rw [h0, Real.Gamma_zero, zero_mul, zero_mul, div_zero, mul_zero]
      · rw [Real.Gamma_add_one h0]
        field_simp
        have : p - 2 * k ≠ 0 := fun h ↦ h0 (by linarith)
        rw [div_mul_eq_div_div, div_self this]
    rw [ih] at hrec
    exact mul_left_cancel₀ hpk.ne' (hrec.trans htrec.symm)
  have hpos (k : ℤ) (hk : 1 ≤ k) : b k = t k := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 1 + m := ⟨(k - 1).toNat, by omega⟩
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have := hstep (1 + m) (by omega) (ih (by omega))
      rwa [Nat.cast_succ, ← add_assoc]
  have hall (k : ℤ) : b k = t k := by
    rcases le_or_gt 1 k with hk | hk
    · exact hpos k hk
    · rw [← hsymm, ← htsymm]
      exact hpos _ (by omega)
  rw [recursions_coeff_eq_beta hp hα, show α 0 = 1 - α 1 by omega]
  exact congrArg _ (hall (α 1))

end HilbertPoints
