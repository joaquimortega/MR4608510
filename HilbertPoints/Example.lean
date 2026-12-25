/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs
import HilbertPoints.LinearFormula
import HilbertPoints.Duality
import HilbertPoints.HalfPlane
import HilbertPoints.ExampleMoments

/-!
# A Hilbert point in `H⁴(𝕋³)` that is not one in `H^p(𝕋³)` for `p > 4`

Theorem 6.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- The function `φ` is continuous. -/
private theorem continuous_cubic : Continuous cubic := by unfold cubic; fun_prop

/-- The estimate in the proof of Theorem 6.2 for `p = ∞`: `‖φ - ε z₃³‖_∞ < 3 = ‖φ‖_∞` for some
`ε > 0`. -/
theorem exists_eLpNorm_top_cubic_sub_lt :
    ∃ ε : ℝ, 0 < ε ∧
      eLpNorm (fun z ↦ cubic z - ε * (z 2 : ℂ) ^ 3) ∞ (haarT (Fin 3)) < 3 ∧
      eLpNorm cubic ∞ (haarT (Fin 3)) = 3 := by
  have hc := continuous_cubic
  refine ⟨1 / 1000, by norm_num, ?_, le_antisymm ?_ ?_⟩
  · rw [eLpNorm_exponent_top (Continuous.aestronglyMeasurable (by fun_prop))]
    refine (eLpNormEssSup_le_of_ae_bound (ae_of_all _ norm_cubic_sub_le)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
      |>.trans_eq (ENNReal.ofReal_ofNat 3)
  · rw [eLpNorm_exponent_top hc.aestronglyMeasurable, ← ENNReal.ofReal_ofNat 3]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun z ↦ ?_)
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, Circle.norm_coe]
    norm_num
  · refine le_trans (le_of_eq ?_) (enorm_le_eLpNorm_top hc 1)
    have h : cubic 1 = 3 := by norm_num [cubic]
    rw [h, ← ofReal_norm, RCLike.norm_ofNat, ENNReal.ofReal_ofNat]

/-! ### The change of variables of (6.2) -/

/-- The frequencies of `ζ₁ = z₁³`, `ζ₂ = z₂³`, `ζ₃ = z₁ z₂ z₃`. -/
private def freq : Fin 3 → Fin 3 →₀ ℤ :=
  ![Finsupp.single 0 3, Finsupp.single 1 3,
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1]

/-- The frequencies of `ζ₁, ζ₂, ζ₃` are linearly independent. -/
private theorem linearIndependent_freq : LinearIndependent ℤ freq := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (i : Fin 3) := DFunLike.congr_fun hg i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [Fin.sum_univ_three, freq] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> omega

/-- `ψ(ζ) = ζ₁ + ζ₂ + ζ₃`. -/
private theorem lin_one_apply (z : Fin 3 → Circle) : lin 1 z = z 0 + z 1 + z 2 := by
  simp [lin, linForm, Fin.sum_univ_three]

/-- `φ(z) = ψ(ζ)`. -/
private theorem cubic_eq_lin (z : Fin 3 → Circle) : cubic z = lin 1 (monoMap freq z) := by
  rw [lin_one_apply]
  simp only [coe_monoMap, freq, cubic, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mono_add, mono_single]
  norm_cast
  simp only [pow_one]

/-- `|φ|^{p-2} φ` is `|ψ|^{p-2} ψ` composed with the change of variables. -/
private theorem dualFun_cubic (p : ℝ) (z : Fin 3 → Circle) :
    dualFun p cubic z = dualFun p (lin 1) (monoMap freq z) := by
  simp only [dualFun, cubic_eq_lin]

/-- `|ψ|^{p-2} ψ` is integrable. -/
private theorem integrable_dualFun_lin {p : ℝ} (hp : 1 ≤ p) :
    Integrable (dualFun p (lin (1 : Fin 3 → ℂ))) (haarT (Fin 3)) :=
  .of_bound (measurable_dualFun_lin p 1).aestronglyMeasurable _
    (ae_of_all _ (norm_dualFun_lin_le hp 1))

/-- `|φ|^{p-2} φ` is integrable. -/
private theorem integrable_dualFun_cubic {p : ℝ} (hp : 1 ≤ p) :
    Integrable (dualFun p cubic) (haarT (Fin 3)) := by
  have h := (measurePreserving_monoMap (κ := Fin 3) linearIndependent_freq).integrable_comp
    (measurable_dualFun_lin p 1).aestronglyMeasurable
  exact (h.2 (integrable_dualFun_lin hp)).congr (ae_of_all _ fun z ↦ (dualFun_cubic p z).symm)

/-- The coefficients of `|φ|^{p-2} φ` at the image of the frequency `k` under the change of
variables are those of `|ψ|^{p-2} ψ` at `k`. -/
private theorem coeff_dualFun_cubic (p : ℝ) (k : Fin 3 →₀ ℤ) :
    coeff (dualFun p cubic) (k.sum fun i n ↦ n • freq i) = coeff (dualFun p (lin 1)) k := by
  have hm := measurePreserving_monoMap (κ := Fin 3) linearIndependent_freq
  have hmeas : AEStronglyMeasurable (fun w ↦ dualFun p (lin 1) w * conj (mono k w))
      (Measure.map (monoMap freq) (haarT (Fin 3))) := by
    rw [hm.map_eq]
    exact (measurable_dualFun_lin p 1).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp (continuous_mono k)).aestronglyMeasurable
  unfold coeff
  conv_rhs => rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hmeas]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [dualFun_cubic, mono_monoMap])

/-- The image of the frequency `k` under the change of variables. -/
private theorem sum_freq (k : Fin 3 →₀ ℤ) :
    (k.sum fun i n ↦ n • freq i) = k 0 • freq 0 + k 1 • freq 1 + k 2 • freq 2 := by
  rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℤ (freq i)), Fin.sum_univ_three]

/-- `Φ(p)` is the coefficient of `|φ|^{p-2} φ` at `z₃³`. -/
private theorem cubicCoeff_eq_coeff (p : ℝ) :
    cubicCoeff p = coeff (dualFun p cubic) (Finsupp.single 2 3) := by
  simp only [cubicCoeff, coeff, mono_single]
  rfl

/-- The frequency `(-1, -1, 3)` in the variables `ζ`, which corresponds to `z₃³`. -/
private def freqThird : Fin 3 →₀ ℤ :=
  Finsupp.single 0 (-1) + Finsupp.single 1 (-1) + Finsupp.single 2 3

/-- `Φ(p)` is the coefficient of `|ψ|^{p-2} ψ` at the frequency `(-1, -1, 3)`. -/
private theorem cubicCoeff_eq_coeff_lin (p : ℝ) :
    cubicCoeff p = coeff (dualFun p (lin 1)) freqThird := by
  have e : (freqThird.sum fun i n ↦ n • freq i) = Finsupp.single 2 3 := by
    rw [sum_freq]
    ext i
    fin_cases i <;> simp [freqThird, freq]
  rw [cubicCoeff_eq_coeff, ← e, coeff_dualFun_cubic]

/-- The formula (6.2): `Φ(p)` is the Fourier coefficient of `|ψ|^{p-2} ψ`, `ψ(ζ) = ζ₁ + ζ₂ + ζ₃`, at
the frequency `(-1, -1, 3)`. -/
theorem eq_6_2 (p : ℝ) :
    cubicCoeff p =
      ∫ z : Fin 3 → Circle, dualFun p (lin 1) z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3)
        ∂haarT (Fin 3) := by
  rw [cubicCoeff_eq_coeff_lin]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h1 (i : Fin 3) : conj ((z i : ℂ) ^ (-1 : ℤ)) = z i := by
    rw [zpow_neg_one, map_inv₀, ← Complex.inv_eq_conj (Circle.norm_coe _), inv_inv]
  have h2 : conj (mono freqThird z) = z 0 * z 1 * conj ((z 2 : ℂ) ^ 3) := by
    rw [freqThird, mono_add, mono_add, mono_single, mono_single, mono_single, map_mul, map_mul,
      h1, h1]
    rfl
  dsimp only
  rw [h2]
  simp only [mul_assoc]

/-! ### The characterization of the Hilbert points -/

/-- The coefficients of `φ`. -/
private def cubicPoly : (Fin 3 →₀ ℤ) →₀ ℂ :=
  Finsupp.single (freq 0) 1 + Finsupp.single (freq 1) 1 + Finsupp.single (freq 2) 1

/-- `φ` is the polynomial with coefficients `cubicPoly`. -/
private theorem trigPoly_cubicPoly : trigPoly cubicPoly = cubic := by
  funext z
  rw [cubic_eq_lin, lin_one_apply]
  simp [cubicPoly, trigPoly_add, trigPoly_single, coe_monoMap]

/-- The three frequencies of `φ` are analytic. -/
private theorem freq_mem_cone (i : Fin 3) : freq i ∈ cone (Fin 3) := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [freq]

/-- `φ` is an analytic polynomial. -/
private theorem isAnalytic_cubicPoly : IsAnalytic cubicPoly := by
  classical
  intro α hα
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hα
  simp only [cubicPoly, Finsupp.add_apply, Finsupp.single_apply] at hα
  by_cases h0 : freq 0 = α
  · exact h0 ▸ freq_mem_cone 0
  by_cases h1 : freq 1 = α
  · exact h1 ▸ freq_mem_cone 1
  by_cases h2 : freq 2 = α
  · exact h2 ▸ freq_mem_cone 2
  simp [h0, h1, h2] at hα

/-- The Fourier coefficients of `φ`. -/
private theorem coeff_cubic : coeff cubic = cubicPoly := by
  rw [← trigPoly_cubicPoly, coeff_trigPoly]

/-- `φ` is in every Hardy space. -/
private theorem memHardy_cubic (p : ℝ≥0∞) : MemHardy p cubic :=
  trigPoly_cubicPoly ▸ memHardy_trigPoly isAnalytic_cubicPoly p

/-- The three frequencies of `φ` are distinct. -/
private theorem freq_ne {i j : Fin 3} (h : i ≠ j) : freq i ≠ freq j :=
  fun e ↦ h (linearIndependent_freq.injective e)

/-- `φ` is not zero. -/
private theorem cubic_ne_zero : ¬ cubic =ᵐ[haarT (Fin 3)] 0 := by
  intro h
  have h1 := congrFun (coeff_congr h) (freq 0)
  have h2 : coeff (0 : (Fin 3 → Circle) → ℂ) (freq 0) = 0 := by simp [coeff]
  rw [h2, coeff_cubic] at h1
  simp [cubicPoly, freq_ne] at h1

/-- `φ` has no term `z₃³`. -/
private theorem cubicPoly_single_two : cubicPoly (Finsupp.single 2 3) = 0 := by
  have hne (i : Fin 3) : freq i ≠ Finsupp.single 2 3 := fun h ↦ by
    have h2 := DFunLike.congr_fun h 2
    fin_cases i <;> simp [freq] at h2
  simp [cubicPoly, hne]

/-- A rotation that multiplies `φ` by `u` fixes the frequencies of the nonzero coefficients of
`|φ|^{p-2} φ` up to the factor `u`. -/
private theorem mono_eq_of_coeff_dualFun_cubic_ne_zero (p : ℝ) (α : Fin 3 →₀ ℤ)
    (w : Fin 3 → Circle) (u : Circle) (h : ∀ z, cubic (w * z) = u * cubic z)
    (hne : coeff (dualFun p cubic) α ≠ 0) : mono α w = u := by
  have hd : (fun z ↦ dualFun p cubic (w * z)) = fun z ↦ (u : ℂ) * dualFun p cubic z := by
    funext z
    simp only [dualFun, h, norm_mul, Circle.norm_coe, one_mul]
    ring
  have e := coeff_translate w (dualFun p cubic) α
  have hc : coeff (fun z ↦ (u : ℂ) * dualFun p cubic z) α =
      u * coeff (dualFun p cubic) α := by
    simp only [coeff, mul_assoc]
    exact integral_const_mul _ _
  rw [hd, hc] at e
  exact (mul_right_cancel₀ hne e).symm

/-- There is a primitive cube root of unity on the circle. -/
private theorem exists_cube_root : ∃ ω : Circle, ω ^ 3 = 1 ∧ ∀ n : ℤ, ω ^ n = 1 → 3 ∣ n := by
  set ω : Circle := Circle.exp (2 * Real.pi / 3) with hω
  have h3 : ω ^ 3 = 1 := by
    rw [hω, ← Circle.exp_nsmul, show (3 : ℕ) • (2 * Real.pi / 3) = 2 * Real.pi by
      rw [nsmul_eq_mul]; push_cast; ring, Circle.exp_two_pi]
  refine ⟨ω, h3, fun n hn ↦ ?_⟩
  rw [hω, ← Circle.exp_zsmul, Circle.exp_eq_one] at hn
  obtain ⟨m, hm⟩ := hn
  rw [zsmul_eq_mul] at hm
  have : (n : ℝ) = 3 * m := by
    have : (n : ℝ) * (2 * Real.pi) = 3 * m * (2 * Real.pi) := by linear_combination 3 * hm
    exact mul_right_cancel₀ (by positivity) this
  exact ⟨m, by exact_mod_cast this⟩

/-- A monomial in three variables. -/
private theorem mono_eq_prod (α : Fin 3 →₀ ℤ) (w : Fin 3 → Circle) :
    mono α w = ((w 0 ^ α 0 * w 1 ^ α 1 * w 2 ^ α 2 : Circle) : ℂ) := by
  rw [mono, Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _), Fin.prod_univ_three]
  push_cast
  rfl

/-- The frequencies of the nonzero coefficients of `|φ|^{p-2} φ` satisfy `|α| = 3` and
`α₁ ≡ α₂ ≡ α₃ (mod 3)`. -/
private theorem freq_of_coeff_dualFun_cubic_ne_zero (p : ℝ) (α : Fin 3 →₀ ℤ)
    (h : coeff (dualFun p cubic) α ≠ 0) :
    α 0 + α 1 + α 2 = 3 ∧ 3 ∣ α 0 - α 1 ∧ 3 ∣ α 0 - α 2 := by
  have key' (w : Fin 3 → Circle) (u : Circle) (hw : ∀ z, cubic (w * z) = u * cubic z) :
      w 0 ^ α 0 * w 1 ^ α 1 * w 2 ^ α 2 = u := by
    have e := mono_eq_of_coeff_dualFun_cubic_ne_zero p α w u hw h
    rwa [mono_eq_prod, Circle.coe_inj] at e
  obtain ⟨ω, h3, hω⟩ := exists_cube_root
  have h3' : (ω : ℂ) ^ 3 = 1 := by exact_mod_cast congrArg ((↑) : Circle → ℂ) h3
  have hrot (a b c : Circle) (ha : (a : ℂ) ^ 3 = 1) (hb : (b : ℂ) ^ 3 = 1)
      (habc : (a : ℂ) * b * c = 1) (z : Fin 3 → Circle) :
      cubic (![a, b, c] * z) = (1 : Circle) * cubic z := by
    simp only [cubic, Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Circle.coe_mul, Circle.coe_one]
    linear_combination (z 0 : ℂ) ^ 3 * ha + (z 1 : ℂ) ^ 3 * hb +
      (z 0 : ℂ) * z 1 * z 2 * habc
  have h6 : (ω : ℂ) ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3', one_pow]
  have e1 := key' _ 1 (hrot ω (ω ^ 2) 1 h3' (by push_cast; rw [← pow_mul]; exact h6)
    (by push_cast; linear_combination h3'))
  have e2 := key' _ 1 (hrot ω 1 (ω ^ 2) h3' (by simp)
    (by push_cast; linear_combination h3'))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_zpow, mul_one, ← zpow_natCast, ← zpow_mul, ← zpow_add] at e1 e2
  have d1 := hω _ e1
  have d2 := hω _ e2
  push_cast at d1 d2
  refine ⟨?_, by omega, by omega⟩
  -- homogeneity
  have hhom (t : Circle) (z : Fin 3 → Circle) :
      cubic ((fun _ ↦ t) * z) = (t ^ 3 : Circle) * cubic z := by
    simp only [cubic, Pi.mul_apply, Circle.coe_mul, Circle.coe_pow]
    ring
  have hsum (t : Circle) : t ^ (α 0 + α 1 + α 2 - 3) = 1 := by
    have e := key' _ _ (hhom t)
    rw [← zpow_add, ← zpow_add, ← zpow_natCast] at e
    rw [zpow_sub, e]
    exact mul_inv_cancel _
  by_contra hne
  have hm : (α 0 + α 1 + α 2 - 3 : ℤ) ≠ 0 := by omega
  have hm' : ((α 0 + α 1 + α 2 - 3 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hm
  have e := hsum (Circle.exp (Real.pi / (α 0 + α 1 + α 2 - 3 : ℤ)))
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hm'] at e
  have e' := congrArg ((↑) : Circle → ℂ) e
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at e'
  norm_num at e'

/-- The coefficients of `|ψ|^{p-2} ψ` at `ζ₁, ζ₂, ζ₃` are equal and positive. -/
private theorem exists_pos_coeff_dualFun_lin {p : ℝ} (hp : 1 ≤ p) :
    ∃ l : ℝ, 0 < l ∧ ∀ j : Fin 3,
      coeff (dualFun p (lin 1)) (Finsupp.single j 1) = (l : ℂ) := by
  have h1 : (1 : Fin 3 → ℂ) 0 ≠ 0 := one_ne_zero
  refine ⟨p / 2 * radialMean (p - 2) (1 : Fin 3 → ℂ) 0,
    mul_pos (by linarith) (radialMean_pos (by linarith) h1), fun j ↦ ?_⟩
  have h := rieszCoeff_eq hp (1 : Fin 3 → ℂ) j
  rw [radialMean_eq_of_norm_eq (k := 0) (by simp)] at h
  rw [show coeff (dualFun p (lin 1)) (Finsupp.single j 1) = rieszCoeff p (1 : Fin 3 → ℂ) j from
    rfl, h]
  simp

/-- The coefficients of `|φ|^{p-2} φ` at the frequencies of `φ`. -/
private theorem coeff_dualFun_cubic_freq (p : ℝ) (i : Fin 3) :
    coeff (dualFun p cubic) (freq i) = coeff (dualFun p (lin 1)) (Finsupp.single i 1) := by
  rw [← coeff_dualFun_cubic, Finsupp.sum_single_index (zero_smul ℤ (freq i)), one_smul]

/-- The Fourier coefficients of `|φ|^{p-2} φ` in the narrow cone, if `Φ(p) = 0`. -/
private theorem indicator_coeff_dualFun_cubic {p l : ℝ}
    (hl : ∀ j : Fin 3, coeff (dualFun p (lin 1)) (Finsupp.single j 1) = (l : ℂ))
    (h0 : cubicCoeff p = 0) (α : Fin 3 →₀ ℤ) :
    (cone (Fin 3)).indicator (coeff (dualFun p cubic)) α = l * cubicPoly α := by
  classical
  have hfreq (i : Fin 3) : cubicPoly (freq i) = 1 := by
    fin_cases i <;> simp [cubicPoly, freq_ne]
  by_cases h : ∃ i, α = freq i
  · obtain ⟨i, rfl⟩ := h
    rw [indicator_of_mem (freq_mem_cone i), coeff_dualFun_cubic_freq, hl, hfreq, mul_one]
  push Not at h
  have hc : cubicPoly α = 0 := by
    simp [cubicPoly, (h 0).symm, (h 1).symm, (h 2).symm]
  rw [hc, mul_zero, indicator_apply_eq_zero]
  intro hα
  by_contra hne
  obtain ⟨hs, d1, d2⟩ := freq_of_coeff_dualFun_cubic_ne_zero p α hne
  have a0 := hα 0
  have a1 := hα 1
  have a2 := hα 2
  have ext3 (β : Fin 3 →₀ ℤ) (e0 : α 0 = β 0) (e1 : α 1 = β 1) (e2 : α 2 = β 2) : α = β := by
    ext i; fin_cases i <;> assumption
  have cases : (α 0 = 3 ∧ α 1 = 0 ∧ α 2 = 0) ∨ (α 0 = 0 ∧ α 1 = 3 ∧ α 2 = 0) ∨
      (α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 1) ∨ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 3) := by omega
  rcases cases with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · exact h 0 (ext3 _ (by simp [freq, c0]) (by simp [freq, c1]) (by simp [freq, c2]))
  · exact h 1 (ext3 _ (by simp [freq, c0]) (by simp [freq, c1]) (by simp [freq, c2]))
  · exact h 2 (ext3 _ (by simp [freq, c0]) (by simp [freq, c1]) (by simp [freq, c2]))
  · refine hne ?_
    rw [ext3 (Finsupp.single 2 3) (by simp [c0]) (by simp [c1]) (by simp [c2]),
      ← cubicCoeff_eq_coeff, h0]

/-- `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point in `H^p(𝕋³)`, `1 ≤ p < ∞`, if and only if
`Φ(p) = 0`. -/
theorem isHilbertPoint_cubic_iff {p : ℝ} (hp : 1 ≤ p) :
    IsHilbertPoint (.ofReal p) cubic ↔ cubicCoeff p = 0 := by
  have h1 : (1 : ℝ≥0∞) ≤ .ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  rw [theorem_2_2_a h1 ENNReal.ofReal_ne_top (memHardy_cubic _) cubic_ne_zero, htr]
  have hcoeff (l : ℝ) (α : Fin 3 →₀ ℤ) :
      coeff (fun z ↦ (l : ℂ) * cubic z) α = l * cubicPoly α := by
    rw [← coeff_cubic]
    exact integral_const_mul (l : ℂ) (fun z ↦ cubic z * conj (mono α z)) ▸
      integral_congr_ae (ae_of_all _ fun z ↦ mul_assoc _ _ _)
  constructor
  · rintro ⟨l, -, h⟩
    have e := congrFun h.coeff_eq (Finsupp.single 2 3)
    have hm : Finsupp.single (2 : Fin 3) (3 : ℤ) ∈ cone (Fin 3) := fun i ↦ by
      fin_cases i <;> simp
    rw [hcoeff, cubicPoly_single_two, mul_zero, indicator_of_mem hm, ← cubicCoeff_eq_coeff] at e
    exact e.symm
  · intro h0
    obtain ⟨l, hl0, hl⟩ := exists_pos_coeff_dualFun_lin hp
    refine ⟨l, hl0, integrable_dualFun_cubic hp, ?_, ?_⟩
    · exact ((memHardy_cubic 1).memLp.integrable le_rfl).const_mul _
    · funext α
      rw [hcoeff, indicator_coeff_dualFun_cubic hl h0]

/-! ### The formula (6.3) -/

/-- `|ψ|^{2n} ψ = ψ^{n+1} conj(ψ)^n`. -/
private theorem dualFun_even_lin (n : ℕ) (z : Fin 3 → Circle) :
    dualFun (2 * (n + 1)) (lin (1 : Fin 3 → ℂ)) z =
      lin 1 z ^ (n + 1) * conj (lin 1 z) ^ n := by
  have e : (2 * (n + 1) - 2 : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [dualFun, e, Real.rpow_natCast, pow_mul, pow_succ (lin 1 z) n,
    mul_right_comm, ← mul_pow, Complex.mul_conj']
  push_cast
  ring

/-- The formula (6.3) for `Φ(2(n + 1))`. -/
theorem eq_6_3 (n : ℕ) :
    cubicCoeff (2 * (n + 1)) = (n + 1) * ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n,
      (Nat.multinomial Finset.univ β : ℂ) ^ 2 * (β 0 * β 1) /
        ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) := by
  have h1 : cubicCoeff (2 * (n + 1)) =
      coeff (fun z ↦ lin (1 : Fin 3 → ℂ) z ^ (n + 1) * conj (lin 1 z) ^ n) freqThird := by
    rw [cubicCoeff_eq_coeff_lin]
    simp only [coeff, dualFun_even_lin]
  have hmp (α : Fin 3 → ℕ) : multiPow (1 : Fin 3 → ℂ) α = 1 := by simp [multiPow]
  rw [h1, coeff_lin_pow_mul_conj_pow, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hb := (Finset.mem_piAntidiag.1 hβ).1
  have hcond (α : Fin 3 → ℕ) : (∀ j, (α j : ℤ) = β j + freqThird j) ↔
      α 0 + 1 = β 0 ∧ α 1 + 1 = β 1 ∧ α 2 = β 2 + 3 := by
    have k0 : freqThird 0 = -1 := by simp [freqThird]
    have k1 : freqThird 1 = -1 := by simp [freqThird]
    have k2 : freqThird 2 = 3 := by simp [freqThird]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, k0, k1, k2]
    omega
  calc _ = (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) (n + 1),
        if α 0 + 1 = β 0 ∧ α 1 + 1 = β 1 ∧ α 2 = β 2 + 3 then
          (Nat.multinomial Finset.univ α : ℂ) else 0) * Nat.multinomial Finset.univ β := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [hcond, hmp, map_one, mul_one, ite_mul, zero_mul]
    _ = _ := by
        rw [sum_multinomial_shift hb]
        ring

/-! ### The integral of (6.4) -/

/-- Almost every point of the polydisc has coordinates of modulus at most `1`. -/
private theorem ae_norm_le_one_pi {ι : Type*} [Fintype ι] :
    ∀ᵐ w ∂Measure.pi fun _ : ι ↦ areaD, ∀ i, ‖w i‖ ≤ 1 :=
  ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ areaD) i).quasiMeasurePreserving.ae
    (ae_norm_lt_one_areaD.mono fun _ h ↦ h.le)

/-- The weight `3 (1 - x²)²` of (6.4) lies between `0` and `3` for `0 ≤ x ≤ 1`. -/
private theorem weight_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 3 * (1 - x ^ 2) ^ 2 ∧ 3 * (1 - x ^ 2) ^ 2 ≤ 3 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  exact ⟨by positivity, by linarith [pow_le_one₀ h1 h2 (n := 2)]⟩

/-- `|w₁ + w₂ + w₃|^q` is integrable on `𝔻³` for `q > -2`. -/
private theorem integrable_norm_sum_rpow_aux {q : ℝ} (hq : -2 < q) :
    Integrable (fun w : Fin 3 → ℂ ↦ ‖w 0 + w 1 + w 2‖ ^ q) (Measure.pi fun _ ↦ areaD) := by
  have hm : Measurable (fun w : Fin 3 → ℂ ↦ ‖w 0 + w 1 + w 2‖ ^ q) := by
    exact Measurable.pow_const (by fun_prop) _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hG : Measurable fun w : Fin 3 → ℂ ↦ ENNReal.ofReal (‖w 0 + w 1 + w 2‖ ^ q) :=
    hm.ennreal_ofReal
  rw [lintegral_pi_fin_three areaD hG]
  have hval (x : ℂ) (y : Fin 2 → ℂ) : (Fin.cons x y : Fin 3 → ℂ) 0 + (Fin.cons x y : Fin 3 → ℂ) 1
      + (Fin.cons x y : Fin 3 → ℂ) 2 = 1 * x + (y 0 + y 1) := by
    simp only [Fin.cons_zero, Fin.cons_one, show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ,
      one_mul, add_assoc]
  simp only [hval]
  obtain ⟨C, hC⟩ := exists_lintegral_areaD_le hq (one_ne_zero (α := ℂ)) 2
  refine (lintegral_mono_ae (ae_norm_le_one_pi.mono fun y hy ↦ hC (y 0 + y 1) ?_)).trans_lt
    (by simp)
  exact (norm_add_le _ _).trans (by linarith [hy 0, hy 1])

/-- The integral in (6.4) converges for `p > 4`. -/
theorem integrable_norm_sum_rpow {q : ℝ} (hq : -2 < q) :
    Integrable (fun w : Fin 3 → ℂ ↦ ‖w 0 + w 1 + w 2‖ ^ q * (3 * (1 - ‖w 2‖ ^ 2) ^ 2))
      (Measure.pi fun _ ↦ areaD) := by
  refine (integrable_norm_sum_rpow_aux hq).mul_bdd (c := 3)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine ae_norm_le_one_pi.mono fun w hw ↦ ?_
  obtain ⟨h0, h3⟩ := weight_bounds (norm_nonneg _) (hw 2)
  rwa [Real.norm_of_nonneg h0]

/-! ### The formula (6.4) at the even integers -/

/-- The formula (6.4) at `p = 2 (k + 3)`. -/
private theorem eq_6_4_even (k : ℕ) {p : ℝ} (hp : p = 2 * (k + 3)) :
    cubicCoeff p = ((p / 2 * (p / 2 - 1) * (p / 2 - 2) / 6 * ((p - 2) * (p - 4) / 4) *
      ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
        ∂Measure.pi fun _ ↦ areaD : ℝ) : ℂ) := by
  have h1 := eq_6_3 (k + 2)
  rw [show (2 * ((k + 2 : ℕ) + 1) : ℝ) = p by rw [hp]; push_cast; ring] at h1
  have h2 : p - 6 = ((2 * k : ℕ) : ℝ) := by rw [hp]; push_cast; ring
  have h3 : cubicCoeff p = (((k + 3) * ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3))
      (k + 2), (Nat.multinomial Finset.univ β : ℝ) ^ 2 * (β 0 * β 1) /
        ((β 2 + 1) * (β 2 + 2) * (β 2 + 3)) : ℝ) : ℂ) := by
    rw [h1]
    push_cast
    ring
  simp only [h3, sum_multinomial_sq_shift, h2, Real.rpow_natCast, integral_areaD_norm_sum_pow]
  rw [hp]
  ring_nf

/-! ### The analytic continuation of (6.4) -/

/-- The left side of (6.4) at `p = 2 s + 4`. -/
private def lhsInt (s : ℂ) : ℂ :=
  ∫ z : Fin 3 → Circle, (‖lin 1 z‖ : ℂ) ^ (2 * s) *
    ((‖lin 1 z‖ ^ 2 : ℝ) * lin 1 z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3)) ∂haarT (Fin 3)

/-- The integral on the right side of (6.4) at `p = 2 s + 4`. -/
private def rhsInt (s : ℂ) : ℂ :=
  ∫ w : Fin 3 → ℂ, (‖w 0 + w 1 + w 2‖ : ℂ) ^ (2 * s) *
    ((‖w 0 + w 1 + w 2‖ ^ (-2 : ℝ) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2) : ℝ) : ℂ)
      ∂Measure.pi fun _ ↦ areaD

/-- The difference of the two sides of (6.4) at `p = 2 s + 4`. -/
private def diff64 (s : ℂ) : ℂ :=
  lhsInt s - (s + 2) * (s + 1) * s / 6 * ((s + 1) * s) * rhsInt s

/-- `|ψ| ≤ 3`. -/
private theorem norm_lin_one_le (z : Fin 3 → Circle) : ‖lin 1 z‖ ≤ 3 := by
  rw [lin_one_apply]
  refine (norm_add₃_le).trans ?_
  simp only [Circle.norm_coe]
  norm_num

/-- The factor `z₁ z₂ conj(z₃³)` is unimodular. -/
private theorem norm_mono_lin (z : Fin 3 → Circle) (a : ℂ) :
    ‖a * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3)‖ = ‖a‖ := by
  simp

/-- `lhsInt` is holomorphic in `Re s > 0`. -/
private theorem differentiableOn_lhsInt : DifferentiableOn ℂ lhsInt {s | 0 < s.re} := by
  have hG : Continuous fun z : Fin 3 → Circle ↦
      ((‖lin 1 z‖ ^ 2 : ℝ) : ℂ) * lin 1 z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3) := by
    have := continuous_lin (1 : Fin 3 → ℂ)
    fun_prop
  refine differentiableOn_integral_rpow (B := 3) (continuous_lin 1).norm.aestronglyMeasurable
    hG.aestronglyMeasurable (fun _ ↦ norm_nonneg _) (ae_of_all _ norm_lin_one_le) fun ε hε ↦ ?_
  have h : Continuous fun z : Fin 3 → Circle ↦ ((‖lin 1 z‖ ^ (2 * ε) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_lin 1).norm.rpow_const fun _ ↦ Or.inr (by positivity))
  exact (h.mul hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `rhsInt` is holomorphic in `Re s > 0`. -/
private theorem differentiableOn_rhsInt : DifferentiableOn ℂ rhsInt {s | 0 < s.re} := by
  have hs : Measurable fun w : Fin 3 → ℂ ↦ ‖w 0 + w 1 + w 2‖ := by fun_prop
  have hw : Measurable fun w : Fin 3 → ℂ ↦ 3 * (1 - ‖w 2‖ ^ 2) ^ 2 := by fun_prop
  have hG : Measurable fun w : Fin 3 → ℂ ↦
      ((‖w 0 + w 1 + w 2‖ ^ (-2 : ℝ) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hs.pow_const _).mul hw)
  refine differentiableOn_integral_rpow (B := 3) hs.aestronglyMeasurable hG.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _) (ae_norm_le_one_pi.mono fun w h ↦ ?_) fun ε hε ↦ ?_
  · exact norm_add₃_le.trans (by linarith [h 0, h 1, h 2])
  refine (integrable_norm_sum_rpow (q := 2 * ε - 2) (by linarith)).mono
    ((Complex.measurable_ofReal.comp (hs.pow_const _)).mul hG).aestronglyMeasurable
    (ae_norm_le_one_pi.mono fun w h ↦ ?_)
  have hW := (weight_bounds (norm_nonneg _) (h 2)).1
  have h0 := norm_nonneg (w 0 + w 1 + w 2)
  rw [← Complex.ofReal_mul, Complex.norm_real, ← mul_assoc, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg h0 _)) hW),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) hW)]
  refine mul_le_mul_of_nonneg_right ?_ hW
  rcases h0.eq_or_lt with h' | h'
  · rw [← h', Real.zero_rpow (by positivity), zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · rw [← Real.rpow_add h', sub_eq_add_neg]

/-- A complex power `2 s` of a nonnegative number at a real `s`. -/
private theorem ofReal_cpow_two_mul_ofReal {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    (x : ℂ) ^ (2 * (s : ℂ)) = ((x ^ (2 * s) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hx]
  push_cast
  rfl

/-- At the real points `s ≠ 1`, `diff64 s` is the difference of the two sides of (6.4). -/
private theorem diff64_ofReal {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {p : ℝ} (hp : p = 2 * s + 4) :
    diff64 s = cubicCoeff p - ((p / 2 * (p / 2 - 1) * (p / 2 - 2) / 6 * ((p - 2) * (p - 4) / 4) *
      ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
        ∂Measure.pi fun _ ↦ areaD : ℝ) : ℂ) := by
  have hL : lhsInt s = cubicCoeff p := by
    rw [eq_6_2, lhsInt]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have e : ‖lin 1 z‖ ^ (2 * s) * ‖lin 1 z‖ ^ 2 = ‖lin 1 z‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖lin 1 z‖ 2, ← Real.rpow_add' (norm_nonneg _)
        (by push_cast; positivity)]
      congr 1
      rw [hp]; push_cast; ring
    simp only [dualFun, ofReal_cpow_two_mul_ofReal (norm_nonneg _), ← e]
    push_cast
    ring
  have hR : rhsInt s = ((∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) *
      (3 * (1 - ‖w 2‖ ^ 2) ^ 2) ∂Measure.pi fun _ ↦ areaD : ℝ) : ℂ) := by
    rw [rhsInt, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have h0 := norm_nonneg (w 0 + w 1 + w 2)
    have e : ‖w 0 + w 1 + w 2‖ ^ (2 * s) * ‖w 0 + w 1 + w 2‖ ^ (-2 : ℝ) =
        ‖w 0 + w 1 + w 2‖ ^ (p - 6) := by
      have h6 : p - 6 = 2 * s + -2 := by rw [hp]; ring
      rcases h0.eq_or_lt with h' | h'
      · rw [← h', h6, Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow]
        exact fun h ↦ hs1 (by linarith)
      · rw [h6, Real.rpow_add h']
    dsimp only
    rw [ofReal_cpow_two_mul_ofReal h0, ← e]
    push_cast
    ring
  rw [diff64, hL, hR, hp]
  push_cast
  ring

/-- `|x^{2(s+1)}| = x^{2 Re s + 2}` for `x ≥ 0` and `Re s > 0`. -/
private theorem norm_ofReal_cpow_two_mul_add_one {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ) ^ (2 * (s + 1))‖ = x ^ (2 * s.re + 2) := by
  have e : (2 * (s + 1)).re = 2 * s.re + 2 := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.one_re]
    ring
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx (by rw [e]; positivity), e]

/-- The bound for the left side of (6.4) at `p = 2 s + 6`. -/
private theorem norm_lhsInt_add_one_le {s : ℂ} (hs : 0 < s.re) :
    ‖lhsInt (s + 1)‖ ≤ 243 * 3 ^ (2 * s.re) := by
  refine (norm_integral_le_of_norm_le_const (C := 243 * 3 ^ (2 * s.re))
    (ae_of_all _ fun z ↦ ?_)).trans (by simp)
  rw [norm_mul, norm_ofReal_cpow_two_mul_add_one hs (norm_nonneg _), norm_mono_lin, norm_mul,
    Complex.norm_real, norm_pow, norm_norm]
  have h1 := Real.rpow_le_rpow (norm_nonneg _) (norm_lin_one_le z)
    (show 0 ≤ 2 * s.re + 2 by positivity)
  have h3 : (3 : ℝ) ^ (2 * s.re + 2) = 9 * 3 ^ (2 * s.re) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    ring
  rw [h3] at h1
  have h2 : ‖lin 1 z‖ ^ 2 * ‖lin 1 z‖ ≤ 27 := by
    rw [← pow_succ]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lin_one_le z) 3).trans (by norm_num)
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

/-- The bound for the integral on the right side of (6.4) at `p = 2 s + 6`. -/
private theorem norm_rhsInt_add_one_le {s : ℂ} (hs : 0 < s.re) :
    ‖rhsInt (s + 1)‖ ≤ 3 * 3 ^ (2 * s.re) := by
  refine (norm_integral_le_of_norm_le_const (C := 3 * 3 ^ (2 * s.re))
    (ae_norm_le_one_pi.mono fun w h ↦ ?_)).trans (by simp)
  have h0 := norm_nonneg (w 0 + w 1 + w 2)
  have h3 : ‖w 0 + w 1 + w 2‖ ≤ 3 := norm_add₃_le.trans (by linarith [h 0, h 1, h 2])
  obtain ⟨hW, hW3⟩ := weight_bounds (norm_nonneg _) (h 2)
  rw [norm_mul, norm_ofReal_cpow_two_mul_add_one hs h0, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg h0 _) hW), ← mul_assoc]
  have h4 : ‖w 0 + w 1 + w 2‖ ^ (2 * s.re + 2) * ‖w 0 + w 1 + w 2‖ ^ (-2 : ℝ) ≤
      3 ^ (2 * s.re) := by
    rcases h0.eq_or_lt with h' | h'
    · rw [← h', Real.zero_rpow (by positivity), zero_mul]
      positivity
    · rw [← Real.rpow_add h', add_neg_cancel_right]
      exact Real.rpow_le_rpow h0 h3 (by positivity)
  exact (mul_le_mul h4 hW3 hW (by positivity)).trans_eq (by ring)

/-- The bound for the polynomial factor on the right side of (6.4) at `p = 2 s + 6`. -/
private theorem norm_poly64_add_one_le (s : ℂ) :
    ‖(s + 1 + 2) * (s + 1 + 1) * (s + 1) / 6 * ((s + 1 + 1) * (s + 1))‖ ≤
      243 / 6 * (1 + ‖s‖) ^ 5 := by
  have hk (k : ℕ) (hk : k ≤ 2) : ‖s + 1 + k‖ ≤ 3 * (1 + ‖s‖) := by
    have h1 := norm_add_le (s + 1) (k : ℂ)
    have h2 := norm_add_le s 1
    rw [Complex.norm_natCast] at h1
    rw [norm_one] at h2
    have h3 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith [norm_nonneg s]
  have a := hk 2 le_rfl
  have b := hk 1 one_le_two
  have c := hk 0 zero_le_two
  push_cast at a b c
  rw [add_zero] at c
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat]
  calc ‖s + 1 + 2‖ * ‖s + 1 + 1‖ * ‖s + 1‖ / 6 * (‖s + 1 + 1‖ * ‖s + 1‖)
      ≤ 3 * (1 + ‖s‖) * (3 * (1 + ‖s‖)) * (3 * (1 + ‖s‖)) / 6 *
        (3 * (1 + ‖s‖) * (3 * (1 + ‖s‖))) := by gcongr
    _ = 243 / 6 * (1 + ‖s‖) ^ 5 := by ring

/-- Bounds for the two sides of (6.4) at `p = 2 s + 6`, `Re s > 0`. -/
private theorem norm_diff64_add_one_le {s : ℂ} (hs : 0 < s.re) :
    ‖diff64 (s + 1)‖ ≤ 400 * Real.exp (Real.log 9 * s.re) * (1 + ‖s‖) ^ 5 := by
  have h9 : Real.exp (Real.log 9 * s.re) = 3 ^ (2 * s.re) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 ^ (2 : ℝ))]
    norm_num
  have h5 : 1 ≤ (1 + ‖s‖) ^ 5 := one_le_pow₀ (by linarith [norm_nonneg s])
  rw [h9, diff64]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  set E : ℝ := 3 ^ (2 * s.re) with hE
  have h6 := mul_le_mul (norm_poly64_add_one_le s) (norm_rhsInt_add_one_le hs) (norm_nonneg _)
    (by positivity)
  have h7 : 243 * E ≤ 243 * E * (1 + ‖s‖) ^ 5 := le_mul_of_one_le_right (by positivity) h5
  have h8 : 0 ≤ E * (1 + ‖s‖) ^ 5 := by positivity
  rw [← hE] at h6
  linarith only [norm_lhsInt_add_one_le hs, hE, h6, h7, h8]

/-- The two sides of (6.4) agree in the whole half-plane. -/
private theorem diff64_eq_zero {s : ℂ} (hs : 0 < s.re) : diff64 s = 0 := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ diff64 {s | 0 < s.re} :=
    differentiableOn_lhsInt.sub
      (((by fun_prop : Differentiable ℂ fun s : ℂ ↦
        (s + 2) * (s + 1) * s / 6 * ((s + 1) * s))).differentiableOn.mul differentiableOn_rhsInt)
  have hzero : ∀ t : ℂ, 0 < t.re → diff64 (t + 1) = 0 := by
    refine eq_zero_of_natCast_eq_zero (A := Real.log 9) (C := 400) (k := 5)
      (f := fun t ↦ diff64 (t + 1)) ?_ (fun t ht ↦ norm_diff64_add_one_le ht) (n₀ := 1)
      fun n hn _ ↦ ?_
    · refine hd.comp (by fun_prop) fun t (ht : 0 < t.re) ↦ ?_
      change 0 < (t + 1).re
      rw [Complex.add_re, Complex.one_re]
      linarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, diff64_ofReal (p := 2 * (n + 3)) (by linarith) (by linarith) (by ring),
      eq_6_4_even n rfl, sub_self]
  have h2 : diff64 =ᶠ[𝓝 2] 0 := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with t (ht : 1 < t.re)
    have h := hzero (t - 1) (by simpa using ht)
    rwa [sub_add_cancel] at h
  exact (hd.analyticOnNhd hop).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) h2 hs

/-- The formula (6.4): for `p > 4`,
`Φ(p) = binom(p/2, 3) ((p-2)(p-4)/4) ∫_{𝔻³} |w₁ + w₂ + w₃|^{p-6} 3 (1 - |w₃|²)² dA₃(w)`. -/
theorem eq_6_4 {p : ℝ} (hp : 4 < p) :
    cubicCoeff p = ((p / 2 * (p / 2 - 1) * (p / 2 - 2) / 6 * ((p - 2) * (p - 4) / 4) *
      ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
        ∂Measure.pi fun _ ↦ areaD : ℝ) : ℂ) := by
  by_cases h6 : p = 6
  · exact eq_6_4_even 0 (by rw [h6]; norm_num)
  have hs : 0 < (p - 4) / 2 := by linarith
  have h := diff64_eq_zero (s := (((p - 4) / 2 : ℝ) : ℂ)) (by simpa using hs)
  rw [diff64_ofReal hs (fun h1 ↦ h6 (by linarith)) (p := p) (by ring)] at h
  exact sub_eq_zero.1 h

/-- The integral in (6.4) is positive. -/
private theorem integral_norm_sum_pos {p : ℝ} (hp : 4 < p) :
    0 < ∫ w : Fin 3 → ℂ, ‖w 0 + w 1 + w 2‖ ^ (p - 6) * (3 * (1 - ‖w 2‖ ^ 2) ^ 2)
      ∂Measure.pi fun _ ↦ areaD := by
  have hint := integrable_norm_sum_rpow (q := p - 6) (by linarith)
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w ↦ ?_) hint).2 ?_
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  set B : Set ℂ := Metric.ball (1 / 4) (1 / 8)
  have hBpos : 0 < areaD B := by
    have hsub : B ⊆ Metric.ball 0 1 := by
      refine Metric.ball_subset_ball' ?_
      norm_num
    rw [areaD, smul_apply, Measure.restrict_eq_self _ hsub, smul_eq_mul]
    refine ENNReal.mul_pos (by simp) ?_
    exact (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono (s := univ.pi fun _ : Fin 3 ↦ B) fun w hw ↦ ?_)
  · rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hBpos.ne')
  have hw' (i : Fin 3) : 1 / 8 < (w i).re ∧ ‖w i‖ < 1 / 2 := by
    have h := mem_ball_iff_norm.1 (hw i (mem_univ i))
    have h1 := (Complex.abs_re_le_norm (w i - 1 / 4)).trans_lt h
    rw [Complex.sub_re, abs_lt, show (1 / 4 : ℂ).re = 1 / 4 by norm_num] at h1
    refine ⟨by linarith [h1.1], ?_⟩
    have h2 := norm_le_norm_add_norm_sub (1 / 4 : ℂ) (w i)
    rw [norm_sub_rev] at h2
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h2
    linarith
  have hs : w 0 + w 1 + w 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith [(hw' 0).1, (hw' 1).1, (hw' 2).1]
  have h2 : 0 < 1 - ‖w 2‖ ^ 2 := by nlinarith [norm_nonneg (w 2), (hw' 2).2]
  have h3 : 0 < ‖w 0 + w 1 + w 2‖ ^ (p - 6) := Real.rpow_pos_of_pos (norm_pos_iff.2 hs) _
  exact (mul_pos h3 (by positivity)).ne'

/-- **Theorem 6.2.** The function `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point in `H²(𝕋³)` and
in `H⁴(𝕋³)`, but not in `H^p(𝕋³)` for any `4 < p ≤ ∞`. -/
theorem theorem_6_2 :
    IsHilbertPoint 2 cubic ∧ IsHilbertPoint 4 cubic ∧
      ∀ p : ℝ≥0∞, 4 < p → ¬ IsHilbertPoint p cubic := by
  refine ⟨isHilbertPoint_two_iff.2 ⟨memHardy_cubic _, cubic_ne_zero⟩, ?_, fun p hp h ↦ ?_⟩
  · have h4 : cubicCoeff 4 = 0 := by
      have e := eq_6_3 1
      rw [show (2 * ((1 : ℕ) + 1) : ℝ) = 4 by norm_num] at e
      rw [e]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β hβ ↦ ?_)
      have h1 := (Finset.mem_piAntidiag.1 hβ).1
      rw [Fin.sum_univ_three] at h1
      have h0 : (β 0 : ℂ) * β 1 = 0 := by
        rcases (show β 0 = 0 ∨ β 1 = 0 by omega) with h | h <;> simp [h]
      rw [h0, mul_zero, zero_div]
    have := (isHilbertPoint_cubic_iff (p := 4) (by norm_num)).2 h4
    rwa [ENNReal.ofReal_ofNat] at this
  rcases eq_or_ne p ∞ with rfl | hpt
  · obtain ⟨ε, -, hlt, h3⟩ := exists_eLpNorm_top_cubic_sub_lt
    set c : (Fin 3 →₀ ℤ) →₀ ℂ := Finsupp.single (Finsupp.single 2 3) (-(ε : ℂ)) with hc
    have han : IsAnalytic c := fun α hα ↦ by
      have h1 := Finsupp.support_single_subset (Finset.mem_coe.1 hα)
      rw [Finset.mem_singleton] at h1
      intro i
      rw [h1]
      fin_cases i <;> simp
    have horth : IsOrthogonal ∞ (trigPoly c) cubic := by
      refine ⟨fun _ ↦ ?_, fun h2 ↦ absurd h2 (by simp)⟩
      rw [pairing_trigPoly ((memHardy_cubic 1).memLp.integrable le_rfl), coeff_cubic, hc,
        Finsupp.sum_single_index (zero_mul _)]
      rw [cubicPoly_single_two, map_zero, mul_zero]
    have hle := h.norm_le _ (memHardy_trigPoly han ∞) horth
    have e : cubic + trigPoly c = fun z ↦ cubic z - ε * (z 2 : ℂ) ^ 3 := by
      funext z
      rw [Pi.add_apply, hc, trigPoly_single, mono_single, neg_mul, ← sub_eq_add_neg]
      rfl
    rw [e, h3] at hle
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  have hp4 : 4 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
    simpa using this
  rw [← ENNReal.ofReal_toReal hpt, isHilbertPoint_cubic_iff (by linarith), eq_6_4 hp4,
    Complex.ofReal_eq_zero] at h
  have hpos := integral_norm_sum_pos (p := p.toReal) hp4
  have h1 : 0 < p.toReal / 2 * (p.toReal / 2 - 1) * (p.toReal / 2 - 2) / 6 *
      ((p.toReal - 2) * (p.toReal - 4) / 4) := by
    have : 0 < p.toReal / 2 := by linarith
    have : 0 < p.toReal / 2 - 1 := by linarith
    have : 0 < p.toReal / 2 - 2 := by linarith
    have : 0 < p.toReal - 2 := by linarith
    have : 0 < p.toReal - 4 := by linarith
    positivity
  exact (mul_pos h1 hpos).ne' h

/-! ### Finiteness of the exceptional exponents -/

/-- `Φ(p)` as a holomorphic function of `s`, `p = 2 s + 1/2`. -/
private def phiInt (s : ℂ) : ℂ :=
  ∫ z : Fin 3 → Circle, (‖lin 1 z‖ : ℂ) ^ (2 * s) *
    (((‖lin 1 z‖ ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * lin 1 z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3))
      ∂haarT (Fin 3)

/-- `phiInt` is holomorphic in `Re s > 0`. -/
private theorem differentiableOn_phiInt : DifferentiableOn ℂ phiInt {s | 0 < s.re} := by
  have hn : Measurable fun z : Fin 3 → Circle ↦ ‖lin 1 z‖ :=
    (continuous_lin 1).norm.measurable
  have hm : Measurable fun z : Fin 3 → Circle ↦
      ((‖lin 1 z‖ ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * lin 1 z * z 0 * z 1 * conj ((z 2 : ℂ) ^ 3) := by
    have h1 := Complex.measurable_ofReal.comp (hn.pow_const (-(3 / 2) : ℝ))
    refine (((h1.mul (continuous_lin 1).measurable).mul ?_).mul ?_).mul ?_
    all_goals exact Continuous.measurable (by fun_prop)
  refine differentiableOn_integral_rpow (B := 3) hn.aestronglyMeasurable hm.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _) (ae_of_all _ norm_lin_one_le) fun ε hε ↦ ?_
  have hint : Integrable (fun z : Fin 3 → Circle ↦ ‖lin 1 z‖ ^ (-(1 / 2) : ℝ))
      (haarT (Fin 3)) := by
    simp only [lin_one_apply]
    exact integrable_norm_add_three_rpow_neg_half
  refine (hint.const_mul (3 ^ (2 * ε))).mono'
    ((Complex.measurable_ofReal.comp (hn.pow_const _)).mul hm).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have h0 := norm_nonneg (lin 1 z)
  rw [norm_mul, norm_mono_lin, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  refine mul_le_mul (Real.rpow_le_rpow h0 (norm_lin_one_le z) (by positivity)) ?_
    (mul_nonneg (Real.rpow_nonneg h0 _) h0) (by positivity)
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [← Real.rpow_add_one h.ne']
    exact le_of_eq (by norm_num)

/-- At the real points `phiInt s = Φ(2 s + 1/2)`. -/
private theorem phiInt_ofReal {s p : ℝ} (hp : p = 2 * s + 1 / 2) :
    phiInt s = cubicCoeff p := by
  rw [eq_6_2, phiInt]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h0 := norm_nonneg (lin 1 z)
  have e : ((‖lin 1 z‖ ^ (2 * s) : ℝ) : ℂ) * ((‖lin 1 z‖ ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) *
      lin 1 z = ((‖lin 1 z‖ ^ (p - 2) : ℝ) : ℂ) * lin 1 z := by
    rcases h0.eq_or_lt with h | h
    · rw [norm_eq_zero.1 h.symm, mul_zero, mul_zero]
    · rw [← Complex.ofReal_mul, ← Real.rpow_add h, hp]
      congr 3
      ring
  simp only [dualFun, ofReal_cpow_two_mul_ofReal h0, ← e]
  ring

/-- There are only finitely many `p < ∞` for which `φ(z) = z₁³ + z₂³ + z₁ z₂ z₃` is a Hilbert point
in `H^p(𝕋³)` (after Theorem 6.2). -/
theorem finite_setOf_isHilbertPoint_cubic :
    {p : ℝ | 1 ≤ p ∧ IsHilbertPoint (.ofReal p) cubic}.Finite := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have han := differentiableOn_phiInt.analyticOnNhd hop
  set Z : Set ℂ := Complex.ofReal '' Icc (1 / 4) (7 / 4) ∩ {s | phiInt s = 0}
  have h6 : phiInt ((11 / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [phiInt_ofReal (p := 6) (by norm_num), eq_6_4 (by norm_num),
      Ne, Complex.ofReal_eq_zero]
    refine mul_ne_zero (by norm_num) (integral_norm_sum_pos (by norm_num)).ne'
  have hfin : Z.Finite := by
    by_contra hinf
    have hsub : Complex.ofReal '' Icc (1 / 4) (7 / 4) ⊆ {s : ℂ | 0 < s.re} := by
      rintro _ ⟨x, hx, rfl⟩
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hx.1
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc.image Complex.continuous_ofReal) inter_subset_left
    have h := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected (hsub hx)
      ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun y hy ↦ hy.2)
    exact h6 (h (by norm_num : 0 < ((11 / 4 : ℝ) : ℂ).re))
  have hfin' : ((fun s : ℂ ↦ 2 * s.re + 1 / 2) '' Z).Finite := hfin.image _
  refine hfin'.subset fun p hp ↦ ?_
  obtain ⟨hp1, hp⟩ := hp
  have hp4 : p ≤ 4 := by
    by_contra hc
    rw [not_le] at hc
    refine theorem_6_2.2.2 (.ofReal p) ?_ hp
    rw [← ENNReal.ofReal_ofNat 4]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hc
  set x : ℝ := (p - 1 / 2) / 2 with hx
  refine ⟨x, ⟨⟨x, ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩, rfl⟩, ?_⟩, ?_⟩
  · change phiInt x = 0
    rw [phiInt_ofReal (p := p) (by rw [hx]; ring)]
    exact (isHilbertPoint_cubic_iff hp1).1 hp
  · simp only [Complex.ofReal_re, hx]
    ring

end HilbertPoints
