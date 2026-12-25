/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Defs
import HilbertPoints.Duality
import AnalysisToolkit.CirclePolynomials.Basic

/-!
# A Hilbert point in `H⁴(𝕋³)`

Theorem 6.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

/-- The function `c₁ z₁³ + c₂ z₂³ + c₃ z₃³ + c₄ z₁ z₂ z₃` of Theorem 6.1. -/
@[expose] def fourMonomials (c : Fin 4 → ℂ) (z : Fin 3 → Circle) : ℂ :=
  c 0 * (z 0 : ℂ) ^ 3 + c 1 * (z 1 : ℂ) ^ 3 + c 2 * (z 2 : ℂ) ^ 3 + c 3 * (z 0 * z 1 * z 2)

/-- The exponents of the four monomials. -/
private def monomialExp : Fin 4 → Fin 3 → ℤ := ![![3,0,0],![0,3,0],![0,0,3],![1,1,1]]

/-- The exponents of the four monomials, as frequencies. -/
private def monomialFreq (i : Fin 4) : Fin 3 →₀ ℤ := Finsupp.equivFunOnFinite.symm (monomialExp i)

/-- The coefficients of `d₁ z₁³ + d₂ z₂³ + d₃ z₃³ + d₄ z₁ z₂ z₃`. -/
private def monomialPoly (d : Fin 4 → ℂ) : (Fin 3 →₀ ℤ) →₀ ℂ :=
  ∑ i, Finsupp.single (monomialFreq i) (d i)

/-- The monomial with the `i`-th frequency. -/
private theorem mono_monomialFreq (i : Fin 4) (z : Fin 3 → Circle) :
    mono (monomialFreq i) z = ∏ k, (z k : ℂ) ^ monomialExp i k := by
  rw [mono, Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _)]
  rfl

/-- `fourMonomials d` is a trigonometric polynomial. -/
private theorem fourMonomials_eq_trigPoly (d : Fin 4 → ℂ) :
    fourMonomials d = trigPoly (monomialPoly d) := by
  funext z
  rw [monomialPoly, trigPoly_sum]
  simp only [trigPoly_single, mono_monomialFreq, Fin.sum_univ_four, Fin.prod_univ_three,
    fourMonomials]
  simp only [monomialExp, Matrix.cons_val]
  simp only [zpow_ofNat]
  ring

/-- The four frequencies are distinct. -/
private theorem monomialFreq_injective : Function.Injective monomialFreq := by
  intro i j h
  have h' : monomialExp i = monomialExp j := Finsupp.equivFunOnFinite.symm.injective h
  clear h
  revert h'
  revert i j
  decide

/-- The Fourier coefficient at the `l`-th frequency is `d l`. -/
private theorem coeff_fourMonomials_monomialFreq (d : Fin 4 → ℂ) (l : Fin 4) :
    coeff (fourMonomials d) (monomialFreq l) = d l := by
  classical
  rw [fourMonomials_eq_trigPoly, coeff_trigPoly, monomialPoly, Finsupp.finsetSum_apply,
    Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    exact Finsupp.single_eq_of_ne' (monomialFreq_injective.ne hb)
  · simp

/-- `v_i + v_j - v_k`, with `i, j ≠ k`, has a negative component. -/
private theorem exists_monomialExp_neg : ∀ i j k : Fin 4, i ≠ k → j ≠ k →
    ∃ m, monomialExp i m + monomialExp j m - monomialExp k m < 0 := by
  decide

/-- `fourMonomials d` as a sum of the four monomials. -/
private theorem fourMonomials_eq_sum (d : Fin 4 → ℂ) (z : Fin 3 → Circle) :
    fourMonomials d z = ∑ i, d i * mono (monomialFreq i) z := by
  rw [fourMonomials_eq_trigPoly, monomialPoly, trigPoly_sum]
  simp only [trigPoly_single]

/-- `‖c‖₂²` as the sum of `c_k conj(c_k)`. -/
private theorem ofReal_sq_norm2 (c : Fin 4 → ℂ) :
    (norm2 c : ℂ) ^ 2 = ∑ k, c k * conj (c k) := by
  rw [← Complex.ofReal_pow, sq_norm2]
  push_cast
  simp only [Complex.mul_conj']

/-- `|φ|² φ` minus its claimed projection is `∑_k (φ - a_k)² conj(a_k)`, `a_k = c_k m_k`. -/
private theorem dualFun_four_sub_eq_sum (c : Fin 4 → ℂ) (z : Fin 3 → Circle) :
    dualFun 4 (fourMonomials c) z -
        fourMonomials (fun j ↦ c j * (2 * (norm2 c : ℂ) ^ 2 - (‖c j‖ : ℂ) ^ 2)) z =
      ∑ k, (fourMonomials c z - c k * mono (monomialFreq k) z) ^ 2 *
        conj (c k * mono (monomialFreq k) z) := by
  have h1 : dualFun 4 (fourMonomials c) z = fourMonomials c z ^ 2 * conj (fourMonomials c z) := by
    rw [dualFun, show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [← Complex.mul_conj']
    ring
  have h2 : ∀ k, c k * conj (c k) =
      (c k * mono (monomialFreq k) z) * conj (c k * mono (monomialFreq k) z) := fun k ↦ by
    have : mono (monomialFreq k) z * conj (mono (monomialFreq k) z) = 1 := by
      rw [Complex.mul_conj', norm_mono]; simp
    rw [map_mul]
    linear_combination -(c k * conj (c k)) * this
  have h3 : ∀ j, (‖c j‖ : ℂ) ^ 2 = c j * conj (c j) := fun j ↦ (Complex.mul_conj' _).symm
  rw [h1, fourMonomials_eq_sum, fourMonomials_eq_sum, ofReal_sq_norm2]
  simp only [h3, h2, Fin.sum_univ_four, map_add]
  ring

/-- The four frequencies are analytic. -/
private theorem monomialFreq_mem_cone (i : Fin 4) : monomialFreq i ∈ cone (Fin 3) := by
  intro k
  change 0 ≤ monomialExp i k
  revert i k
  decide

/-- The Fourier coefficients outside the cone vanish. -/
private theorem coeff_fourMonomials_of_notMem_cone (d : Fin 4 → ℂ) {α : Fin 3 →₀ ℤ}
    (hα : α ∉ cone (Fin 3)) :
    coeff (fourMonomials d) α = 0 := by
  classical
  rw [fourMonomials_eq_trigPoly, coeff_trigPoly, monomialPoly, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦
    Finsupp.single_eq_of_ne' fun h ↦ hα (h ▸ monomialFreq_mem_cone i)

/-- `fourMonomials d` is continuous. -/
private theorem continuous_fourMonomials (d : Fin 4 → ℂ) : Continuous (fourMonomials d) := by
  rw [fourMonomials_eq_trigPoly]
  exact continuous_trigPoly _

/-- `|φ|² φ` is continuous. -/
private theorem continuous_dualFun_fourMonomials (c : Fin 4 → ℂ) :
    Continuous (dualFun 4 (fourMonomials c)) :=
  (AnalysisToolkit.continuous_norm_rpow_sub_two_mul (by norm_num)).comp
    (continuous_fourMonomials c)

/-- The formula for `P(|φ|² φ)` in the proof of Theorem 6.1: the coefficient `c_j` is multiplied by
`2 ‖φ‖₂² - |c_j|²`. -/
theorem isRieszProj_fourMonomials (c : Fin 4 → ℂ) :
    IsRieszProj (dualFun 4 (fourMonomials c))
      (fourMonomials fun j ↦ c j * (2 * (norm2 c : ℂ) ^ 2 - (‖c j‖ : ℂ) ^ 2)) := by
  set d : Fin 4 → ℂ := fun j ↦ c j * (2 * (norm2 c : ℂ) ^ 2 - (‖c j‖ : ℂ) ^ 2) with hd
  have hψ := integrable_of_continuous_haarT (continuous_dualFun_fourMonomials c)
  have hχ := integrable_of_continuous_haarT (continuous_fourMonomials d)
  refine ⟨hψ, hχ, ?_⟩
  funext α
  by_cases hα : α ∈ cone (Fin 3)
  swap
  · rw [Set.indicator_of_notMem hα, coeff_fourMonomials_of_notMem_cone d hα]
  rw [Set.indicator_of_mem hα]
  symm
  rw [← sub_eq_zero, ← Pi.sub_apply, ← coeff_sub hψ hχ]
  have hkey : dualFun 4 (fourMonomials c) - fourMonomials d = fun z ↦
      ∑ k, ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        c i * c j * conj (c k) * mono (monomialFreq i + monomialFreq j - monomialFreq k) z := by
    funext z
    rw [Pi.sub_apply, hd, dualFun_four_sub_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show fourMonomials c z - c k * mono (monomialFreq k) z =
        ∑ i ∈ Finset.univ.erase k, c i * mono (monomialFreq i) z by
      rw [fourMonomials_eq_sum, Finset.sum_erase_eq_sub (Finset.mem_univ k)], sq,
      Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mono_sub, mono_add, map_mul]
    ring
  have hint : ∀ a : ℂ, ∀ β : Fin 3 →₀ ℤ,
      Integrable (fun z ↦ a * mono β z * conj (mono α z)) (haarT (Fin 3)) := fun a β ↦
    integrable_of_continuous_haarT
      (by have := continuous_mono β; have := continuous_mono α; fun_prop)
  have hzero : ∀ (a : ℂ) (β : Fin 3 →₀ ℤ), β ≠ α →
      ∫ z, a * mono β z * conj (mono α z) ∂haarT (Fin 3) = 0 := fun a β h ↦ by
    classical
    simp only [mul_assoc, ← mono_sub]
    rw [integral_const_mul, integral_mono, ite_eq_right (sub_ne_zero.2 h), mul_zero]
  rw [hkey, coeff]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint _ _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _]
  refine Finset.sum_eq_zero fun j hj ↦ hzero _ _ fun h ↦ ?_
  obtain ⟨m, hm⟩ := exists_monomialExp_neg i j k (Finset.ne_of_mem_erase hi)
    (Finset.ne_of_mem_erase hj)
  have h1 : monomialExp i m + monomialExp j m - monomialExp k m = α m := by
    rw [← h]
    rfl
  exact absurd (hα m) (by omega)

/-- **Theorem 6.1.** The function `φ(z) = c₁ z₁³ + c₂ z₂³ + c₃ z₃³ + c₄ z₁ z₂ z₃`, not zero, is a
Hilbert point in `H⁴(𝕋³)` if and only if its nonzero coefficients all have the same modulus. -/
theorem theorem_6_1 {c : Fin 4 → ℂ} (hc : c ≠ 0) :
    IsHilbertPoint 4 (fourMonomials c) ↔ SameModulus c := by
  have hHardy : MemHardy 4 (fourMonomials c) := by
    refine ⟨?_, fun α hα ↦ coeff_fourMonomials_of_notMem_cone c hα⟩
    exact memLp_of_continuous_haarT (continuous_fourMonomials c) _
  have h0 : ¬ fourMonomials c =ᵐ[haarT (Fin 3)] 0 := by
    intro h
    refine hc (funext fun l ↦ ?_)
    rw [← coeff_fourMonomials_monomialFreq c l, coeff_congr h]
    simp [coeff]
  have hiff := theorem_2_2_a (p := 4) (by norm_num) (by norm_num) hHardy h0
  rw [hiff, show (4 : ℝ≥0∞).toReal = 4 from ENNReal.toReal_ofNat 4]
  have hS : ∀ k, ‖c k‖ ^ 2 ≤ norm2 c ^ 2 := fun k ↦ by
    rw [sq_norm2]
    exact Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  have hmul : ∀ l : ℝ, (fun z ↦ (l : ℂ) * fourMonomials c z) =
      fourMonomials fun j ↦ (l : ℂ) * c j := fun l ↦ by
    funext z
    simp only [fourMonomials]
    ring
  constructor
  · rintro ⟨l, -, h⟩ i j hi hj
    have key : ∀ k, c k ≠ 0 → ‖c k‖ ^ 2 = 2 * norm2 c ^ 2 - l := fun k hk ↦ by
      have h1 := congrFun h.coeff_eq (monomialFreq k)
      have h2 := congrFun (isRieszProj_fourMonomials c).coeff_eq (monomialFreq k)
      rw [hmul, coeff_fourMonomials_monomialFreq,
        Set.indicator_of_mem (monomialFreq_mem_cone k)] at h1
      rw [coeff_fourMonomials_monomialFreq, Set.indicator_of_mem (monomialFreq_mem_cone k),
        ← h1, mul_comm (l : ℂ)] at h2
      have h3 := mul_left_cancel₀ hk h2
      norm_cast at h3
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((key i hi).trans (key j hj).symm)
  · intro h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    have hk' : 0 < ‖c k‖ := norm_pos_iff.2 hk
    refine ⟨2 * norm2 c ^ 2 - ‖c k‖ ^ 2, by nlinarith [hS k], ?_⟩
    have : (fun z ↦ ((2 * norm2 c ^ 2 - ‖c k‖ ^ 2 : ℝ) : ℂ) * fourMonomials c z) =
        fourMonomials fun j ↦ c j * (2 * (norm2 c : ℂ) ^ 2 - (‖c j‖ : ℂ) ^ 2) := by
      rw [hmul]
      congr 1
      funext j
      rcases eq_or_ne (c j) 0 with hj | hj
      · simp [hj]
      · rw [h j k hj hk]
        push_cast
        ring
    rw [this]
    exact isRieszProj_fourMonomials c

end HilbertPoints
