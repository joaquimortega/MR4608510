/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Basic

/-!
# Fourier coefficients for even exponents

The multinomial theorem and the Fourier coefficients of `φ^m conj(φ)^n` for `φ(z) = ∑ c_j z_j`,
used in the proofs of Theorems 1.2 and 6.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι]

/-- `∏ c_j^{α_j}` for a multi-index `α`. -/
@[expose] def multiPow (c : ι → ℂ) (α : ι → ℕ) : ℂ := ∏ j, c j ^ α j

/-- The multinomial theorem (3.4). -/
theorem lin_pow [DecidableEq ι] (c : ι → ℂ) (n : ℕ) (z : ι → Circle) :
    lin c z ^ n = ∑ α ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ α : ℂ) * multiPow c α * ∏ j, (z j : ℂ) ^ α j := by
  rw [lin, linForm, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [mul_pow, Finset.prod_mul_distrib, multiPow, mul_assoc]

/-- The frequency of the monomial `∏ z_j^{α_j}`. -/
private def monomialFreq (α : ι → ℕ) : ι →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (α j : ℤ)

/-- The monomial of the frequency `α` is `∏ z_j^{α_j}`. -/
private theorem mono_monomialFreq (α : ι → ℕ) (z : ι → Circle) :
    mono (monomialFreq α) z = ∏ j, (z j : ℂ) ^ α j := by
  rw [mono, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
  exact Finset.prod_congr rfl fun j _ ↦ zpow_natCast _ _

/-- The Fourier coefficients of `φ^m conj(φ)^n`, for `φ(z) = ∑ c_j z_j`. -/
theorem coeff_lin_pow_mul_conj_pow [DecidableEq ι] (c : ι → ℂ) (m n : ℕ) (κ : ι →₀ ℤ) :
    coeff (fun z ↦ lin c z ^ m * conj (lin c z) ^ n) κ =
      ∑ α ∈ Finset.piAntidiag Finset.univ m, ∑ β ∈ Finset.piAntidiag Finset.univ n,
        if ∀ j, (α j : ℤ) = β j + κ j then
          (Nat.multinomial Finset.univ α : ℂ) * Nat.multinomial Finset.univ β *
            (multiPow c α * conj (multiPow c β))
        else 0 := by
  set A : (ι → ℕ) → ℂ := fun α ↦ (Nat.multinomial Finset.univ α : ℂ) * multiPow c α with hA
  have hlin : ∀ (k : ℕ) (z : ι → Circle), lin c z ^ k =
      ∑ α ∈ Finset.piAntidiag Finset.univ k, A α * mono (monomialFreq α) z := fun k z ↦ by
    simp only [lin_pow, mono_monomialFreq, hA]
  have hexp : ∀ z : ι → Circle, lin c z ^ m * conj (lin c z) ^ n * conj (mono κ z) =
      ∑ α ∈ Finset.piAntidiag Finset.univ m, ∑ β ∈ Finset.piAntidiag Finset.univ n,
        (A α * conj (A β)) * mono (monomialFreq α - monomialFreq β - κ) z := fun z ↦ by
    rw [← map_pow, hlin, hlin, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mono_sub, mono_sub, map_mul]
    ring
  have hint : ∀ (a : ℂ) (γ : ι →₀ ℤ), Integrable (fun z ↦ a * mono γ z) (haarT ι) :=
    fun a γ ↦ integrable_of_continuous_haarT (continuous_const.mul (continuous_mono γ))
  rw [coeff]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  classical
  rw [integral_const_mul, integral_mono]
  have hiff : monomialFreq α - monomialFreq β - κ = 0 ↔ ∀ j, (α j : ℤ) = β j + κ j := by
    rw [sub_sub, sub_eq_zero, Finsupp.ext_iff]
    rfl
  simp only [hiff, mul_ite, mul_one, mul_zero]
  split
  · simp only [hA, map_mul, map_natCast]
    ring
  · rfl

/-- The `L²` norm of `φ^n`, for `φ(z) = ∑ c_j z_j`. -/
theorem integral_norm_lin_pow [DecidableEq ι] (c : ι → ℂ) (n : ℕ) :
    ∫ z, ‖lin c z‖ ^ (2 * n) ∂haarT ι = ∑ α ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ α : ℝ) ^ 2 * ∏ j, ‖c j‖ ^ (2 * α j) := by
  have h := coeff_lin_pow_mul_conj_pow c n n 0
  have hl : coeff (fun z ↦ lin c z ^ n * conj (lin c z) ^ n) 0 =
      ((∫ z, ‖lin c z‖ ^ (2 * n) ∂haarT ι : ℝ) : ℂ) := by
    rw [coeff, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [mono_zero, map_one, mul_one, ← mul_pow, Complex.mul_conj', ← pow_mul,
      Complex.ofReal_pow]
  rw [hl] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hiff : ∀ β : ι → ℕ, (∀ j, (α j : ℤ) = β j + (0 : ι →₀ ℤ) j) ↔ α = β := fun β ↦ by
    simp [funext_iff]
  simp only [hiff]
  rw [Finset.sum_ite_eq, ite_eq_left hα, Complex.mul_conj']
  have hm : ‖multiPow c α‖ ^ 2 = ∏ j, ‖c j‖ ^ (2 * α j) := by
    simp only [multiPow, norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul, mul_comm]
  rw [← Complex.ofReal_pow, hm]
  push_cast
  ring

/-- The even moments of `φ(z) = ∑ c_j z_j`: `‖φ‖_{2n}^{2n} ≤ n! ‖φ‖₂^{2n}`. -/
theorem integral_norm_lin_pow_le (c : ι → ℂ) (n : ℕ) :
    ∫ z, ‖lin c z‖ ^ (2 * n) ∂haarT ι ≤ n.factorial * norm2 c ^ (2 * n) := by
  classical
  have hsq : norm2 c ^ (2 * n) = ∑ α ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ α : ℝ) * ∏ j, ‖c j‖ ^ (2 * α j) := by
    rw [pow_mul, norm2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_pow_eq_sum_piAntidiag]
    simp only [← pow_mul]
  rw [integral_norm_lin_pow, hsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hle : Nat.multinomial Finset.univ α ≤ n.factorial := by
    rw [← (Finset.mem_piAntidiag.1 hα).1, ← Nat.multinomial_spec Finset.univ α]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  rw [sq, mul_assoc]
  gcongr

/-- `‖φ‖₂² = ∑ |c_j|²`. -/
theorem integral_norm_lin_sq (c : ι → ℂ) : ∫ z, ‖lin c z‖ ^ 2 ∂haarT ι = norm2 c ^ 2 := by
  classical
  have hint : ∀ (a : ℂ) (γ : ι →₀ ℤ), Integrable (fun z ↦ a * mono γ z) (haarT ι) :=
    fun a γ ↦ integrable_of_continuous_haarT (continuous_const.mul (continuous_mono γ))
  have hexp : ∀ z : ι → Circle, ((‖lin c z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (c i * conj (c j)) * mono (Finsupp.single i 1 - Finsupp.single j 1) z := by
    intro z
    rw [Complex.ofReal_pow, ← Complex.mul_conj', lin, linForm, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mono_sub, mono_single, mono_single, zpow_one, zpow_one, map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _, norm2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _, Finset.sum_eq_single i]
  · rw [integral_const_mul, integral_mono, ite_eq_left (sub_self _), mul_one, Complex.mul_conj',
      Complex.ofReal_pow]
  · intro j _ hj
    rw [integral_const_mul, integral_mono, ite_eq_right, mul_zero]
    rw [sub_eq_zero]
    exact fun h ↦ hj (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

/-- The `L²` norm of `φ_j(·, r)^n`: the terms of that of `φ^n`, multiplied by `r^{2β_j}`. -/
private theorem integral_norm_linAt_pow [DecidableEq ι] (c : ι → ℂ) (j : ι) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) : ∫ z, ‖linAt c j r z‖ ^ (2 * n) ∂haarT ι =
      ∑ β ∈ Finset.piAntidiag Finset.univ n, (Nat.multinomial Finset.univ β : ℝ) ^ 2 *
        (∏ i, ‖c i‖ ^ (2 * β i)) * r ^ (2 * β j) := by
  simp_rw [linAt_eq_lin]
  rw [integral_norm_lin_pow]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h : ∀ i, ‖Function.update c j (r * c j) i‖ = ‖c i‖ * (Pi.mulSingle j r : ι → ℝ) i := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Pi.mulSingle_eq_same, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr, mul_comm]
    · rw [Function.update_of_ne hij, Pi.mulSingle_eq_of_ne hij, mul_one]
  have hprod : ∏ i, (Pi.mulSingle j r : ι → ℝ) i ^ (2 * β i) = r ^ (2 * β j) := by
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by rw [Pi.mulSingle_eq_of_ne hij, one_pow])
      (by simp), Pi.mulSingle_eq_same]
  simp only [h, mul_pow, Finset.prod_mul_distrib, hprod, mul_assoc]

/-- The integral of Theorem 1.2 with the exponent `2n`, as a sum over the multi-indices. -/
private theorem radialMean_two_mul [DecidableEq ι] (c : ι → ℂ) (n : ℕ) (j : ι) :
    radialMean (2 * n) c j = ∑ β ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ β : ℝ) ^ 2 * (∏ i, ‖c i‖ ^ (2 * β i)) / (β j + 1) := by
  have h2 : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have h : radialMean (2 * n) c j = ∫ r in (0 : ℝ)..1, ∑ β ∈ Finset.piAntidiag Finset.univ n,
      (Nat.multinomial Finset.univ β : ℝ) ^ 2 * (∏ i, ‖c i‖ ^ (2 * β i)) *
        (2 * r ^ (2 * β j + 1)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    simp only [h2, Real.rpow_natCast]
    rw [integral_norm_linAt_pow c j n hr.1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [h, intervalIntegral.integral_finsetSum fun β _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp
  ring

/-- `(β_j + 1) binom(n + 1; β + e_j) = (n + 1) binom(n; β)` for `|β| = n`. -/
private theorem multinomial_add_single [DecidableEq ι] {n : ℕ} {β : ι → ℕ}
    (hβ : ∑ i, β i = n) (j : ι) :
    (β j + 1) * Nat.multinomial Finset.univ (β + Pi.single j 1) =
      (n + 1) * Nat.multinomial Finset.univ β := by
  have h1 := Nat.multinomial_spec Finset.univ (β + Pi.single j 1)
  have h2 := Nat.multinomial_spec Finset.univ β
  have hsum : ∑ i, (β + Pi.single j 1 : ι → ℕ) i = n + 1 := by
    simp [Finset.sum_add_distrib, hβ]
  have hprod : ∏ i, ((β + Pi.single j 1 : ι → ℕ) i).factorial =
      (β j + 1) * ∏ i, (β i).factorial := by
    have : ∀ i, ((β + Pi.single j 1 : ι → ℕ) i).factorial =
        (Pi.mulSingle j (β j + 1) : ι → ℕ) i * (β i).factorial := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp [Nat.factorial_succ]
      · simp [hij]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', Finset.mem_univ,
      ite_true]
  rw [hsum, hprod, Nat.factorial_succ] at h1
  rw [hβ] at h2
  refine Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦
    Nat.factorial_pos (β i)) ?_
  rw [← h2] at h1
  linear_combination h1

/-- `|w|^{2n} w = w^{n+1} conj(w)^n`. -/
theorem norm_pow_two_mul_mul_self (n : ℕ) (w : ℂ) :
    ((‖w‖ ^ (2 * n) : ℝ) : ℂ) * w = w ^ (n + 1) * conj w ^ n := by
  rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow]
  ring

omit [Fintype ι] in
/-- `|φ|^{2n} φ = φ^{n+1} conj(φ)^n`, that is, `|φ|^{p-2} φ` for `p = 2(n + 1)`. -/
theorem dualFun_two_mul_add_one (n : ℕ) (φ : (ι → Circle) → ℂ) (z : ι → Circle) :
    dualFun (2 * (n + 1)) φ z = φ z ^ (n + 1) * conj (φ z) ^ n := by
  rw [dualFun, show (2 * (n + 1) - 2 : ℝ) = (2 * n : ℕ) by push_cast; ring, Real.rpow_natCast,
    norm_pow_two_mul_mul_self]

/-- The formula (3.6) for `p = 2n + 2`: the coefficient of `z_j` in `|φ|^{2n} φ`, for
`φ(z) = ∑ c_j z_j`. -/
theorem eq_3_6 [DecidableEq ι] (c : ι → ℂ) (n : ℕ) (j : ι) :
    coeff (fun z ↦ (‖lin c z‖ ^ (2 * n) : ℝ) * lin c z) (Finsupp.single j 1) =
      (n + 1) * c j * radialMean (2 * n) c j := by
  have hf : (fun z : ι → Circle ↦ ((‖lin c z‖ ^ (2 * n) : ℝ) : ℂ) * lin c z) =
      fun z ↦ lin c z ^ (n + 1) * conj (lin c z) ^ n :=
    funext fun z ↦ norm_pow_two_mul_mul_self n (lin c z)
  rw [hf, coeff_lin_pow_mul_conj_pow, Finset.sum_comm, radialMean_two_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβn : ∑ i, β i = n := (Finset.mem_piAntidiag.1 hβ).1
  have hiff : ∀ α : ι → ℕ, (∀ i, (α i : ℤ) = β i + Finsupp.single j (1 : ℤ) i) ↔
      α = β + Pi.single j 1 := fun α ↦ by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp only [Finsupp.single_eq_same, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Finsupp.single_eq_of_ne hij, Pi.add_apply, Pi.single_eq_of_ne hij]
      omega
  have hmem : β + Pi.single j 1 ∈ Finset.piAntidiag Finset.univ (n + 1) := by
    simp [Finset.sum_add_distrib, hβn]
  simp only [hiff]
  rw [Finset.sum_ite_eq', ite_eq_left hmem]
  have hpow : multiPow c (β + Pi.single j 1) = c j * multiPow c β := by
    have : ∀ i, c i ^ (β + Pi.single j 1 : ι → ℕ) i =
        (Pi.mulSingle j (c j) : ι → ℂ) i * c i ^ β i := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp [pow_succ']
      · simp [hij]
    simp only [multiPow, this, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle',
      Finset.mem_univ, ite_true]
  have hm : multiPow c β * conj (multiPow c β) = ((∏ i, ‖c i‖ ^ (2 * β i) : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    congr 1
    simp only [multiPow, norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul, mul_comm]
  have hmult : (Nat.multinomial Finset.univ (β + Pi.single j 1) : ℂ) =
      (n + 1) * Nat.multinomial Finset.univ β / (β j + 1) := by
    rw [eq_div_iff (Nat.cast_add_one_ne_zero _), mul_comm]
    exact_mod_cast multinomial_add_single hβn j
  rw [hpow, hmult, mul_assoc (c j), hm]
  push_cast
  ring

end HilbertPoints
