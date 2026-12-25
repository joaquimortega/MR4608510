/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.LinearHilbert
public import HilbertPoints.Circles
import HilbertPoints.Critical

/-!
# Dynamics of the nonlinear projection operators

Section 4: assertions (i)–(iv), Theorem 4.2, the case of two variables, and Question 4.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Fintype ι] {p : ℝ}

private lemma rieszCoeff_ne_zero (hp : 1 ≤ p) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) :
    rieszCoeff p c j ≠ 0 := by
  classical
  rw [rieszCoeff_eq hp]
  have h1 := radialMean_pos (q := p - 2) (by linarith) hj
  have h2 : (p : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast (show p ≠ 0 by linarith)) two_ne_zero
  exact mul_ne_zero (mul_ne_zero h2 hj) (by exact_mod_cast h1.ne')

private lemma norm2_rieszCoeff_pos (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    0 < norm2 (rieszCoeff p c) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  exact norm2_pos (Function.ne_iff.2 ⟨j, rieszCoeff_ne_zero hp hj⟩)

private lemma norm_rieszCoeff [DecidableEq ι] (hp : 1 ≤ p) (c : ι → ℂ) (j : ι) :
    ‖rieszCoeff p c j‖ = p / 2 * ‖c j‖ * radialMean (p - 2) c j := by
  rcases eq_or_ne (c j) 0 with hj | hj
  · simp [rieszCoeff_eq_zero p hj, hj]
  have h1 := radialMean_pos (q := p - 2) (by linarith) hj
  rw [rieszCoeff_eq hp, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ p), Real.norm_of_nonneg h1.le,
    Complex.norm_two]

private lemma norm_step (p : ℝ) (c : ι → ℂ) (j : ι) :
    ‖step p c j‖ = ‖rieszCoeff p c j‖ / norm2 (rieszCoeff p c) := by
  have h : 0 ≤ norm2 (rieszCoeff p c) := Real.sqrt_nonneg _
  rw [step, norm_div, Complex.norm_real, Real.norm_of_nonneg h]

/-- `𝒫_p` maps the nonzero `1`-homogeneous polynomials into the unit sphere of `H²(𝕋^d)`. -/
theorem norm2_step
    (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) : norm2 (step p c) = 1 := by
  have h := norm2_rieszCoeff_pos hp hc
  have h1 : step p c = fun j ↦ ((norm2 (rieszCoeff p c))⁻¹ : ℂ) * rieszCoeff p c j := by
    funext j; rw [step, div_eq_inv_mul]
  rw [h1, norm2_const_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- The coefficients of `𝒫_p φ` are positive multiples of those of `φ`. -/
theorem exists_step_eq [DecidableEq ι] (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) :
    ∃ N : ℝ, 0 < N ∧ ∀ j, step p c j = (N * radialMean (p - 2) c j : ℝ) * c j := by
  have h := norm2_rieszCoeff_pos hp hc
  refine ⟨p / 2 / norm2 (rieszCoeff p c), div_pos (by linarith) h, fun j ↦ ?_⟩
  rw [step, rieszCoeff_eq hp]
  push_cast
  ring

/-- `φ` in the unit sphere of the `1`-homogeneous polynomials is a fixed point of `𝒫_p` if and only
if it is a Hilbert point in `H^p(𝕋^d)`. -/
theorem step_eq_self_iff (hp : 1 ≤ p) {c : ι → ℂ} (hc : norm2 c = 1) :
    step p c = c ↔ IsHilbertPoint (.ofReal p) (lin c) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [norm2] at hc
  have h := norm2_rieszCoeff_pos hp hc0
  rw [isHilbertPoint_lin_iff_rieszCoeff hp hc0]
  constructor
  · intro hs
    refine ⟨_, h, fun j ↦ ?_⟩
    have := congrFun hs j
    rw [step, div_eq_iff (by exact_mod_cast h.ne')] at this
    rw [this, mul_comm]
  · rintro ⟨l, hl, hr⟩
    have hr' : rieszCoeff p c = fun j ↦ (l : ℂ) * c j := funext hr
    have hn : norm2 (rieszCoeff p c) = l := by
      rw [hr', norm2_const_mul, hc, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_one]
    funext j
    rw [step, hn, hr j, mul_div_cancel_left₀ _ (by exact_mod_cast hl.ne')]

/-- `𝒫_p` is continuous at the nonzero `1`-homogeneous polynomials. -/
theorem continuousAt_step
    (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) : ContinuousAt (step p) c := by
  have h : ∀ j, ContinuousAt (fun x ↦ rieszCoeff p x j) c := continuousAt_rieszCoeff hp hc
  have hn : ContinuousAt (fun x ↦ norm2 (rieszCoeff p x)) c := by
    unfold norm2
    exact (tendsto_finsetSum _ fun j _ ↦ ((h j).norm.pow 2)).sqrt
  refine continuousAt_pi.2 fun j ↦ ?_
  exact (h j).div (Complex.continuous_ofReal.continuousAt.comp hn)
    (by exact_mod_cast (norm2_rieszCoeff_pos hp hc).ne')

/-- Assertion (i): if `c_j = 0`, then `c_j^{(n)} = 0` for every `n`. -/
theorem iterate_step_eq_zero (c : ι → ℂ) {j : ι} (hj : c j = 0) (n : ℕ) :
    (step p)^[n] c j = 0 := by
  induction n with
  | zero => exact hj
  | succ n ih => rw [Function.iterate_succ_apply', step, rieszCoeff_eq_zero p ih, zero_div]

/-- Assertion (ii): if `c_j ≠ 0`, then `c_j^{(n)}` is a positive multiple of `c_j` for every `n`. -/
theorem exists_iterate_step_eq
    (hp : 1 ≤ p) {c : ι → ℂ} {j : ι} (hj : c j ≠ 0) (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ (step p)^[n] c j = t * c j := by
  classical
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := ih
    have hd : (step p)^[n] c j ≠ 0 := he ▸ mul_ne_zero (by exact_mod_cast ht.ne') hj
    obtain ⟨N, hN, h⟩ := exists_step_eq hp (c := (step p)^[n] c) fun h ↦ hd (congrFun h j)
    have hI := radialMean_pos (q := p - 2) (by linarith) hd
    refine ⟨N * radialMean (p - 2) ((step p)^[n] c) j * t, mul_pos (mul_pos hN hI) ht, ?_⟩
    rw [Function.iterate_succ_apply', h j, he]
    push_cast
    ring

private lemma norm_step_eq_of_norm_eq (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c j‖ = ‖c k‖) :
    ‖step p c j‖ = ‖step p c k‖ := by
  classical
  rw [norm_step, norm_step, norm_rieszCoeff hp, norm_rieszCoeff hp,
    radialMean_eq_of_norm_eq h, h]

private lemma norm_step_lt_of_norm_lt (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c k‖ < ‖c j‖) :
    ‖step p c k‖ < ‖step p c j‖ := by
  classical
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h
  have h1 := mul_radialMean_lt hp h
  rw [norm_step, norm_step, norm_rieszCoeff hp, norm_rieszCoeff hp]
  refine div_lt_div_of_pos_right ?_ (norm2_rieszCoeff_pos hp hc)
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left h1 (by linarith)

/-- Assertion (iii): if `|c_j| = |c_k|`, then `|c_j^{(n)}| = |c_k^{(n)}|` for every `n`. -/
theorem norm_iterate_step_eq
    (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c j‖ = ‖c k‖) (n : ℕ) :
    ‖(step p)^[n] c j‖ = ‖(step p)^[n] c k‖ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact norm_step_eq_of_norm_eq hp ih

/-- Assertion (iv): if `|c_j| > |c_k|`, then `|c_j^{(n)}| > |c_k^{(n)}|` for every `n`. -/
theorem norm_iterate_step_lt
    (hp : 1 ≤ p) {c : ι → ℂ} {j k : ι} (h : ‖c k‖ < ‖c j‖) (n : ℕ) :
    ‖(step p)^[n] c k‖ < ‖(step p)^[n] c j‖ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact norm_step_lt_of_norm_lt hp ih

private lemma iterate_step_ne_zero (hp : 1 ≤ p) {c : ι → ℂ} (hc : c ≠ 0) (n : ℕ) :
    (step p)^[n] c ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  obtain ⟨t, ht, he⟩ := exists_iterate_step_eq hp hj n
  exact Function.ne_iff.2 ⟨j, he ▸ mul_ne_zero (by exact_mod_cast ht.ne') hj⟩

/-- The iterate is determined by its moduli and the arguments of the initial coefficients. -/
private lemma iterate_step_eq_norm_mul (hp : 1 ≤ p) (c : ι → ℂ) (j : ι) (n : ℕ) :
    (step p)^[n] c j = ‖(step p)^[n] c j‖ * (c j / ‖c j‖) := by
  rcases eq_or_ne (c j) 0 with hj | hj
  · simp [iterate_step_eq_zero c hj]
  obtain ⟨t, ht, he⟩ := exists_iterate_step_eq hp hj n
  have h : (‖c j‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hj).ne'
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  push_cast
  field_simp

/-- If the ratios `‖c_j^{(n)}‖ / ‖c_{j₀}^{(n)}‖` converge to `L_j`, then the iterates converge, and
the limit is a normalized Hilbert point. -/
private lemma tendsto_of_ratio (hp : 1 ≤ p) {c : ι → ℂ} {j₀ : ι} (h0 : c j₀ ≠ 0) {L : ι → ℝ}
    (hL : ∀ j, Tendsto (fun n ↦ ‖(step p)^[n] c j‖ / ‖(step p)^[n] c j₀‖) atTop (𝓝 (L j))) :
    ∃ y : ι → ℂ, (∀ j, y j = (L j / √(∑ i, L i ^ 2) : ℝ) * (c j / ‖c j‖)) ∧
      Tendsto (fun n ↦ (step p)^[n] c) atTop (𝓝 y) ∧ norm2 y = 1 ∧
      IsHilbertPoint (.ofReal p) (lin y) := by
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨j₀, h0⟩
  have hne : ∀ n, ‖(step p)^[n] c j₀‖ ≠ 0 := fun n ↦ by
    obtain ⟨t, ht, he⟩ := exists_iterate_step_eq hp h0 n
    rw [he]
    exact norm_ne_zero_iff.2 (mul_ne_zero (by exact_mod_cast ht.ne') h0)
  have hL0 : L j₀ = 1 :=
    tendsto_nhds_unique (hL j₀) (tendsto_const_nhds.congr fun n ↦ (div_self (hne n)).symm)
  have hS : 0 < ∑ i, L i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ _, by simp [hL0]⟩
  set ρ : ℕ → ι → ℝ := fun n j ↦ ‖(step p)^[n] c j‖ / ‖(step p)^[n] c j₀‖ with hρ
  have key : ∀ n j, ‖(step p)^[n + 1] c j‖ = ρ (n + 1) j / √(∑ i, ρ (n + 1) i ^ 2) := by
    intro n j
    have h1 : norm2 ((step p)^[n + 1] c) = 1 := by
      rw [Function.iterate_succ_apply']
      exact norm2_step hp (iterate_step_ne_zero hp hc n)
    have h2 : √(∑ i, ρ (n + 1) i ^ 2) = 1 / ‖(step p)^[n + 1] c j₀‖ := by
      simp only [hρ, div_pow, ← Finset.sum_div]
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← norm2, h1]
    rw [h2, hρ]
    have := hne (n + 1)
    field_simp
  set y : ι → ℂ := fun j ↦ (L j / √(∑ i, L i ^ 2) : ℝ) * (c j / ‖c j‖)
  have hlim : Tendsto (fun n ↦ (step p)^[n] c) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun j ↦ (tendsto_add_atTop_iff_nat 1).1 ?_
    have hsh : ∀ i, Tendsto (fun n ↦ ρ (n + 1) i) atTop (𝓝 (L i)) := fun i ↦
      (hL i).comp (tendsto_add_atTop_nat 1)
    have hsum := (tendsto_finsetSum Finset.univ fun i _ ↦ (hsh i).pow 2).sqrt
    have h3 := (hsh j).div hsum (Real.sqrt_pos.2 hS).ne'
    refine (((Complex.continuous_ofReal.tendsto _).comp h3).mul_const (c j / ‖c j‖)).congr
      fun n ↦ ?_
    rw [iterate_step_eq_norm_mul hp c j, key]
    rfl
  have hn : norm2 y = 1 := by
    have h1 : Continuous (norm2 : (ι → ℂ) → ℝ) := by
      unfold norm2
      fun_prop
    refine tendsto_nhds_unique ((h1.tendsto y).comp hlim) ?_
    refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [Function.comp_apply, Function.iterate_succ_apply',
      norm2_step hp (iterate_step_ne_zero hp hc n)]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hn
    simp [norm2] at hn
  have hfix : step p y = y :=
    isFixedPt_of_tendsto_iterate hlim (continuousAt_step hp hy0)
  exact ⟨y, fun _ ↦ rfl, hlim, hn, (step_eq_self_iff hp hn).1 hfix⟩

/-- The limit of the iterates for `2 < p < ∞` and an arbitrary `φ₀(z) = ∑ c_j z_j`, not zero (see
after (1.5)): the normalized Hilbert point whose nonzero coefficients are at the `j` with `c_j ≠ 0`,
with the arguments of the `c_j`. -/
theorem tendsto_iterate_step (hp : 2 < p) {c : ι → ℂ} (hc : c ≠ 0) :
    Tendsto (fun n ↦ (step p)^[n] c) atTop
      (𝓝 fun j ↦ (√(Nat.card {i // c i ≠ 0}))⁻¹ * (c j / ‖c j‖)) := by
  classical
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖c j‖)
    ⟨i, Finset.mem_univ i⟩
  have h0 : c j₀ ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hi).trans_le (hmax i (Finset.mem_univ i)))
  set ρ : ι → ℕ → ℝ := fun j n ↦ ‖(step p)^[n] c j‖ / ‖(step p)^[n] c j₀‖ with hρ
  have hpos : ∀ n, 0 < ‖(step p)^[n] c j₀‖ := fun n ↦ by
    obtain ⟨t, ht, he⟩ := exists_iterate_step_eq hp1 h0 n
    rw [he]
    exact norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast ht.ne') h0)
  have hle : ∀ j n, ‖(step p)^[n] c j‖ ≤ ‖(step p)^[n] c j₀‖ := fun j n ↦ by
    rcases (hmax j (Finset.mem_univ j)).lt_or_eq with h | h
    · exact (norm_iterate_step_lt hp1 h n).le
    · exact (norm_iterate_step_eq hp1 h n).le
  have hmono : ∀ j, Monotone (ρ j) := fun j ↦ by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [hρ, Function.iterate_succ_apply']
    have h1 := hpos (n + 1)
    have h2 := hpos n
    have hle' := hle j n
    rw [Function.iterate_succ_apply'] at h1
    generalize (step p)^[n] c = d at h1 h2 hle' ⊢
    rcases hle'.lt_or_eq with hlt | heq
    swap
    · rw [heq, norm_step_eq_of_norm_eq hp1 heq, div_self h1.ne', div_self h2.ne']
    rcases eq_or_ne (d j) 0 with hj | hj
    · simp only [hj, norm_zero, zero_div]
      positivity
    have hd0 : d j₀ ≠ 0 := norm_pos_iff.1 h2
    have hI := radialMean_lt hp hj hlt
    have hr := norm2_rieszCoeff_pos hp1 (c := d) fun h ↦ hd0 (congrFun h j₀)
    rw [div_le_div_iff₀ h2 h1, norm_step, norm_step, norm_rieszCoeff hp1, norm_rieszCoeff hp1,
      div_mul_eq_mul_div (p / 2 * ‖d j‖ * radialMean (p - 2) d j), ← mul_div_assoc ‖d j‖]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have := mul_le_mul_of_nonneg_left hI.le
      (show 0 ≤ p / 2 * ‖d j‖ * ‖d j₀‖ by
        have : (0 : ℝ) ≤ p / 2 := by linarith
        positivity)
    linarith
  have hbdd : ∀ j, BddAbove (range (ρ j)) := fun j ↦
    ⟨1, by rintro _ ⟨n, rfl⟩; exact div_le_one_of_le₀ (hle j n) (norm_nonneg _)⟩
  set L : ι → ℝ := fun j ↦ ⨆ n, ρ j n
  have hL : ∀ j, Tendsto (ρ j) atTop (𝓝 (L j)) := fun j ↦
    tendsto_atTop_ciSup (hmono j) (hbdd j)
  obtain ⟨y, hy, hlim, hn, hH⟩ := tendsto_of_ratio hp1 h0 hL
  have h2 : (2 : ℝ≥0∞) < .ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp
  have hsame := theorem_1_4 h2 hH
  have hyn : ∀ j, c j ≠ 0 → y j ≠ 0 := fun j hj ↦ by
    have hLj : 0 < L j := by
      refine lt_of_lt_of_le ?_ (le_ciSup (hbdd j) 0)
      exact div_pos (norm_pos_iff.2 hj) (norm_pos_iff.2 h0)
    have hS : 0 < ∑ i, L i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩
    have hj' : (‖c j‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hj).ne'
    rw [hy]
    exact mul_ne_zero (by exact_mod_cast (div_pos hLj (Real.sqrt_pos.2 hS)).ne')
      (div_ne_zero hj hj')
  have hny : ∀ j, ‖y j‖ = if c j ≠ 0 then ‖y j₀‖ else 0 := fun j ↦ by
    split_ifs with hj
    · exact hsame j j₀ (hyn j hj) (hyn j₀ h0)
    · rw [hy, not_not.1 hj]
      simp
  have hcard : (Nat.card {i // c i ≠ 0} : ℝ) * ‖y j₀‖ ^ 2 = 1 := by
    have h1 := sq_norm2 y
    rw [hn, one_pow] at h1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    conv_rhs => rw [h1]
    rw [Finset.sum_congr rfl fun j _ ↦ show ‖y j‖ ^ 2 = if c j ≠ 0 then ‖y j₀‖ ^ 2 else 0 by
      rw [hny j]; split_ifs <;> simp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hval : ‖y j₀‖ = (√(Nat.card {i // c i ≠ 0}))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg (y j₀)), eq_inv_of_mul_eq_one_right hcard]
  convert hlim using 2
  funext j
  rcases eq_or_ne (c j) 0 with hj | hj
  · rw [hy, hj]
    simp
  have h3 : y j = ‖y j‖ * (c j / ‖c j‖) := by
    have h4 := ((tendsto_pi_nhds.1 hlim j).norm.ofReal.mul_const (c j / ‖c j‖))
    exact tendsto_nhds_unique (tendsto_pi_nhds.1 hlim j)
      (h4.congr fun n ↦ (iterate_step_eq_norm_mul hp1 c j n).symm)
  rw [h3, hny j, ite_eq_left hj, hval]

/-- **Theorem 4.2.** Let `2 < p < ∞` and let `φ₀(z) = ∑ c_j z_j` be in the unit sphere of
`H²(𝕋^d)`, with `c_j ≠ 0` for all `j`. Then `𝒫_p^n φ₀(z) → d^{-1/2} ∑ (c_j / |c_j|) z_j`. -/
theorem theorem_4_2
    (hp : 2 < p) {c : ι → ℂ} (hc : norm2 c = 1) (h0 : ∀ j, c j ≠ 0) :
    Tendsto (fun n ↦ (step p)^[n] c) atTop
      (𝓝 fun j ↦ (√(Fintype.card ι))⁻¹ * (c j / ‖c j‖)) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [norm2] at hc
  have h := tendsto_iterate_step hp hc0
  rwa [Nat.card_congr (Equiv.subtypeUnivEquiv h0), Nat.card_eq_fintype_card] at h

/-- Comparison of the squares of the two moduli on the unit sphere of `ℂ²`. -/
private lemma sq_add_sq_of_norm2 {d : Fin 2 → ℂ} (h : norm2 d = 1) :
    ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 = 1 := by
  have := sq_norm2 d
  rw [h, one_pow, Fin.sum_univ_two] at this
  exact this.symm

/-- Two variables, `2 < p < ∞`: the largest coefficient decreases. -/
theorem norm_step_lt_two_variables (hp : 2 < p) {a b : ℂ} (hb : b ≠ 0) (h : ‖b‖ < ‖a‖)
    (h1 : norm2 ![a, b] = 1) : ‖step p ![a, b] 0‖ < ‖a‖ := by
  have hp1 : 1 ≤ p := by linarith
  set c : Fin 2 → ℂ := ![a, b]
  have h0 : c 0 = a := rfl
  have h1' : c 1 = b := rfl
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt h)
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨0, ha⟩
  have hI := radialMean_lt hp (c := c) (j := 0) (k := 1) hb h
  have hr := norm2_rieszCoeff_pos hp1 hc
  have key : ‖b‖ * ‖step p c 0‖ < ‖a‖ * ‖step p c 1‖ := by
    rw [norm_step, norm_step, norm_rieszCoeff hp1, norm_rieszCoeff hp1, h0, h1',
      ← mul_div_assoc ‖b‖, ← mul_div_assoc ‖a‖]
    refine div_lt_div_of_pos_right ?_ hr
    have := mul_lt_mul_of_pos_left hI (show 0 < p / 2 * ‖a‖ * ‖b‖ by
      have : (0 : ℝ) < p / 2 := by linarith
      have := norm_pos_iff.2 ha
      have := norm_pos_iff.2 hb
      positivity)
    linarith
  have s1 := sq_add_sq_of_norm2 h1
  have s2 := sq_add_sq_of_norm2 (norm2_step hp1 hc)
  rw [h0, h1'] at s1
  by_contra! hcon
  have : ‖b‖ < ‖step p c 1‖ := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (norm_nonneg a)
    have := mul_le_mul_of_nonneg_left hcon (norm_nonneg b)
    linarith
  have := pow_lt_pow_left₀ this (norm_nonneg b) two_ne_zero
  have := pow_le_pow_left₀ (norm_nonneg a) hcon 2
  linarith

/-- Lemma 3.3 for complex coefficients and any order of the two variables. -/
private lemma radialMean_lt_two_variables (hp : 1 ≤ p) (hp2 : p < 2) {c : Fin 2 → ℂ} {j k : Fin 2}
    (hk : c k ≠ 0) (h : ‖c k‖ < ‖c j‖) : radialMean (p - 2) c k < radialMean (p - 2) c j := by
  have main : ∀ d : Fin 2 → ℂ, d 1 ≠ 0 → ‖d 1‖ < ‖d 0‖ →
      radialMean (p - 2) d 1 < radialMean (p - 2) d 0 := fun d hd hlt ↦ by
    have he : ∀ i, ‖d i‖ = ‖![(‖d 0‖ : ℂ), (‖d 1‖ : ℂ)] i‖ := fun i ↦ by
      fin_cases i <;> simp
    rw [radialMean_congr he, radialMean_congr he]
    exact lemma_3_3 hp hp2 (norm_pos_iff.2 hd) hlt
  have hjk : j ≠ k := by
    rintro rfl
    exact lt_irrefl _ h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 := by omega
  · exact main c hk h
  · have := main (c ∘ Equiv.swap (0 : Fin 2) 1) (by simpa using hk) (by simpa using h)
    rwa [radialMean_comp_equiv, radialMean_comp_equiv, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at this

/-- For `p < 2` the ratio of the smaller modulus to the larger one decreases in a step. -/
private lemma norm_step_mul_lt_two_variables (hp : 1 ≤ p) (hp2 : p < 2) {c : Fin 2 → ℂ}
    {j k : Fin 2} (hk : c k ≠ 0) (h : ‖c k‖ < ‖c j‖) :
    ‖step p c k‖ * ‖c j‖ < ‖c k‖ * ‖step p c j‖ := by
  have hj : c j ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hI := radialMean_lt_two_variables hp hp2 hk h
  have hr := norm2_rieszCoeff_pos hp (c := c) fun h ↦ hk (congrFun h k)
  rw [norm_step, norm_step, norm_rieszCoeff hp, norm_rieszCoeff hp, ← mul_div_assoc ‖c k‖,
    div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ hr
  have := mul_lt_mul_of_pos_left hI (show 0 < p / 2 * ‖c j‖ * ‖c k‖ by
    have : (0 : ℝ) < p / 2 := by linarith
    have := norm_pos_iff.2 hj
    have := norm_pos_iff.2 hk
    positivity)
  linarith

/-- Two variables, `1 ≤ p < 2`: the largest coefficient increases. -/
theorem lt_norm_step_two_variables (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ} (hb : b ≠ 0)
    (h : ‖b‖ < ‖a‖) (h1 : norm2 ![a, b] = 1) : ‖a‖ < ‖step p ![a, b] 0‖ := by
  set c : Fin 2 → ℂ := ![a, b]
  have h0 : c 0 = a := rfl
  have h1' : c 1 = b := rfl
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt h)
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨0, ha⟩
  have key := norm_step_mul_lt_two_variables hp hp2 (c := c) (j := 0) (k := 1) hb h
  rw [h0, h1'] at key
  have s1 := sq_add_sq_of_norm2 h1
  have s2 := sq_add_sq_of_norm2 (norm2_step hp hc)
  rw [h0, h1'] at s1
  by_contra! hcon
  have : ‖step p c 1‖ < ‖b‖ := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right h' (norm_nonneg a)
    have := mul_le_mul_of_nonneg_left hcon (norm_nonneg b)
    linarith
  have := pow_lt_pow_left₀ this (norm_nonneg _) two_ne_zero
  have := pow_le_pow_left₀ (norm_nonneg _) hcon 2
  linarith

/-- Two variables, `1 ≤ p < 2`, `|a| = |b| = 1/√2`: `𝒫_p^n φ₀ = φ₀` for `φ₀(z) = a z₁ + b z₂`. (This
holds for every `p ≥ 1`.) -/
theorem iterate_step_two_variables_of_eq (hp : 1 ≤ p) {a b : ℂ} (h : ‖a‖ = ‖b‖)
    (h1 : norm2 ![a, b] = 1) (n : ℕ) : (step p)^[n] ![a, b] = ![a, b] := by
  have hs : SameModulus ![a, b] := fun i j _ _ ↦ by
    fin_cases i <;> fin_cases j <;> simp [h]
  have hc : (![a, b] : Fin 2 → ℂ) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp [norm2] at h1
  have hH := theorem_1_3 (p := .ofReal p) (ENNReal.one_le_ofReal.2 hp) hc hs
  exact Function.iterate_fixed ((step_eq_self_iff hp h1).2 hH) n

private lemma tendsto_iterate_step_fin_two (hp : 1 ≤ p) (hp2 : p < 2) {c : Fin 2 → ℂ}
    {j k : Fin 2} (hjk : j ≠ k) (h : ‖c k‖ < ‖c j‖) :
    Tendsto (fun n ↦ (step p)^[n] c) atTop (𝓝 (Pi.single j (c j / ‖c j‖))) := by
  have hj : c j ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  set ρ : Fin 2 → ℕ → ℝ := fun i n ↦ ‖(step p)^[n] c i‖ / ‖(step p)^[n] c j‖ with hρ
  have hpos : ∀ n, 0 < ‖(step p)^[n] c j‖ := fun n ↦ by
    obtain ⟨t, ht, he⟩ := exists_iterate_step_eq hp hj n
    rw [he]
    exact norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast ht.ne') hj)
  have hanti : Antitone (ρ k) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 := hpos (n + 1)
    have h2 := hpos n
    have hlt := norm_iterate_step_lt hp h n
    simp only [hρ, Function.iterate_succ_apply'] at h1 ⊢
    generalize (step p)^[n] c = d at h1 h2 hlt ⊢
    rcases eq_or_ne (d k) 0 with hk | hk
    · have : step p d k = 0 := by rw [step, rieszCoeff_eq_zero p hk, zero_div]
      simp [this, hk]
    rw [div_le_div_iff₀ h1 h2]
    exact (norm_step_mul_lt_two_variables hp hp2 hk hlt).le
  have hbdd : BddBelow (range (ρ k)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  set l : ℝ := ⨅ n, ρ k n with hl
  have hl0 : 0 ≤ l := le_ciInf fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hl1 : l < 1 :=
    (ciInf_le hbdd 0).trans_lt ((div_lt_one (norm_pos_iff.2 hj)).2 h)
  set L : Fin 2 → ℝ := Function.update (fun _ ↦ l) j 1
  have hLj : L j = 1 := Function.update_self ..
  have hLk : L k = l := Function.update_of_ne hjk.symm ..
  have hcases : ∀ i, i = j ∨ i = k := fun i ↦ by omega
  have hL : ∀ i, Tendsto (ρ i) atTop (𝓝 (L i)) := fun i ↦ by
    rcases hcases i with rfl | rfl
    · rw [hLj]
      exact tendsto_const_nhds.congr fun n ↦ (div_self (hpos n).ne').symm
    · rw [hLk]
      exact tendsto_atTop_ciInf hanti hbdd
  obtain ⟨y, hy, hlim, hn, hH⟩ := tendsto_of_ratio hp hj hL
  have hp2' : ENNReal.ofReal p ≠ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 hp2).ne
  have hsame := sameModulus_of_isHilbertPoint_two_variables (ENNReal.one_le_ofReal.2 hp) hp2' hH
  have hS : 0 < √(∑ i, L i ^ 2) := Real.sqrt_pos.2 <|
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, by simp [hLj]⟩
  have hunit : ∀ i, c i ≠ 0 → ‖c i / (‖c i‖ : ℂ)‖ = 1 := fun i hi ↦ by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hi)]
  have hny : ∀ i, c i ≠ 0 → ‖y i‖ = |L i| / √(∑ i, L i ^ 2) := fun i hi ↦ by
    rw [hy, norm_mul, hunit i hi, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hS]
  have hyk : y k = 0 := by
    by_contra hne
    have hck : c k ≠ 0 := fun h0 ↦ hne (by rw [hy, h0]; simp)
    have hyj : y j ≠ 0 := norm_pos_iff.1 (by
      rw [hny j hj, hLj, abs_one]
      positivity)
    have := hsame k j hne hyj
    rw [hny k hck, hny j hj, hLk, hLj, abs_one, abs_of_nonneg hl0] at this
    exact hl1.ne ((div_left_inj₀ hS.ne').1 this)
  have hsum : ∑ i, L i ^ 2 = L j ^ 2 + L k ^ 2 :=
    Fintype.sum_eq_add j k hjk fun i hi ↦
      absurd (hcases i) (not_or.2 ⟨hi.1, hi.2⟩)
  have hyj : y j = c j / ‖c j‖ := by
    have h1 : ‖y k‖ = 0 := by rw [hyk, norm_zero]
    have h2 := sq_norm2 y
    rw [hn, one_pow, Fintype.sum_eq_add j k hjk fun i hi ↦
      absurd (hcases i) (not_or.2 ⟨hi.1, hi.2⟩), h1, hny j hj, hLj, abs_one] at h2
    have h3 : 1 / √(∑ i, L i ^ 2) = 1 :=
      (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by simpa using h2.symm)
    rw [hy, hLj, h3, Complex.ofReal_one, one_mul]
  have : y = Pi.single j (c j / ‖c j‖) := by
    funext i
    rcases hcases i with rfl | rfl
    · rw [Pi.single_eq_same, hyj]
    · rw [Pi.single_eq_of_ne hjk.symm, hyk]
  exact this ▸ hlim

/-- Two variables, `1 ≤ p < 2`, `|a| > |b|`: `𝒫_p^n φ₀ → (a / |a|) z₁` for
`φ₀(z) = a z₁ + b z₂`. -/
theorem tendsto_iterate_step_two_variables_left (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ}
    (h : ‖b‖ < ‖a‖) :
    Tendsto (fun n ↦ (step p)^[n] ![a, b]) atTop (𝓝 ![a / ‖a‖, 0]) := by
  have h' := tendsto_iterate_step_fin_two hp hp2 (c := ![a, b]) (j := 0) (k := 1) zero_ne_one h
  convert h' using 2
  funext i
  fin_cases i <;> simp

/-- Two variables, `1 ≤ p < 2`, `|a| < |b|`: `𝒫_p^n φ₀ → (b / |b|) z₂` for
`φ₀(z) = a z₁ + b z₂`. -/
theorem tendsto_iterate_step_two_variables_right (hp : 1 ≤ p) (hp2 : p < 2) {a b : ℂ}
    (h : ‖a‖ < ‖b‖) :
    Tendsto (fun n ↦ (step p)^[n] ![a, b]) atTop (𝓝 ![0, b / ‖b‖]) := by
  have h' := tendsto_iterate_step_fin_two hp hp2 (c := ![a, b]) (j := 1) (k := 0) one_ne_zero h
  convert h' using 2
  funext i
  fin_cases i <;> simp

/-- **Question 4.1** (open; it is not used). For `1 ≤ p < 2` and `c₁ > c_j ≥ 0`, `j ≠ 1`, do the
iterates converge to `z₁`? -/
@[expose] def Question41 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ p → p < 2 → ∀ (c : Fin d → ℝ) (j₀ : Fin d), (∀ j, 0 ≤ c j) →
    (∀ j, j ≠ j₀ → c j < c j₀) → norm2 (fun j ↦ (c j : ℂ)) = 1 →
      Tendsto (fun n ↦ (step p)^[n] (fun j ↦ (c j : ℂ))) atTop (𝓝 (Pi.single j₀ (1 : ℂ)))

private lemma radialMean_const_mul [DecidableEq ι] (q : ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ι → ℂ)
    (j : ι) : radialMean q (fun i ↦ t * c i) j = t ^ q * radialMean q c j := by
  have h : ∀ (r : ℝ) (z : ι → Circle), ‖linAt (fun i ↦ (t : ℂ) * c i) j r z‖ ^ q =
      t ^ q * ‖linAt c j r z‖ ^ q := fun r z ↦ by
    have : linAt (fun i ↦ (t : ℂ) * c i) j r z = t * linAt c j r z := by
      simp only [linAt, linForm, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.mul_rpow ht (norm_nonneg _)]
  simp only [radialMean, h, integral_const_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- What a positive answer to Question 4.1 gives about Conjecture 3.1: a Hilbert point `∑ c_j z_j`
with only one coefficient of largest modulus is a multiple of a variable. (The conjecture is false,
see `not_conjecture31`; the counterexample has two coefficients of largest modulus.) -/
theorem eq_zero_of_question41 (hQ : Question41) {d : ℕ} (hp : 1 ≤ p) (hp2 : p < 2) {c : Fin d → ℂ}
    (h : IsHilbertPoint (.ofReal p) (lin c)) {j₀ : Fin d} (hmax : ∀ j, j ≠ j₀ → ‖c j‖ < ‖c j₀‖)
    {j : Fin d} (hj : j ≠ j₀) : c j = 0 := by
  have hj0 : c j₀ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hmax j hj))
  have hc : c ≠ 0 := Function.ne_iff.2 ⟨j₀, hj0⟩
  have hN := norm2_pos hc
  set t : ℝ := (norm2 c)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hN
  set r : Fin d → ℝ := fun i ↦ t * ‖c i‖ with hr
  set r' : Fin d → ℂ := fun i ↦ (r i : ℂ) with hr'
  have hnorm : norm2 r' = 1 := by
    have : r' = fun i ↦ (t : ℂ) * (‖c i‖ : ℂ) := by
      funext i; simp [hr', hr]
    have h2 : norm2 (fun i ↦ (‖c i‖ : ℂ)) = norm2 c := by
      simp [norm2]
    rw [this, norm2_const_mul, h2, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht,
      inv_mul_cancel₀ hN.ne']
  have hr0 : r' ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp [norm2] at hnorm
  have hI : ∀ i, radialMean (p - 2) r' i = t ^ (p - 2) * radialMean (p - 2) c i := fun i ↦ by
    have h1 : radialMean (p - 2) r' i = radialMean (p - 2) (fun i ↦ (t : ℂ) * c i) i :=
      radialMean_congr (fun k ↦ by simp [hr', hr]) i
    rw [h1, radialMean_const_mul _ ht0.le]
  have hH : IsHilbertPoint (.ofReal p) (lin r') := by
    rw [isHilbertPoint_lin_iff hp hr0]
    intro i k hi hk
    have hne : ∀ i, r' i ≠ 0 → c i ≠ 0 := fun i hi h0 ↦ hi (by simp [hr', hr, h0])
    rw [hI, hI, (isHilbertPoint_lin_iff hp hc).1 h i k (hne i hi) (hne k hk)]
  have hfix : ∀ n, (step p)^[n] r' = r' := fun n ↦
    Function.iterate_fixed ((step_eq_self_iff hp hnorm).2 hH) n
  have hlim := hQ d p hp hp2 r j₀ (fun i ↦ mul_nonneg ht0.le (norm_nonneg _))
    (fun i hi ↦ mul_lt_mul_of_pos_left (hmax i hi) ht0) hnorm
  have heq : r' = Pi.single j₀ 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hfix n).symm) hlim
  have := congrFun heq j
  rw [Pi.single_eq_of_ne hj] at this
  simpa [hr', hr, ht0.ne', hN.ne'] using this

end HilbertPoints
