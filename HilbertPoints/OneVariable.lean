/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Duality

/-!
# Hilbert points in one variable

Theorem 1.1: on the circle, the Hilbert points are the multiples of the inner functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {p : ℝ≥0∞} {φ : (Fin 1 → Circle) → ℂ}

/-- A function of `L^∞` is bounded by its `L^∞` norm a.e. -/
private theorem ae_norm_le_toReal_eLpNorm_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f ∞ μ) : ∀ᵐ z ∂μ, ‖f z‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have h := hf.eLpNorm_ne_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with z hz
  simpa using ENNReal.toReal_mono h hz

/-- A bounded a.e. limit of functions of `H^∞` is in `H^∞`. -/
private theorem memHardy_top_of_tendsto_ae {F : ℕ → (Fin 1 → Circle) → ℂ}
    {G : (Fin 1 → Circle) → ℂ} {C : ℝ} (hF : ∀ N, MemHardy ∞ (F N))
    (hb : ∀ N, ∀ᵐ z ∂haarT (Fin 1), ‖F N z‖ ≤ C)
    (ht : ∀ᵐ z ∂haarT (Fin 1), Tendsto (fun N ↦ F N z) atTop (𝓝 (G z))) :
    MemHardy ∞ G := by
  have hGm : AEStronglyMeasurable G (haarT (Fin 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hF N).memLp.aestronglyMeasurable) ht
  have hGb : ∀ᵐ z ∂haarT (Fin 1), ‖G z‖ ≤ C := by
    filter_upwards [ht, ae_all_iff.2 hb] with z h1 h2
    exact le_of_tendsto' h1.norm h2
  refine ⟨memLp_top_of_bound hGm C hGb, fun α hα ↦ ?_⟩
  have hlim : Tendsto (fun N ↦ coeff (F N) α) atTop (𝓝 (coeff G α)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun N ↦ ?_)
      (integrable_const C) (fun N ↦ ?_) ?_
    · exact (hF N).memLp.aestronglyMeasurable.mul
        (Complex.continuous_conj.comp (continuous_mono α)).aestronglyMeasurable
    · filter_upwards [hb N] with z hz
      rw [norm_mul, RCLike.norm_conj, norm_mono, mul_one]
      exact hz
    · filter_upwards [ht] with z hz
      exact hz.mul_const _
  have h0 : (fun N ↦ coeff (F N) α) = fun _ ↦ 0 := funext fun N ↦ (hF N).coeff_eq_zero α hα
  rw [h0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The product of two functions of `H^∞` is in `H^∞`. -/
private theorem memHardy_top_mul {f g : (Fin 1 → Circle) → ℂ} (hf : MemHardy ∞ f)
    (hg : MemHardy ∞ g) : MemHardy ∞ fun z ↦ f z * g z := by
  have hg1 : MemHardy 1 g := hg.mono_exponent le_top
  obtain ⟨c, hc, h⟩ := hg1.exists_tendsto
  have hinf := (h ∞ le_top hg.memLp).1
  have h1 := (h 1 le_rfl hg1.memLp).2 ENNReal.one_ne_top
  have h2 : TendstoInMeasure (haarT (Fin 1)) (fun N ↦ trigPoly (c N)) atTop g := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    simpa only [eLpNorm_sub_comm] using h1
  obtain ⟨ns, -, hae⟩ := h2.exists_seq_tendsto_ae
  set Cf : ℝ := (eLpNorm f ∞ (haarT (Fin 1))).toReal
  set Cg : ℝ := (eLpNorm g ∞ (haarT (Fin 1))).toReal
  have hfb : ∀ᵐ z ∂haarT (Fin 1), ‖f z‖ ≤ Cf := ae_norm_le_toReal_eLpNorm_top hf.memLp
  have hgb : ∀ N, ∀ᵐ z ∂haarT (Fin 1), ‖trigPoly (c N) z‖ ≤ Cg := fun N ↦ by
    have : MemLp (trigPoly (c N)) ∞ (haarT (Fin 1)) := (memHardy_trigPoly (hc N) ∞).memLp
    filter_upwards [ae_norm_le_toReal_eLpNorm_top this] with z hz
    exact hz.trans (ENNReal.toReal_mono hg.memLp.eLpNorm_ne_top (hinf N))
  refine memHardy_top_of_tendsto_ae (F := fun N z ↦ f z * trigPoly (c (ns N)) z)
    (C := Cf * Cg) (fun N ↦ hf.mul_trigPoly le_top (hc _)) (fun N ↦ ?_) ?_
  · filter_upwards [hfb, hgb (ns N)] with z h3 h4
    rw [norm_mul]
    exact mul_le_mul h3 h4 (norm_nonneg _) ENNReal.toReal_nonneg
  · filter_upwards [hae] with z hz
    exact hz.const_mul _

/-- The exponential of an analytic polynomial is in `H^∞`. -/
private theorem memHardy_top_exp_trigPoly {c : (Fin 1 →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c) (a : ℂ) :
    MemHardy ∞ fun z ↦ Complex.exp (a * trigPoly c z) := by
  have hpow : ∀ k : ℕ, MemHardy ∞ fun z ↦ trigPoly c z ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 : IsAnalytic (ι := Fin 1) (Finsupp.single 0 1) := by
        intro α hα
        rw [Finset.mem_coe, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hα
        subst hα
        exact fun _ ↦ le_rfl
      have := memHardy_trigPoly h1 ∞
      simpa [funext (trigPoly_single (0 : Fin 1 →₀ ℤ) 1), mono_zero] using this
    | succ k ih => simpa only [pow_succ] using ih.mul_trigPoly le_top hc
  have hS : ∀ n : ℕ, MemHardy ∞ fun z ↦
      ∑ k ∈ Finset.range n, (a * trigPoly c z) ^ k / (k.factorial : ℂ) := by
    intro n
    induction n with
    | zero =>
      have := (hpow 0).const_mul 0
      simpa using this
    | succ n ih =>
      have := ih.add le_top ((hpow n).const_mul (a ^ n / (n.factorial : ℂ)))
      convert this using 2 with z
      rw [Finset.sum_range_succ, mul_pow, Pi.add_apply]
      ring
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_trigPoly c)).isBounded.exists_norm_le
  refine memHardy_top_of_tendsto_ae (C := Real.exp (‖a‖ * B)) hS (fun n ↦ ?_) ?_
  · refine ae_of_all _ fun z ↦ ?_
    have h1 : ‖a * trigPoly c z‖ ≤ ‖a‖ * B := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _ ⟨z, rfl⟩) (norm_nonneg _)
    refine le_trans (le_trans (norm_sum_le _ _) ?_) (Real.exp_le_exp.2 h1)
    simp only [norm_div, norm_pow, RCLike.norm_natCast]
    exact Real.sum_le_exp_of_nonneg (norm_nonneg _) n
  · refine ae_of_all _ fun z ↦ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a * trigPoly c z)).tendsto_sum_nat

/-- The Fourier coefficients of the complex conjugate. -/
private theorem coeff_conj (f : (Fin 1 → Circle) → ℂ) (α : Fin 1 →₀ ℤ) :
    coeff (fun z ↦ conj (f z)) α = conj (coeff f (-α)) := by
  rw [coeff, coeff, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [mono_neg]

/-- On the circle every frequency is analytic or anti-analytic. -/
private theorem mem_cone_or_neg_mem_cone (α : Fin 1 →₀ ℤ) :
    α ∈ cone (Fin 1) ∨ -α ∈ cone (Fin 1) := by
  rcases le_total 0 (α 0) with h | h
  · refine Or.inl fun i ↦ ?_
    rwa [Subsingleton.elim i 0]
  · refine Or.inr fun i ↦ ?_
    rw [Subsingleton.elim i 0, Finsupp.neg_apply]
    omega

/-- The coefficients of `2 χ - V̂(0)`, where `χ = P V`. -/
private theorem coeff_two_mul_sub_const {V χ : (Fin 1 → Circle) → ℂ} (hχ : MemHardy 2 χ)
    (hPV : IsRieszProj V χ) (α : Fin 1 →₀ ℤ) :
    coeff (fun z ↦ 2 * χ z - coeff V 0) α =
      2 * (cone (Fin 1)).indicator (coeff V) α - if α = 0 then coeff V 0 else 0 := by
  have hconst : coeff (fun _ : Fin 1 → Circle ↦ coeff V 0) α =
      if α = 0 then coeff V 0 else 0 := by
    rw [coeff]
    simp only [← mono_neg]
    rw [integral_const_mul, integral_mono]
    simp only [neg_eq_zero, mul_ite, mul_one, mul_zero]
  have h2 : Integrable (fun z ↦ 2 * χ z) (haarT (Fin 1)) :=
    (hχ.memLp.integrable one_le_two).const_mul 2
  have h3 := congrFun (coeff_sub h2 (integrable_const (coeff V 0))) α
  rw [show (fun z ↦ 2 * χ z - coeff V 0) = (fun z ↦ 2 * χ z) - fun _ ↦ coeff V 0 from rfl, h3,
    Pi.sub_apply, hconst, ← hPV.coeff_eq]
  congr 1
  simp only [coeff, mul_assoc]
  exact integral_const_mul _ _

/-- If `V ∈ L²` is real, `χ = P V` and `h₀ = 2 χ - V̂(0)`, then `h₀ + conj h₀ = 2 V` a.e. -/
private theorem two_mul_sub_const_add_conj {V χ : (Fin 1 → Circle) → ℂ}
    (hV : MemLp V 2 (haarT (Fin 1))) (hVr : ∀ z, conj (V z) = V z) (hχ : MemHardy 2 χ)
    (hPV : IsRieszProj V χ) :
    (fun z ↦ (2 * χ z - coeff V 0) + conj (2 * χ z - coeff V 0)) =ᵐ[haarT (Fin 1)]
      fun z ↦ 2 * V z := by
  classical
  set h0 : (Fin 1 → Circle) → ℂ := fun z ↦ 2 * χ z - coeff V 0
  have h0L : MemLp h0 2 (haarT (Fin 1)) := (hχ.memLp.const_mul 2).sub (memLp_const _)
  have hcoeff : ∀ α, coeff h0 α =
      2 * (cone (Fin 1)).indicator (coeff V) α - if α = 0 then coeff V 0 else 0 :=
    coeff_two_mul_sub_const hχ hPV
  have hreal : ∀ α, conj (coeff V (-α)) = coeff V α := fun α ↦ by
    have := coeff_conj V α
    simp only [hVr] at this
    exact this.symm
  have h0cone : (0 : Fin 1 →₀ ℤ) ∈ cone (Fin 1) := fun _ ↦ le_rfl
  have hneg : ∀ α : Fin 1 →₀ ℤ, α ∈ cone (Fin 1) → α ≠ 0 → -α ∉ cone (Fin 1) := by
    intro α h1 h2 h3
    refine h2 (Finsupp.ext fun i ↦ ?_)
    have a := h1 i
    have b := h3 i
    rw [Finsupp.neg_apply] at b
    rw [Finsupp.zero_apply]
    omega
  have h0I := h0L.integrable one_le_two
  have h0c : MemLp (fun z ↦ conj (h0 z)) 2 (haarT (Fin 1)) := h0L.star
  have h0cI := h0c.integrable one_le_two
  have hVI := hV.integrable one_le_two
  refine ae_eq_of_coeff_eq (h0I.add h0cI) (hVI.const_mul 2) (funext fun α ↦ ?_)
  have hadd : coeff (fun z ↦ h0 z + conj (h0 z)) α =
      coeff h0 α + conj (coeff h0 (-α)) := by
    rw [← coeff_conj h0]
    simp only [coeff, add_mul]
    exact integral_add (integrable_mul_conj_mono h0I α) (integrable_mul_conj_mono h0cI α)
  have h2 : coeff (fun z ↦ 2 * V z) α = 2 * coeff V α := by
    simp only [coeff, mul_assoc]
    exact integral_const_mul _ _
  rw [hadd, h2, hcoeff, hcoeff]
  rcases eq_or_ne α 0 with rfl | hα
  · rw [neg_zero, Set.indicator_of_mem h0cone, ite_eq_left rfl]
    have h4 := hreal 0
    rw [neg_zero] at h4
    rw [map_sub, map_mul, map_ofNat, h4]
    ring
  have hα' : -α ≠ 0 := neg_ne_zero.2 hα
  rw [ite_eq_right hα, ite_eq_right hα', sub_zero, sub_zero]
  rcases mem_cone_or_neg_mem_cone α with h1 | h1
  · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (hneg α h1 hα), mul_zero, map_zero,
      add_zero]
  · have h3 : α ∉ cone (Fin 1) := by simpa using hneg (-α) h1 hα'
    rw [Set.indicator_of_notMem h3, Set.indicator_of_mem h1, mul_zero, zero_add, map_mul,
      map_ofNat, hreal]

/-- A bounded real function is the real part of a function of `H²`. -/
private theorem exists_memHardy_two_re_eq {v : (Fin 1 → Circle) → ℝ} {K : ℝ}
    (hv : AEStronglyMeasurable v (haarT (Fin 1))) (hK : ∀ z, |v z| ≤ K) :
    ∃ h : (Fin 1 → Circle) → ℂ, MemHardy 2 h ∧ ∀ z, (h z).re = v z := by
  classical
  set V : (Fin 1 → Circle) → ℂ := fun z ↦ (v z : ℂ)
  have hV : MemLp V 2 (haarT (Fin 1)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hv) K
      (ae_of_all _ fun z ↦ ?_)
    simpa [V] using hK z
  obtain ⟨χ, hχ, hPV⟩ := exists_isRieszProj hV
  set h0 : (Fin 1 → Circle) → ℂ := fun z ↦ 2 * χ z - coeff V 0
  have h0L : MemLp h0 2 (haarT (Fin 1)) := (hχ.memLp.const_mul 2).sub (memLp_const _)
  have hre : ∀ᵐ z ∂haarT (Fin 1), (h0 z).re = v z := by
    filter_upwards [two_mul_sub_const_add_conj hV (fun z ↦ Complex.conj_ofReal _) hχ hPV]
      with z hz
    have h1 : (h0 z + conj (h0 z)).re = (2 * V z).re := congrArg Complex.re hz
    have h2 : (2 * V z).re = 2 * v z := by simp [V]
    rw [Complex.add_re, Complex.conj_re] at h1
    linarith
  set h : (Fin 1 → Circle) → ℂ := fun z ↦ (v z : ℂ) + (h0 z).im * Complex.I
  have hh0 : h0 =ᵐ[haarT (Fin 1)] h := by
    filter_upwards [hre] with z hz
    simp only [h, ← hz, Complex.re_add_im]
  have hh2 : MemHardy 2 h := by
    refine MemHardy.congr_ae ⟨h0L, fun α hα ↦ ?_⟩ hh0
    have h1 : α ≠ 0 := fun e ↦ hα (e ▸ fun _ ↦ le_rfl)
    rw [coeff_two_mul_sub_const hχ hPV, Set.indicator_of_notMem hα, ite_eq_right h1, mul_zero,
      sub_zero]
  exact ⟨h, hh2, fun z ↦ by simp [h]⟩

/-- If `h ∈ H²` has a bounded real part, then `exp (η h)` is in `H^∞` for real `η`. -/
private theorem memHardy_top_exp {h : (Fin 1 → Circle) → ℂ} {K : ℝ} (hh2 : MemHardy 2 h)
    (hreh : ∀ z, |(h z).re| ≤ K) (η : ℝ) : MemHardy ∞ fun z ↦ Complex.exp (η * h z) := by
  have hhI : Integrable h (haarT (Fin 1)) := hh2.memLp.integrable one_le_two
  obtain ⟨ν, c, hν, hav, hc, -, hlim⟩ := exists_average_tendsto hhI
  have hcA : ∀ N, IsAnalytic (c N) := fun N α hα ↦ by
    by_contra h1
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc, hh2.coeff_eq_zero α h1, mul_zero] at hα
    exact hα rfl
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hreh 1)
  have hbd : ∀ N, ∀ᵐ z ∂haarT (Fin 1), |(trigPoly (c N) z).re| ≤ K := fun N ↦ by
    have := hν N
    filter_upwards [hav N] with z hz
    rw [← hz, average]
    by_cases hi : Integrable (fun ζ ↦ h (ζ * z)) (ν N)
    · have h1 : (∫ ζ, h (ζ * z) ∂ν N).re = ∫ ζ, (h (ζ * z)).re ∂ν N :=
        (integral_re (𝕜 := ℂ) hi).symm
      rw [h1, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun ζ ↦ ?_)).trans
        (by simp)
      exact hreh _
    · rw [integral_undef hi]
      simpa using hK0
  have htm : TendstoInMeasure (haarT (Fin 1)) (fun N ↦ trigPoly (c N)) atTop h := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have := (hlim 2 one_le_two hh2.memLp).2 (by norm_num)
    simpa only [eLpNorm_sub_comm] using this
  obtain ⟨ns, -, hae⟩ := htm.exists_seq_tendsto_ae
  refine memHardy_top_of_tendsto_ae
    (F := fun N z ↦ Complex.exp (η * trigPoly (c (ns N)) z))
    (C := Real.exp (|η| * K)) (fun N ↦ memHardy_top_exp_trigPoly (hcA _) _) (fun N ↦ ?_) ?_
  · filter_upwards [hbd (ns N)] with z hz
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · filter_upwards [hae] with z hz
    exact (hz.const_mul _).cexp

/-- `‖e^w - 1‖ ≤ e ‖w‖` if `Re w ≤ 1`. -/
private theorem norm_exp_sub_one_le_of_re_le_one {w : ℂ} (hw : w.re ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ Real.exp 1 * ‖w‖ := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.exp)
    (s := {c : ℂ | c.re ≤ 1}) (C := Real.exp 1) (x := 0) (y := w)
    (fun _ _ ↦ Complex.differentiableAt_exp) (fun x hx ↦ by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_exp.2 hx) (convex_halfSpace_re_le 1) (by simp) hw
  simpa using this

/-- A function of `H^p(𝕋)` of constant modulus is a multiple of an inner function. -/
private theorem exists_isInner_of_norm_eq (hφ : MemHardy p φ) {C : ℝ} (hC : 0 < C)
    (h : ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ = C) :
    ∃ C : ℂ, C ≠ 0 ∧ ∃ I, IsInner I ∧ φ =ᵐ[haarT (Fin 1)] fun z ↦ C * I z := by
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have h1 : ∀ᵐ z ∂haarT (Fin 1), ‖(C : ℂ)⁻¹ * φ z‖ = 1 := by
    filter_upwards [h] with z hz
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hC.le, hz, inv_mul_cancel₀ hC.ne']
  refine ⟨C, hC', fun z ↦ (C : ℂ)⁻¹ * φ z, ⟨⟨?_, fun α hα ↦ ?_⟩, h1⟩, ?_⟩
  · exact memLp_top_of_bound (hφ.memLp.aestronglyMeasurable.const_mul _) 1
      (h1.mono fun z hz ↦ hz.le)
  · exact (hφ.const_mul _).coeff_eq_zero α hα
  · refine ae_of_all _ fun z ↦ ?_
    simp [hC']

/-- Every bounded real function `v` on the circle is the real part of a function `h` of `H²` such
that `exp (η h)` is in `H^∞` for real `η`. -/
theorem exists_memHardy_exp {v : (Fin 1 → Circle) → ℝ} {K : ℝ}
    (hv : AEStronglyMeasurable v (haarT (Fin 1))) (hK : ∀ z, |v z| ≤ K) :
    ∃ h : (Fin 1 → Circle) → ℂ, MemHardy 2 h ∧ (∀ᵐ z ∂haarT (Fin 1), (h z).re = v z) ∧
      ∀ η : ℝ, MemHardy ∞ fun z ↦ Complex.exp (η * h z) := by
  obtain ⟨h, hh, hre⟩ := exists_memHardy_two_re_eq hv hK
  exact ⟨h, hh, ae_of_all _ hre, memHardy_top_exp hh fun z ↦ (hre z).symm ▸ hK z⟩

/-- If `P(|φ|^{p-2} φ) = l φ`, then `|φ|^p` and `l |φ|²` have the same Fourier coefficients at the
frequencies `-α`, `α ∈ ℕ₀`. -/
private theorem coeff_neg_norm_rpow_eq (hp : 1 ≤ p) (hpt : p ≠ ∞) (hH : IsHilbertPoint p φ)
    {l : ℝ} (hP : IsRieszProj (dualFun p.toReal φ) fun z ↦ l * φ z) {α : Fin 1 →₀ ℤ}
    (hα : α ∈ cone (Fin 1)) :
    coeff (fun z ↦ ((‖φ z‖ ^ p.toReal : ℝ) : ℂ)) (-α) =
      coeff (fun z ↦ ((l * ‖φ z‖ ^ 2 : ℝ) : ℂ)) (-α) := by
  have hφ := hH.memHardy
  have hne := (hφ.mono_exponent hp).ae_ne_zero hH.ne_zero
  have hφ2 := hH.memHardy_two hp
  have := ENNReal.HolderConjugate.conjExponent hp
  have han : IsAnalytic (ι := Fin 1) (Finsupp.single α 1) := by
    intro β hβ
    rw [Finset.mem_coe, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hβ
    exact hβ ▸ hα
  have h1 := hφ.mul_trigPoly hp han
  have h2 := hφ2.mul_trigPoly one_le_two han
  have h3 := hP.pairing_eq hpt (memLp_dualFun (q := ENNReal.conjExponent p) hpt hφ.memLp)
    (hφ2.memLp.const_mul (l : ℂ)) h1 h2
  have hm : ∀ z, conj (mono (-α) z) = mono α z := fun z ↦ by
    rw [mono_neg, Complex.conj_conj]
  calc coeff (fun z ↦ ((‖φ z‖ ^ p.toReal : ℝ) : ℂ)) (-α)
      = pairing (fun z ↦ φ z * trigPoly (Finsupp.single α 1) z) (dualFun p.toReal φ) := by
        refine integral_congr_ae ?_
        filter_upwards [hne] with z hz
        have hz' : 0 < ‖φ z‖ := norm_pos_iff.2 hz
        have : ‖φ z‖ ^ p.toReal = ‖φ z‖ ^ (p.toReal - 2) * ‖φ z‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hz']
          norm_num
        simp only [dualFun, hm, trigPoly_single, one_mul, map_mul, Complex.conj_ofReal, this]
        push_cast
        rw [← Complex.mul_conj']
        ring
    _ = pairing (fun z ↦ φ z * trigPoly (Finsupp.single α 1) z) (fun z ↦ (l : ℂ) * φ z) := h3
    _ = coeff (fun z ↦ ((l * ‖φ z‖ ^ 2 : ℝ) : ℂ)) (-α) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hm, trigPoly_single, one_mul, map_mul, Complex.conj_ofReal]
        push_cast
        rw [← Complex.mul_conj']
        ring

/-- If `P(|φ|^{p-2} φ) = l φ`, then `|φ|^p = l |φ|²` a.e. -/
private theorem norm_rpow_ae_eq (hp : 1 ≤ p) (hpt : p ≠ ∞) (hH : IsHilbertPoint p φ) {l : ℝ}
    (hP : IsRieszProj (dualFun p.toReal φ) fun z ↦ l * φ z) :
    ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ ^ p.toReal = l * ‖φ z‖ ^ 2 := by
  set A : (Fin 1 → Circle) → ℂ := fun z ↦ ((‖φ z‖ ^ p.toReal : ℝ) : ℂ)
  set B : (Fin 1 → Circle) → ℂ := fun z ↦ ((l * ‖φ z‖ ^ 2 : ℝ) : ℂ)
  have hAI : Integrable A (haarT (Fin 1)) :=
    (hH.memHardy.memLp.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hpt).ofReal
  have hBI : Integrable B (haarT (Fin 1)) := by
    have := ((hH.memHardy_two hp).memLp.integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).const_mul l
    refine this.ofReal.congr (ae_of_all _ fun z ↦ ?_)
    simp [B]
  have hreal : ∀ F : (Fin 1 → Circle) → ℂ, (∀ z, conj (F z) = F z) → ∀ α,
      coeff F (-α) = conj (coeff F α) := fun F hF α ↦ by
    have := coeff_conj F (-α)
    simpa only [hF, neg_neg] using this
  have hAB : A =ᵐ[haarT (Fin 1)] B := by
    refine ae_eq_of_coeff_eq hAI hBI (funext fun α ↦ ?_)
    rcases mem_cone_or_neg_mem_cone α with h | h
    · have := coeff_neg_norm_rpow_eq hp hpt hH hP h
      rw [hreal A fun z ↦ Complex.conj_ofReal _, hreal B fun z ↦ Complex.conj_ofReal _] at this
      exact (starRingEnd ℂ).injective this
    · simpa only [neg_neg] using coeff_neg_norm_rpow_eq hp hpt hH hP h
  filter_upwards [hAB] with z hz
  exact Complex.ofReal_injective hz

/-- The necessity in Theorem 1.1 for `p < ∞`: the modulus is constant. -/
private theorem exists_norm_eq_of_lt_top (hp : 1 ≤ p) (hpt : p ≠ ∞) (hp2 : p ≠ 2)
    (hH : IsHilbertPoint p φ) : ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ = C := by
  have hne := (hH.memHardy.mono_exponent hp).ae_ne_zero hH.ne_zero
  obtain ⟨l, hl, hP⟩ := (theorem_2_2_a hp hpt hH.memHardy hH.ne_zero).1 hH
  have hr2 : p.toReal ≠ 2 := fun h ↦ hp2 <| by
    rw [← ENNReal.ofReal_toReal hpt, h, ENNReal.ofReal_ofNat]
  refine ⟨l ^ (p.toReal - 2)⁻¹, Real.rpow_pos_of_pos hl _, ?_⟩
  filter_upwards [norm_rpow_ae_eq hp hpt hH hP, hne] with z h1 hz0
  have hz' : 0 < ‖φ z‖ := norm_pos_iff.2 hz0
  have h2 : ‖φ z‖ ^ (p.toReal - 2) = l := by
    rw [Real.rpow_sub hz', Real.rpow_two, h1, mul_div_cancel_right₀]
    exact pow_ne_zero _ hz'.ne'
  rw [← h2, Real.rpow_rpow_inv hz'.le (sub_ne_zero.2 hr2)]

/-- The integral inequality at a Hilbert point in `H^∞`. -/
private theorem re_pairing_le_of_isHilbertPoint_top (hH : IsHilbertPoint ∞ φ) {M : ℝ} (hM : 0 < M)
    (hMe : eLpNorm φ ∞ (haarT (Fin 1)) = ENNReal.ofReal M) {f : (Fin 1 → Circle) → ℂ}
    (hf : MemHardy ∞ f) (hfb : ∀ᵐ z ∂haarT (Fin 1), ‖f z‖ ≤ M) :
    (pairing f φ).re ≤ ∫ z, ‖φ z‖ ^ 2 ∂haarT (Fin 1) := by
  have hφ := hH.memHardy
  have hφ2 := hH.memHardy_two le_top
  have h := ((corollary_2_3 le_top hφ hH.ne_zero).1 hH).2.2 f hf (hf.mono_exponent le_top)
  set S : ℝ := ∫ z, ‖φ z‖ ^ 2 ∂haarT (Fin 1) with hS
  have hsq : Integrable (fun z ↦ ‖φ z‖ ^ 2) (haarT (Fin 1)) := by
    simpa using hφ2.memLp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hpp : pairing φ φ = (S : ℂ) := by
    rw [hS, pairing, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [Complex.mul_conj']
  have hS0 : 0 < S := by
    refine (integral_nonneg fun z ↦ sq_nonneg _).lt_of_ne fun h0 ↦ hH.ne_zero ?_
    have := (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hsq).1 h0.symm
    filter_upwards [this] with z hz
    simpa using hz
  have hfM : eLpNorm f ∞ (haarT (Fin 1)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hf.memLp.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hfb
  have h2 : ‖pairing f φ / pairing φ φ‖ₑ * ENNReal.ofReal M ≤ 1 * ENNReal.ofReal M := by
    rw [one_mul, ← hMe]
    refine le_trans (le_of_eq ?_) (h.trans (hfM.trans_eq hMe.symm))
    exact (eLpNorm_const_smul (pairing f φ / pairing φ φ) φ ∞ (haarT (Fin 1))).symm
  have h3 := (ENNReal.mul_le_mul_iff_left (by simpa using hM) ENNReal.ofReal_ne_top).1 h2
  have h4 := ENNReal.toReal_mono ENNReal.one_ne_top h3
  rw [toReal_eNorm, ENNReal.toReal_one, hpp, norm_div, Complex.norm_of_nonneg hS0.le,
    div_le_one hS0] at h4
  exact (Complex.re_le_norm _).trans h4

/-- `∫ w (e^{ηh} - 1)/η → ∫ w h` as `η → 0`, `0 < η ≤ 1`, if `w` is bounded and `Re h ≤ 1`. -/
private theorem tendsto_integral_mul_exp_sub_one_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w h : X → ℂ} {C : ℝ} (hh : Integrable h μ) (hw : AEStronglyMeasurable w μ)
    (hwC : ∀ᵐ z ∂μ, ‖w z‖ ≤ C) (hre : ∀ᵐ z ∂μ, (h z).re ≤ 1) {η : ℕ → ℝ} (hη0 : ∀ n, 0 < η n)
    (hη1 : ∀ n, η n ≤ 1) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, w z * ((η n : ℂ)⁻¹ * (Complex.exp (η n * h z) - 1)) ∂μ) atTop
      (𝓝 (∫ z, w z * h z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z ↦ C * (Real.exp 1 * ‖h z‖))
    (fun n ↦ hw.mul (((Complex.continuous_exp.comp_aestronglyMeasurable
      (hh.aestronglyMeasurable.const_mul _)).sub aestronglyMeasurable_const).const_mul _))
    ((hh.norm.const_mul _).const_mul _) (fun n ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · filter_upwards [hwC, hre] with z hz hz1
    have h1 := norm_exp_sub_one_le_of_re_le_one (w := η n * h z) (by
      rw [Complex.re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_left hz1 (hη0 n).le).trans (by simpa using hη1 n))
    rw [norm_mul (η n : ℂ), Complex.norm_of_nonneg (hη0 n).le] at h1
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg (hη0 n).le]
    refine mul_le_mul hz ?_ (by have := hη0 n; positivity) ((norm_nonneg _).trans hz)
    rw [inv_mul_le_iff₀ (hη0 n)]
    linarith
  · refine Tendsto.const_mul _ ?_
    have hd : HasDerivAt (fun t : ℂ ↦ Complex.exp (t * h z)) (h z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h z)).cexp
    have hη' : Tendsto (fun n ↦ (η n : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
        Complex.ofReal_ne_zero.2 (hη0 n).ne'⟩
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hη
    have := hd.tendsto_slope_zero.comp hη'
    simpa [Function.comp_def, smul_eq_mul] using this

/-- If `⟨φ exp (η h), φ⟩ ≤ ‖φ‖₂²` for `0 < η ≤ 1` and `Re h = v ∈ [0, 1]`, then
`∫ ‖φ‖² v ≤ 0`. -/
private theorem integral_norm_sq_mul_nonpos {M : ℝ} {v : (Fin 1 → Circle) → ℝ}
    {h : (Fin 1 → Circle) → ℂ} (hh : MemHardy 2 h)
    (hre : ∀ᵐ z ∂haarT (Fin 1), (h z).re = v z) (hv1 : ∀ z, v z ≤ 1)
    (hMb : ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ ≤ M)
    (hsq : Integrable (fun z ↦ ‖φ z‖ ^ 2) (haarT (Fin 1)))
    (hfI : ∀ η : ℝ, Integrable (fun z ↦ φ z * Complex.exp (η * h z) * conj (φ z))
      (haarT (Fin 1)))
    (hineq : ∀ η : ℝ, 0 < η → η ≤ 1 → (pairing (fun z ↦ φ z * Complex.exp (η * h z)) φ).re ≤
      ∫ z, ‖φ z‖ ^ 2 ∂haarT (Fin 1)) :
    ∫ z, ‖φ z‖ ^ 2 * v z ∂haarT (Fin 1) ≤ 0 := by
  have hhI : Integrable h (haarT (Fin 1)) := hh.memLp.integrable one_le_two
  set w : (Fin 1 → Circle) → ℂ := fun z ↦ ((‖φ z‖ ^ 2 : ℝ) : ℂ)
  have hwm : AEStronglyMeasurable w (haarT (Fin 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hsq.aestronglyMeasurable
  have hwC : ∀ᵐ z ∂haarT (Fin 1), ‖w z‖ ≤ M ^ 2 := by
    filter_upwards [hMb] with z hz
    rw [Complex.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  set η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hη
  have hη0 : ∀ n, 0 < η n := fun n ↦ by positivity
  have hη1 : ∀ n, η n ≤ 1 := fun n ↦ by
    rw [hη, div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsqC : Integrable (fun z ↦ ((‖φ z‖ ^ 2 : ℝ) : ℂ)) (haarT (Fin 1)) := hsq.ofReal
  have hlim := tendsto_integral_mul_exp_sub_one_div hhI hwm hwC
    (hre.mono fun z hz ↦ hz.trans_le (hv1 z)) hη0 hη1
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle : (∫ z, w z * h z ∂haarT (Fin 1)).re ≤ 0 := by
    refine le_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) fun n ↦ ?_
    have h2 : ∫ z, w z * ((η n : ℂ)⁻¹ * (Complex.exp (η n * h z) - 1)) ∂haarT (Fin 1) =
        (η n : ℂ)⁻¹ * (pairing (fun z ↦ φ z * Complex.exp (η n * h z)) φ
          - ((∫ z, ‖φ z‖ ^ 2 ∂haarT (Fin 1) : ℝ) : ℂ)) := by
      rw [pairing, ← integral_complex_ofReal, ← integral_sub (hfI (η n)) hsqC,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [w]
      push_cast
      rw [← Complex.mul_conj']
      ring
    rw [Function.comp_apply, h2, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.ofReal_re]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hη0 n).le)
      (sub_nonpos.2 (hineq (η n) (hη0 n) (hη1 n)))
  have hi : Integrable (fun z ↦ w z * h z) (haarT (Fin 1)) :=
    (hhI.norm.const_mul (M ^ 2)).mono' (hwm.mul hhI.aestronglyMeasurable)
      (hwC.mono fun z hz ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  have h3 : (∫ z, w z * h z ∂haarT (Fin 1)).re = ∫ z, ‖φ z‖ ^ 2 * v z ∂haarT (Fin 1) := by
    refine Eq.trans (integral_re (𝕜 := ℂ) hi).symm ?_
    refine integral_congr_ae (hre.mono fun z hz ↦ ?_)
    change (w z * h z).re = _
    rw [Complex.re_ofReal_mul, hz]
  exact h3 ▸ hle

/-- The necessity in Theorem 1.1 for `p = ∞`: the modulus is constant. -/
private theorem exists_norm_eq_of_top (hH : IsHilbertPoint ∞ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ = C := by
  have hφ := hH.memHardy
  have hne := (hφ.mono_exponent le_top).ae_ne_zero hH.ne_zero
  set M : ℝ := (eLpNorm φ ∞ (haarT (Fin 1))).toReal
  have hMb : ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ ≤ M := ae_norm_le_toReal_eLpNorm_top hφ.memLp
  have hMe : eLpNorm φ ∞ (haarT (Fin 1)) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hφ.memLp.eLpNorm_ne_top).symm
  have hM : 0 < M := by
    obtain ⟨z, h1, h2⟩ := (hne.and hMb).exists
    exact (norm_pos_iff.2 h1).trans_le h2
  set v : (Fin 1 → Circle) → ℝ := fun z ↦ max 0 (min 1 (Real.log (M / ‖φ z‖)))
  have hv01 : ∀ z, 0 ≤ v z ∧ v z ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hvm : AEStronglyMeasurable v (haarT (Fin 1)) := by
    have : AEMeasurable (fun z ↦ ‖φ z‖) (haarT (Fin 1)) :=
      hφ.memLp.aestronglyMeasurable.norm.aemeasurable
    exact (by fun_prop : AEMeasurable v (haarT (Fin 1))).aestronglyMeasurable
  obtain ⟨h, hh, hre, hexp⟩ := exists_memHardy_exp (K := 1) hvm fun z ↦ by
    rw [abs_of_nonneg (hv01 z).1]
    exact (hv01 z).2
  have hsq : Integrable (fun z ↦ ‖φ z‖ ^ 2) (haarT (Fin 1)) := by
    simpa using (hH.memHardy_two le_top).memLp.integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top
  have hfI : ∀ η : ℝ, Integrable (fun z ↦ φ z * Complex.exp (η * h z) * conj (φ z))
      (haarT (Fin 1)) := fun η ↦
    integrable_mul_conj (p := 2) (q := 2)
      ((memHardy_top_mul hφ (hexp η)).mono_exponent le_top).memLp
      (hH.memHardy_two le_top).memLp
  have h0 : ∫ z, ‖φ z‖ ^ 2 * v z ∂haarT (Fin 1) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hv01 z).1)
    refine integral_norm_sq_mul_nonpos hh hre (fun z ↦ (hv01 z).2) hMb hsq hfI fun η _ h1 ↦ ?_
    refine re_pairing_le_of_isHilbertPoint_top hH hM hMe (memHardy_top_mul hφ (hexp η)) ?_
    filter_upwards [hMb, hne, hre] with z hz hz0 hrez
    have hz' : 0 < ‖φ z‖ := norm_pos_iff.2 hz0
    have h2 : η * v z ≤ Real.log (M / ‖φ z‖) := by
      have h3 : 0 ≤ Real.log (M / ‖φ z‖) := Real.log_nonneg ((one_le_div hz').2 hz)
      exact (mul_le_of_le_one_left (hv01 z).1 h1).trans (max_le h3 (min_le_right _ _))
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hrez]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hz'.le).trans_eq ?_
    rw [Real.exp_log (div_pos hM hz'), mul_div_cancel₀ _ hz'.ne']
  have hi2 : Integrable (fun z ↦ ‖φ z‖ ^ 2 * v z) (haarT (Fin 1)) := by
    refine hsq.mono' (hsq.aestronglyMeasurable.mul hvm) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hv01 z).1)]
    exact mul_le_of_le_one_right (sq_nonneg _) (hv01 z).2
  have h4 := (integral_eq_zero_iff_of_nonneg
    (fun z ↦ mul_nonneg (sq_nonneg _) (hv01 z).1) hi2).1 h0
  refine ⟨M, hM, ?_⟩
  filter_upwards [h4, hMb, hne] with z hz hzM hz0
  have hz' : 0 < ‖φ z‖ := norm_pos_iff.2 hz0
  have hv0 : v z = 0 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz'.ne')
  refine le_antisymm hzM (le_of_not_gt fun hlt ↦ ?_)
  have hlog : 0 < Real.log (M / ‖φ z‖) := Real.log_pos ((one_lt_div hz').2 hlt)
  have : 0 < v z := lt_max_of_lt_right (lt_min one_pos hlog)
  exact this.ne' hv0

/-- **Theorem 1.1.** For `1 ≤ p ≤ ∞`, `p ≠ 2`, a function is a Hilbert point in `H^p(𝕋)` if and only
if it is a nonzero multiple of an inner function. -/
theorem theorem_1_1 (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    IsHilbertPoint p φ ↔ ∃ C : ℂ, C ≠ 0 ∧ ∃ I, IsInner I ∧ φ =ᵐ[haarT (Fin 1)] fun z ↦ C * I z := by
  constructor
  · intro hH
    have : ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂haarT (Fin 1), ‖φ z‖ = C := by
      rcases eq_or_ne p ∞ with rfl | hpt
      · exact exists_norm_eq_of_top hH
      · exact exists_norm_eq_of_lt_top hp hpt hp2 hH
    obtain ⟨C, hC, h⟩ := this
    exact exists_isInner_of_norm_eq hH.memHardy hC h
  · rintro ⟨C, hC, I, hI, h⟩
    exact (corollary_2_5 hI hC hp).congr_ae h.symm

end HilbertPoints
