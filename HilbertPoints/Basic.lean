/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Torus.Average
public import HilbertPoints.Torus.Orthogonality

/-!
# Pairings, analytic polynomials and the Riesz projection

General facts for Section 2: the inner product `⟨f, g⟩` of functions of `L^p` and `L^q`,
approximation by analytic polynomials, and the Riesz projection.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p q : ℝ≥0∞} {f g φ ψ χ : (ι → Circle) → ℂ}

/-- `⟨f, g⟩` is the conjugate of `⟨g, f⟩`. -/
theorem pairing_swap (f g : (ι → Circle) → ℂ) : pairing f g = conj (pairing g f) := by
  rw [pairing, pairing, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

/-- The pairing is linear in the first function with respect to constants. -/
theorem pairing_const_mul_left (l : ℂ) (g h : (ι → Circle) → ℂ) :
    pairing (fun z ↦ l * g z) h = l * pairing g h := by
  simp only [pairing, mul_assoc, integral_const_mul]

/-- The pairing is antilinear in the second function with respect to constants. -/
theorem pairing_const_mul_right (l : ℂ) (g h : (ι → Circle) → ℂ) :
    pairing g (fun z ↦ l * h z) = conj l * pairing g h := by
  rw [pairing, pairing, ← integral_const_mul]
  congr 1
  funext z
  rw [map_mul]
  ring

/-- Analytic polynomials are in all the Hardy spaces. -/
theorem memHardy_trigPoly {c : (ι →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c) (p : ℝ≥0∞) :
    MemHardy p (trigPoly c) := by
  refine ⟨memLp_of_continuous_haarT (continuous_trigPoly c) p, fun α hα ↦ ?_⟩
  rw [coeff_trigPoly]
  exact Finsupp.notMem_support_iff.1 fun h ↦ hα (hc h)

/-- `H^q ⊆ H^p` for `p ≤ q`. -/
theorem MemHardy.mono_exponent (hf : MemHardy q f) (hpq : p ≤ q) : MemHardy p f :=
  ⟨hf.memLp.mono_exponent hpq, hf.coeff_eq_zero⟩

/-- `H^p` is closed under sums, `p ≥ 1`. -/
theorem MemHardy.add (hp : 1 ≤ p) (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (f + g) := by
  refine ⟨hf.memLp.add hg.memLp, fun α hα ↦ ?_⟩
  have h1 := integrable_mul_conj_mono (hf.memLp.integrable hp) α
  have h2 := integrable_mul_conj_mono (hg.memLp.integrable hp) α
  have : coeff (f + g) α = coeff f α + coeff g α := by
    simp only [coeff, Pi.add_apply, add_mul]
    exact integral_add h1 h2
  rw [this, hf.coeff_eq_zero α hα, hg.coeff_eq_zero α hα, add_zero]

/-- `H^p` is closed under multiplication by constants. -/
theorem MemHardy.const_mul (hf : MemHardy p f) (a : ℂ) : MemHardy p (fun z ↦ a * f z) := by
  refine ⟨hf.memLp.const_mul a, fun α hα ↦ ?_⟩
  have : coeff (fun z ↦ a * f z) α = a * coeff f α := by
    simp only [coeff, mul_assoc]
    exact integral_const_mul _ _
  rw [this, hf.coeff_eq_zero α hα, mul_zero]

/-- `H^p` is a class of functions modulo equality a.e. -/
theorem MemHardy.congr_ae (hf : MemHardy p f) (h : f =ᵐ[haarT ι] g) : MemHardy p g :=
  ⟨hf.memLp.ae_eq h, fun α hα ↦ by rw [← coeff_congr h]; exact hf.coeff_eq_zero α hα⟩

/-- The product of a function of `H^p` and an analytic polynomial is in `H^p`. -/
theorem MemHardy.mul_trigPoly (hp : 1 ≤ p) (hf : MemHardy p f) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : IsAnalytic c) : MemHardy p (fun z ↦ f z * trigPoly c z) := by
  have hg : MemLp (trigPoly c) ∞ (haarT ι) := (memHardy_trigPoly hc ∞).memLp
  refine ⟨hf.memLp.fun_mul hg, fun α hα ↦ ?_⟩
  have hint : ∀ β ∈ c.support,
      Integrable (fun z ↦ c β * (f z * conj (mono (α - β) z))) (haarT ι) := fun β _ ↦
    (integrable_mul_conj_mono (hf.memLp.integrable hp) _).const_mul _
  have hpt : ∀ z, f z * trigPoly c z * conj (mono α z) =
      ∑ β ∈ c.support, c β * (f z * conj (mono (α - β) z)) := by
    intro z
    simp only [trigPoly, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mono_sub, map_mul, Complex.conj_conj]
    ring
  rw [coeff]
  simp only [hpt]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hαβ : α - β ∉ cone ι := fun h ↦ hα fun i ↦ by
    have h1 := h i
    have h2 := hc hβ i
    rw [Finsupp.sub_apply] at h1
    omega
  rw [integral_const_mul]
  have h0 : coeff f (α - β) = 0 := hf.coeff_eq_zero _ hαβ
  rw [coeff] at h0
  rw [h0, mul_zero]

/-- `⟨∑ c_α z^α, φ⟩ = ∑ c_α conj(φ̂(α))`. -/
theorem pairing_trigPoly (hφ : Integrable φ (haarT ι)) (c : (ι →₀ ℤ) →₀ ℂ) :
    pairing (trigPoly c) φ = c.sum fun α a ↦ a * conj (coeff φ α) := by
  have hint : ∀ α ∈ c.support,
      Integrable (fun z ↦ c α * (mono α z * conj (φ z))) (haarT ι) := fun α _ ↦ by
    refine (Integrable.const_mul ?_ _)
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ).bdd_mul
      (c := 1) (continuous_mono α).aestronglyMeasurable ?_
    exact .of_forall fun z ↦ (norm_mono α z).le
  have hpt : ∀ z, trigPoly c z * conj (φ z) = ∑ α ∈ c.support, c α * (mono α z * conj (φ z)) := by
    intro z
    simp only [trigPoly, Finsupp.sum, Finset.sum_mul, mul_assoc]
  simp only [pairing, hpt]
  rw [integral_finsetSum _ hint, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, coeff, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

/-- The Riesz projection is self-adjoint: `⟨g, ψ⟩ = ⟨g, P ψ⟩` for an analytic polynomial `g`. -/
theorem IsRieszProj.pairing_trigPoly (h : IsRieszProj ψ χ) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : IsAnalytic c) : pairing (trigPoly c) ψ = pairing (trigPoly c) χ := by
  rw [HilbertPoints.pairing_trigPoly h.integrable, HilbertPoints.pairing_trigPoly h.integrable_proj]
  refine Finsupp.sum_congr fun α hα ↦ ?_
  rw [h.coeff_eq, indicator_of_mem (hc hα)]

/-- The Riesz projection of a function is determined almost everywhere. -/
theorem IsRieszProj.ae_eq {χ' : (ι → Circle) → ℂ} (h : IsRieszProj ψ χ) (h' : IsRieszProj ψ χ') :
    χ =ᵐ[haarT ι] χ' :=
  ae_eq_of_coeff_eq h.integrable_proj h'.integrable_proj (h.coeff_eq.trans h'.coeff_eq.symm)

/-- The Riesz projection of `L²` onto `H²`. -/
theorem exists_isRieszProj (hψ : MemLp ψ 2 (haarT ι)) :
    ∃ χ, MemHardy 2 χ ∧ IsRieszProj ψ χ := by
  obtain ⟨χ, hχ, hc, -⟩ := isContractiveLp_two (cone ι) ψ hψ
  refine ⟨χ, ⟨hχ, fun α hα ↦ ?_⟩, hψ.integrable one_le_two, hχ.integrable one_le_two, hc⟩
  rw [hc, indicator_of_notMem hα]

/-- Approximation by analytic polynomials, which do not depend on `p`. -/
theorem MemHardy.exists_tendsto (hf : MemHardy 1 f) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N, IsAnalytic (c N)) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
      (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
      (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  obtain ⟨c, h0, -, h⟩ := exists_trigPoly_tendsto (hf.memLp.integrable le_rfl)
  refine ⟨c, fun N α hα ↦ ?_, h⟩
  by_contra hcon
  exact Finsupp.mem_support_iff.1 hα (h0 N α (hf.coeff_eq_zero α hcon))

/-- The product of functions of `L^p` and `L^q`, `1/p + 1/q = 1`, is integrable. -/
theorem integrable_mul_conj [p.HolderConjugate q] (hf : MemLp f p (haarT ι))
    (hg : MemLp g q (haarT ι)) : Integrable (fun z ↦ f z * conj (g z)) (haarT ι) :=
  hf.integrable_mul hg.star

/-- Continuity of `f ↦ ⟨f, g⟩` in `L^p`, for `g ∈ L^q`. -/
theorem tendsto_pairing [p.HolderConjugate q] {F : ℕ → (ι → Circle) → ℂ}
    (hF : ∀ N, MemLp (F N) p (haarT ι))
    (h : Tendsto (fun N ↦ eLpNorm (f - F N) p (haarT ι)) atTop (𝓝 0))
    (hg : MemLp g q (haarT ι)) : Tendsto (fun N ↦ pairing (F N) g) atTop (𝓝 (pairing f g)) := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  obtain ⟨N, hN⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
  have hsub : MemLp (f - F N) p (haarT ι) := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hN
  have hf : MemLp f p (haarT ι) := by
    simpa using hsub.add (hF N)
  rw [tendsto_iff_edist_tendsto_0]
  have hle : ∀ N, edist (pairing (F N) g) (pairing f g) ≤
      eLpNorm (f - F N) p (haarT ι) * eLpNorm g q (haarT ι) := by
    intro N
    have h1 := integrable_mul_conj (hF N) hg
    have h2 := integrable_mul_conj hf hg
    rw [edist_comm, eDist_eq_eNorm_sub, pairing, pairing, ← integral_sub h2 h1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm := (hf.sub (hF N)).aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_eNorm
      (f := fun z ↦ f z * conj (g z) - F N z * conj (g z)) (h2.sub h1).aestronglyMeasurable]
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := 1)
      (μ := haarT ι) (fun a b : ℂ ↦ a * conj b) 1 (by fun_prop) hm hg.aestronglyMeasurable
      (.of_forall fun z ↦ by simp)
    simpa only [Pi.sub_apply, sub_mul, ENNReal.coe_one, one_mul] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) hle
  simpa using ENNReal.Tendsto.mul_const h (.inr hg.eLpNorm_lt_top.ne)

/-- If `ψ ∈ L^q`, `1/p + 1/q = 1`, and `P ψ ∈ L²`, then `⟨f, ψ⟩ = ⟨f, P ψ⟩` for `f ∈ H^p ∩ H²`. -/
theorem IsRieszProj.pairing_eq [p.HolderConjugate q] (hpt : p ≠ ∞) (h : IsRieszProj ψ χ)
    (hψ : MemLp ψ q (haarT ι)) (hχ : MemLp χ 2 (haarT ι)) (hf : MemHardy p f)
    (hf2 : MemHardy 2 f) : pairing f ψ = pairing f χ := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  obtain ⟨c, hc, ht⟩ := (hf.mono_exponent hp1).exists_tendsto
  have htp := (ht p hp1 hf.memLp).2 hpt
  have ht2 := (ht 2 one_le_two hf2.memLp).2 (by simp)
  have h1 := tendsto_pairing (q := q) (g := ψ)
    (fun N ↦ (memHardy_trigPoly (hc N) p).memLp) htp hψ
  have h2 := tendsto_pairing (p := 2) (q := 2) (g := χ)
    (fun N ↦ (memHardy_trigPoly (hc N) 2).memLp) ht2 hχ
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  exact (h.pairing_trigPoly (hc N)).symm

/-- If `φ ∈ L^p`, `1 ≤ p < ∞`, then `|φ|^{p-2} φ ∈ L^q`, `1/p + 1/q = 1`. -/
theorem memLp_dualFun [p.HolderConjugate q] (hpt : p ≠ ∞) (hφ : MemLp φ p (haarT ι)) :
    MemLp (dualFun p.toReal φ) q (haarT ι) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hm : AEStronglyMeasurable (dualFun p.toReal φ) (haarT ι) := by
    have : Measurable fun w : ℂ ↦ ((‖w‖ ^ (p.toReal - 2) : ℝ) : ℂ) * w := by fun_prop
    exact (this.comp_aemeasurable hφ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hle : ∀ z, ‖dualFun p.toReal φ z‖ ≤ ‖φ z‖ ^ (p.toReal - 1) := by
    intro z
    rcases eq_or_ne (φ z) 0 with h0 | h0
    · simp [dualFun, h0, Real.rpow_nonneg]
    · have hpos : 0 < ‖φ z‖ := norm_pos_iff.2 h0
      rw [dualFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one hpos.ne']
      exact le_of_eq (by ring_nf)
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · have hq : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).2 h1.symm
    rw [hq]
    refine memLp_top_of_bound hm 1 (.of_forall fun z ↦ (hle z).trans_eq ?_)
    simp [← h1]
  · have hs : (p - 1).toReal = p.toReal - 1 := by
      rw [ENNReal.toReal_sub_of_le hp1 hpt, ENNReal.toReal_one]
    have hq : p / (p - 1) = q := by
      rw [← inv_inv q, ← ENNReal.HolderConjugate.sub_one_mul_inv p q hpt, ← div_eq_mul_inv,
        ENNReal.inv_div (.inl hpt) (.inl (zero_lt_one.trans h1).ne')]
    have h := hφ.norm_rpow_div (q := p - 1) (.inl (zero_lt_one.trans h1).ne')
      (ENNReal.sub_ne_top hpt)
    rw [hs, hq] at h
    refine h.mono' hm (.of_forall hle)

/-- `⟨φ, |φ|^{p-2} φ⟩ = ‖φ‖_p^p`. -/
theorem pairing_dualFun (hp : 1 ≤ p) (hpt : p ≠ ∞) (φ : (ι → Circle) → ℂ) :
    pairing φ (dualFun p.toReal φ) = ((∫ z, ‖φ z‖ ^ p.toReal ∂haarT ι : ℝ) : ℂ) := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have h : ∀ z, φ z * conj (dualFun p.toReal φ z) = ((‖φ z‖ ^ p.toReal : ℝ) : ℂ) := by
    intro z
    rcases eq_or_ne (φ z) 0 with h0 | h0
    · simp [dualFun, h0, Real.zero_rpow (zero_lt_one.trans_le hr).ne']
    · have hpos : 0 < ‖φ z‖ := norm_pos_iff.2 h0
      rw [dualFun, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add hpos]
      norm_num
  simp only [pairing, h]
  exact integral_ofReal

/-- `‖f‖_p → ‖f‖_∞` as `p → ∞`, on a space of mass `1`. -/
theorem tendsto_eLpNorm_atTop {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (f : X → ℂ) :
    Tendsto (fun n : ℕ ↦ eLpNorm f n μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp only [eLpNorm_of_not_aestronglyMeasurable hf, tendsto_const_nhds]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun n ↦
    (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans_lt ha⟩
  obtain ⟨b, hab, hb⟩ := exists_between ha
  set m := μ {x | b ≤ ‖f x‖ₑ} with hm
  have hm0 : m ≠ 0 := by
    intro h0
    refine hb.not_ge ?_
    rw [eLpNorm_exponent_top hf]
    refine essSup_le_of_ae_le b ?_
    rw [Filter.EventuallyLE, ae_iff]
    exact measure_mono_null (fun x (hx : ¬ ‖f x‖ₑ ≤ b) ↦ (not_le.1 hx).le) h0
  have hmt : m ≠ ∞ := measure_ne_top _ _
  have hlim : Tendsto (fun n : ℕ ↦ b * m ^ (1 / (n : ℝ))) atTop (𝓝 b) := by
    have h1 : Tendsto (fun n : ℕ ↦ m ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ ↦ m.toReal ^ (1 / (n : ℝ))) atTop (𝓝 (m.toReal ^ (0 : ℝ))) :=
        tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat
          (.inl (ENNReal.toReal_pos hm0 hmt).ne')
      rw [Real.rpow_zero] at h2
      have h3 := ENNReal.tendsto_ofReal h2
      rw [ENNReal.ofReal_one] at h3
      refine h3.congr fun n ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hm0 hmt), ENNReal.ofReal_toReal hmt]
    simpa using ENNReal.Tendsto.const_mul h1 (.inl one_ne_zero)
  filter_upwards [hlim.eventually_const_lt hab, eventually_ne_atTop 0] with n hn hn0
  refine hn.trans_le ?_
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h := mul_meas_ge_le_pow_eLpNorm' μ (p := (n : ℝ≥0∞)) (by exact_mod_cast hn0)
    (ENNReal.natCast_ne_top n) (f := f) b
  rw [ENNReal.toReal_natCast, ← hm] at h
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hnr.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hnr.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hnr.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h'

/-! ### `1`-homogeneous polynomials -/

/-- `∑ c_j z_j` is continuous on the torus. -/
theorem continuous_lin {κ : Type*} [Fintype κ] (c : κ → ℂ) : Continuous (lin c) :=
  continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_subtypeVal.comp (continuous_apply j))

/-- `|∑ c_j z_j| ≤ ∑ |c_j|` on the torus. -/
theorem norm_lin_le {κ : Type*} [Fintype κ] (c : κ → ℂ) (z : κ → Circle) :
    ‖lin c z‖ ≤ ∑ j, ‖c j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Circle.norm_coe, mul_one]

/-- `φ_j(z, r)` is the value at `z` of the polynomial whose `j`-th coefficient is `r c_j`. -/
theorem linAt_eq_lin {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℂ) (j : κ) (r : ℝ)
    (z : κ → Circle) : linAt c j r z = lin (Function.update c j (r * c j)) z := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne i j with rfl | h
  · simp only [Function.update_self]; ring
  · simp [Function.update_of_ne h]

/-! ### The norm of `H²` on the coefficients -/

section norm2

variable {ι : Type*} [Fintype ι]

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

end norm2

end HilbertPoints
