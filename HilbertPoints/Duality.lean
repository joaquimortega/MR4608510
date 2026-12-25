/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Basic
public import HilbertPoints.Torus.Nonvanishing
public import HilbertPoints.Torus.Orthogonality

/-!
# Duality reformulation

Section 2 of the paper: Lemma 2.1, Theorem 2.2, Corollaries 2.3 and 2.5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {f φ : (ι → Circle) → ℂ}

/-- Shapiro's theorem for the multiples of one function. -/
private theorem forall_le_add_smul_iff (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) {h : (ι → Circle) → ℂ} (hh : MemLp h p (haarT ι)) :
    (∀ a : ℂ, eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + a • h) p (haarT ι)) ↔
      pairing h (dualFun p.toReal φ) = 0 := by
  have hs := shapiro (μ := haarT ι) hp hpt hφ.memLp
    (fun _ ↦ (hφ.mono_exponent hp).ae_ne_zero h0) (ℂ ∙ h) fun g hg ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hg
      exact hh.const_smul a
  have hint : ∫ z, ((‖φ z‖ ^ (p.toReal - 2) : ℝ) : ℂ) * φ z * conj (h z) ∂haarT ι =
      conj (pairing h (dualFun p.toReal φ)) := pairing_swap (dualFun p.toReal φ) h
  constructor
  · intro H
    have := hs.1 (fun g hg ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hg
      exact H a) h (Submodule.mem_span_singleton_self h)
    rw [hint] at this
    simpa using this
  · intro H a
    refine hs.2 (fun g hg ↦ ?_) _ (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self h))
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hg
    have : ∫ z, ((‖φ z‖ ^ (p.toReal - 2) : ℝ) : ℂ) * φ z * conj ((b • h) z) ∂haarT ι =
        conj b * ∫ z, ((‖φ z‖ ^ (p.toReal - 2) : ℝ) : ℂ) * φ z * conj (h z) ∂haarT ι := by
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    rw [this, hint, H, map_zero, mul_zero]

omit [Countable ι] in
/-- The trigonometric polynomial of `c - t • d`. -/
private theorem trigPoly_sub_smul (c d : (ι →₀ ℤ) →₀ ℂ) (t : ℂ) :
    trigPoly (c - t • d) = trigPoly c - t • trigPoly d := by
  funext z
  rw [trigPoly_sub, Pi.sub_apply, Pi.smul_apply]
  simp only [trigPoly_eq_linearCombination, map_smul]

omit [Countable ι] in
/-- The trigonometric polynomial of `t • d`. -/
private theorem trigPoly_smul (t : ℂ) (d : (ι →₀ ℤ) →₀ ℂ) :
    trigPoly (t • d) = t • trigPoly d := by
  funext z
  simp only [trigPoly_eq_linearCombination, map_smul, Pi.smul_apply]

omit [Countable ι] in
/-- A multiple of an analytic polynomial is analytic. -/
private theorem IsAnalytic.smul {d : (ι →₀ ℤ) →₀ ℂ} (hd : IsAnalytic d) (t : ℂ) :
    IsAnalytic (t • d) :=
  (Finset.coe_subset.2 Finsupp.support_smul).trans hd

omit [Countable ι] in
/-- A difference of analytic polynomials is analytic. -/
private theorem IsAnalytic.sub {c d : (ι →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c)
    (hd : IsAnalytic d) : IsAnalytic (c - d) := by
  intro α hα
  classical
  rcases Finset.mem_union.1 (Finsupp.support_sub hα) with h | h
  exacts [hc h, hd h]

omit [Countable ι] in
/-- A monomial with frequency in the cone is analytic. -/
private theorem isAnalytic_single {α : ι →₀ ℤ} (hα : α ∈ cone ι) (a : ℂ) :
    IsAnalytic (Finsupp.single α a) := by
  intro β hβ
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hβ)]
  exact hα

/-- The approximation of the definition of orthogonality for `p < 2`, as a sequence. -/
private theorem exists_seq_of_isOrthogonal (hp2 : p < 2) (h : IsOrthogonal p f φ) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ n, IsAnalytic (c n)) ∧
      (∀ n, pairing (trigPoly (c n)) φ = 0) ∧
      Tendsto (fun n ↦ eLpNorm (f - trigPoly (c n)) p (haarT ι)) atTop (𝓝 0) := by
  choose c hc h0 hlt using fun n : ℕ ↦ h.2 hp2 ((n : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨c, hc, h0, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ (hlt n).le⟩

/-- The conjugate of an exponent `p ≤ 2` is at least `2`. -/
private theorem two_le_of_holderConjugate {q : ℝ≥0∞} [p.HolderConjugate q] (hp2 : p ≤ 2) :
    2 ≤ q := by
  rw [← ENNReal.inv_le_inv, ← ENNReal.HolderConjugate.one_sub_inv p q]
  calc 1 - p⁻¹ ≤ 1 - (2 : ℝ≥0∞)⁻¹ := tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp2) 1
    _ = (2 : ℝ≥0∞)⁻¹ := ENNReal.one_sub_inv_two

/-- `⟨g, g⟩ = ∫ |g|²`. -/
private theorem pairing_self_eq (g : (ι → Circle) → ℂ) :
    pairing g g = ((∫ z, ‖g z‖ ^ 2 ∂haarT ι : ℝ) : ℂ) := by
  simp only [pairing, Complex.mul_conj', ← Complex.ofReal_pow]
  exact integral_complex_ofReal

/-- `∫ |φ|^r > 0` if `φ ∈ L^r` is not zero a.e. -/
private theorem integral_norm_rpow_pos {r : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hφ : MemLp φ r (haarT ι)) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    0 < ∫ z, ‖φ z‖ ^ r.toReal ∂haarT ι := by
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr hrt
  refine (integral_nonneg fun z ↦ by positivity).lt_of_ne' fun H ↦ h0 ?_
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity)
    (hφ.integrable_norm_rpow hr hrt)] at H
  filter_upwards [H] with z hz
  exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hr'.ne').1 hz)

/-- If `φ ∈ H^p` is nontrivial, `⟨g, φ⟩ = 1` for some analytic polynomial `g`. -/
private theorem exists_pairing_eq_one (hp : 1 ≤ p) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    ∃ d : (ι →₀ ℤ) →₀ ℂ, IsAnalytic d ∧ pairing (trigPoly d) φ = 1 := by
  have hint : Integrable φ (haarT ι) := hφ.memLp.integrable hp
  obtain ⟨α, hα⟩ : ∃ α, coeff φ α ≠ 0 := by
    by_contra! H
    refine h0 (ae_eq_of_coeff_eq hint (integrable_zero _ _ _) (funext fun α ↦ ?_))
    rw [H α]
    simp [coeff]
  have hcone : α ∈ cone ι := by
    by_contra H
    exact hα (hφ.coeff_eq_zero α H)
  refine ⟨Finsupp.single α (conj (coeff φ α))⁻¹, isAnalytic_single hcone _, ?_⟩
  rw [pairing_trigPoly hint, Finsupp.sum_single_index (zero_mul _)]
  exact inv_mul_cancel₀ (by simpa using hα)

/-- A trigonometric polynomial times the conjugate of an integrable function is integrable. -/
private theorem integrable_trigPoly_mul_conj (hφ : Integrable φ (haarT ι))
    (c : (ι →₀ ℤ) →₀ ℂ) : Integrable (fun z ↦ trigPoly c z * conj (φ z)) (haarT ι) :=
  integrable_mul_conj (p := ∞) (q := 1) (memLp_of_continuous_haarT (continuous_trigPoly c) _)
    (memLp_one_iff_integrable.2 hφ)

/-- `c ↦ ⟨g_c, χ⟩` is linear, where `g_c` is the polynomial with coefficients `c`. -/
private theorem pairing_trigPoly_sub_smul {χ : (ι → Circle) → ℂ} (hχ : Integrable χ (haarT ι))
    (c d : (ι →₀ ℤ) →₀ ℂ) (t : ℂ) :
    pairing (trigPoly (c - t • d)) χ = pairing (trigPoly c) χ - t * pairing (trigPoly d) χ := by
  simp only [pairing]
  rw [← integral_const_mul, ← integral_sub (integrable_trigPoly_mul_conj hχ c)
    ((integrable_trigPoly_mul_conj hχ d).const_mul t)]
  congr 1
  funext z
  rw [trigPoly_sub_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Lemma 2.1** (Shapiro). For `1 ≤ p < ∞`, a nontrivial `φ ∈ H^p(𝕋^d)` and a subspace `Y` of
`L^p(𝕋^d)`: `‖φ‖_p ≤ ‖φ + f‖_p` for all `f ∈ Y` if and only if `⟨|φ|^{p-2} φ, f⟩ = 0` for all
`f ∈ Y`. (`Y` need not be closed.) -/
theorem lemma_2_1 [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0)
    (Y : Submodule ℂ (Lp ℂ p (haarT ι))) :
    (∀ f ∈ Y, eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + ⇑f) p (haarT ι)) ↔
      ∀ f ∈ Y, pairing (dualFun p.toReal φ) f = 0 := by
  constructor
  · intro H f hf
    rw [pairing_swap, (forall_le_add_smul_iff Fact.out hpt hφ h0 (Lp.memLp f)).1 fun a ↦ ?_,
      map_zero]
    refine (H _ (Y.smul_mem a hf)).trans_eq (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_smul a f] with z hz
    simp only [Pi.add_apply, hz]
  · intro H f hf
    have h1 : pairing f (dualFun p.toReal φ) = 0 := by rw [pairing_swap, H f hf, map_zero]
    simpa using (forall_le_add_smul_iff Fact.out hpt hφ h0 (Lp.memLp f)).2 h1 1

/-- Hölder's inequality for the pairing. -/
private theorem eNorm_pairing_le {q : ℝ≥0∞} [p.HolderConjugate q] {g h : (ι → Circle) → ℂ}
    (hg : MemLp g p (haarT ι)) (hh : MemLp h q (haarT ι)) :
    ‖pairing g h‖ₑ ≤ eLpNorm g p (haarT ι) * eLpNorm h q (haarT ι) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun z ↦ g z * conj (h z))
    (integrable_mul_conj hg hh).aestronglyMeasurable]
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := 1)
    (μ := haarT ι) (fun a b : ℂ ↦ a * conj b) 1 (by fun_prop) hg.aestronglyMeasurable
    hh.aestronglyMeasurable (.of_forall fun z ↦ by simp)
  simpa only [ENNReal.coe_one, one_mul] using this

/-- The pairing vanishes if the `L^p` norm of the first function does. -/
private theorem pairing_eq_zero_of_eLpNorm_eq_zero (hp : p ≠ 0) {g h : (ι → Circle) → ℂ}
    (h0 : eLpNorm g p (haarT ι) = 0) :
    pairing g h = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(eLpNorm_eq_zero_iff hp).1 h0] with z hz
  simp [hz]

/-- `|⟨g, φ⟩| ≤ ‖φ‖_* ‖g‖_p` for analytic polynomials `g`. -/
private theorem eNorm_pairing_trigPoly_le (hp : p ≠ 0)
    {c : (ι →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c) :
    ‖pairing (trigPoly c) φ‖ₑ ≤ dualNorm p φ * eLpNorm (trigPoly c) p (haarT ι) := by
  have hm := (memHardy_trigPoly hc p).memLp
  by_cases h0 : eLpNorm (trigPoly c) p (haarT ι) = 0
  · rw [pairing_eq_zero_of_eLpNorm_eq_zero hp h0, eNorm_zero]
    exact zero_le
  refine (ENNReal.div_le_iff h0 hm.eLpNorm_lt_top.ne).1 ?_
  exact le_iSup₂ (f := fun (c : (ι →₀ ℤ) →₀ ℂ) (_ : IsAnalytic c) ↦
    ‖pairing (trigPoly c) φ‖ₑ / eLpNorm (trigPoly c) p (haarT ι)) c hc

/-- `|⟨g, φ⟩| ≤ ‖φ‖_* ‖g‖_p` for `g ∈ H^p ∩ H²` and `φ ∈ L²`. -/
private theorem eNorm_pairing_le_dualNorm_two (hp : 1 ≤ p) (hφ : MemLp φ 2 (haarT ι))
    {g : (ι → Circle) → ℂ} (hg : MemHardy p g) (hg2 : MemHardy 2 g) :
    ‖pairing g φ‖ₑ ≤ dualNorm p φ * eLpNorm g p (haarT ι) := by
  obtain ⟨c, hc, ht⟩ := (hg.mono_exponent hp).exists_tendsto
  have h1 := tendsto_pairing (p := 2) (q := 2) (fun n ↦ (memHardy_trigPoly (hc n) 2).memLp)
    ((ht 2 one_le_two hg2.memLp).2 ENNReal.ofNat_ne_top) hφ
  refine le_of_tendsto' h1.eNorm fun n ↦ ?_
  refine (eNorm_pairing_trigPoly_le (zero_lt_one.trans_le hp).ne' (hc n)).trans ?_
  exact mul_le_mul_right ((ht p hp hg.memLp).1 n) _

/-- `‖φ‖₂² = |⟨φ, φ⟩|`. -/
private theorem eLpNorm_two_sq (hφ : MemLp φ 2 (haarT ι)) :
    eLpNorm φ 2 (haarT ι) ^ 2 = ‖pairing φ φ‖ₑ := by
  have h0 : 0 ≤ ∫ z, ‖φ z‖ ^ 2 ∂haarT ι := integral_nonneg fun _ ↦ by positivity
  rw [pairing_self_eq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0,
    hφ.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_two, ← Real.rpow_mul h0]
  norm_num

/-- If `Pψ = l φ` and `f` is orthogonal to `φ` with `p < 2`, then `⟨f, ψ⟩ = 0`. -/
private theorem pairing_eq_zero_of_isOrthogonal {q : ℝ≥0∞} [p.HolderConjugate q]
    {ψ : (ι → Circle) → ℂ} {l : ℂ} (hp2 : p < 2) (hψ : MemLp ψ q (haarT ι))
    (hP : IsRieszProj ψ fun z ↦ l * φ z)
    (hort : IsOrthogonal p f φ) : pairing f ψ = 0 := by
  obtain ⟨c, hc, hc0, ht⟩ := exists_seq_of_isOrthogonal hp2 hort
  have h1 := tendsto_pairing (q := q) (fun n ↦ (memHardy_trigPoly (hc n) p).memLp) ht hψ
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [hP.pairing_trigPoly (hc n), pairing_const_mul_right, hc0 n, mul_zero]

/-- Sufficiency in Theorem 2.2 (a). -/
private theorem isHilbertPoint_of_isRieszProj (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) {l : ℝ} (hP : IsRieszProj (dualFun p.toReal φ) fun z ↦ l * φ z) :
    IsHilbertPoint p φ := by
  set q := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
  have hψ : MemLp (dualFun p.toReal φ) q (haarT ι) := memLp_dualFun hpt hφ.memLp
  refine ⟨hφ, h0, fun f hf hort ↦ ?_⟩
  have key : pairing f (dualFun p.toReal φ) = 0 := by
    rcases le_or_gt 2 p with h2 | h2
    · have hf2 := hf.mono_exponent h2
      have hφ2 := hφ.mono_exponent h2
      rw [hP.pairing_eq hpt hψ (hφ2.memLp.const_mul _) hf hf2, pairing_const_mul_right,
        hort.1 h2, mul_zero]
    · exact pairing_eq_zero_of_isOrthogonal h2 hψ hP hort
  simpa using (forall_le_add_smul_iff hp hpt hφ h0 hf.memLp).2 key 1

/-- At a Hilbert point, the analytic polynomials orthogonal to `φ` are orthogonal to
`|φ|^{p-2} φ`. -/
private theorem pairing_dualFun_eq_zero_of_isHilbertPoint (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (H : IsHilbertPoint p φ) {c : (ι →₀ ℤ) →₀ ℂ} (hc : IsAnalytic c)
    (hc0 : pairing (trigPoly c) φ = 0) : pairing (trigPoly c) (dualFun p.toReal φ) = 0 := by
  refine (forall_le_add_smul_iff hp hpt H.memHardy H.ne_zero
    (memHardy_trigPoly hc p).memLp).1 fun a ↦ ?_
  have ha := hc.smul a
  have ha0 : pairing (trigPoly (a • c)) φ = 0 := by
    have : pairing (a • trigPoly c) φ = a * pairing (trigPoly c) φ :=
      pairing_const_mul_left a _ φ
    rw [trigPoly_smul, this, hc0, mul_zero]
  rw [← trigPoly_smul]
  refine H.norm_le _ (memHardy_trigPoly ha p) ⟨fun _ ↦ ha0, fun _ ε hε ↦ ?_⟩
  exact ⟨a • c, ha, ha0, by simpa using hε⟩

/-- At a Hilbert point, `P(|φ|^{p-2} φ)` is a multiple of `φ`. -/
private theorem exists_isRieszProj_mul (hp : 1 ≤ p) (hpt : p ≠ ∞) (H : IsHilbertPoint p φ) :
    ∃ a : ℂ, IsRieszProj (dualFun p.toReal φ) fun z ↦ a * φ z := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have hψ1 : Integrable (dualFun p.toReal φ) (haarT ι) :=
    (memLp_dualFun (q := ENNReal.conjExponent p) hpt H.memHardy.memLp).integrable
      (ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p)
  have hφ1 : Integrable φ (haarT ι) := H.memHardy.memLp.integrable hp
  obtain ⟨d, hd, hd1⟩ := exists_pairing_eq_one hp H.memHardy H.ne_zero
  set a := pairing (trigPoly d) (dualFun p.toReal φ)
  have hall : ∀ c : (ι →₀ ℤ) →₀ ℂ, IsAnalytic c →
      pairing (trigPoly c) (dualFun p.toReal φ) = a * pairing (trigPoly c) φ := by
    intro c hc
    have := pairing_dualFun_eq_zero_of_isHilbertPoint hp hpt H
      (hc.sub (hd.smul (pairing (trigPoly c) φ)))
      (by rw [pairing_trigPoly_sub_smul hφ1, hd1, mul_one, sub_self])
    rw [pairing_trigPoly_sub_smul hψ1, sub_eq_zero] at this
    rw [this, mul_comm]
  have hcoeff : ∀ α ∈ cone ι, coeff (dualFun p.toReal φ) α = conj a * coeff φ α := by
    intro α hα
    have := hall _ (isAnalytic_single hα 1)
    rw [pairing_trigPoly hψ1, pairing_trigPoly hφ1, Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _), one_mul, one_mul] at this
    simpa using congrArg conj this
  refine ⟨conj a, hψ1, hφ1.const_mul _, funext fun α ↦ ?_⟩
  have : coeff (fun z ↦ conj a * φ z) α = conj a * coeff φ α := by
    simp only [coeff, mul_assoc]
    exact integral_const_mul _ _
  rw [this]
  by_cases hα : α ∈ cone ι
  · rw [indicator_of_mem hα, hcoeff α hα]
  · rw [indicator_of_notMem hα, H.memHardy.coeff_eq_zero α hα, mul_zero]

/-- If `P(|φ|^{p-2} φ) = a φ` and `φ` is nontrivial, then `a ≠ 0`. -/
private theorem ne_zero_of_isRieszProj_mul (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) {a : ℂ}
    (hP : IsRieszProj (dualFun p.toReal φ) fun z ↦ a * φ z) : a ≠ 0 := by
  intro ha
  have := ENNReal.HolderConjugate.conjExponent hp
  have hψ : MemLp (dualFun p.toReal φ) (ENNReal.conjExponent p) (haarT ι) :=
    memLp_dualFun hpt hφ.memLp
  obtain ⟨c, hc, ht⟩ := (hφ.mono_exponent hp).exists_tendsto
  have h1 := tendsto_pairing (fun n ↦ (memHardy_trigPoly (hc n) p).memLp)
    ((ht p hp hφ.memLp).2 hpt) hψ
  have h2 : pairing φ (dualFun p.toReal φ) = 0 :=
    tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ by
      rw [hP.pairing_trigPoly (hc n), pairing_const_mul_right, ha, map_zero, zero_mul])
  rw [pairing_dualFun hp hpt] at h2
  exact (integral_norm_rpow_pos (zero_lt_one.trans_le hp).ne' hpt hφ.memLp h0).ne'
    (by exact_mod_cast h2)

/-- If `P(|φ|^{p-2} φ) = a φ` with `a ≠ 0`, then `φ ∈ H²`. -/
private theorem memHardy_two_of_isRieszProj_mul (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    {a : ℂ} (ha : a ≠ 0) (hP : IsRieszProj (dualFun p.toReal φ) fun z ↦ a * φ z) :
    MemHardy 2 φ := by
  rcases le_or_gt 2 p with h2 | h2
  · exact hφ.mono_exponent h2
  have := ENNReal.HolderConjugate.conjExponent hp
  have hψ : MemLp (dualFun p.toReal φ) (ENNReal.conjExponent p) (haarT ι) :=
    memLp_dualFun hpt hφ.memLp
  obtain ⟨χ, hχ, hPχ⟩ :=
    exists_isRieszProj (hψ.mono_exponent (two_le_of_holderConjugate (p := p) h2.le))
  refine (hχ.const_mul a⁻¹).congr_ae ?_
  filter_upwards [hPχ.ae_eq hP] with z hz
  rw [hz, inv_mul_cancel_left₀ ha]

/-- **Theorem 2.2 (a)**, and (1.3). For `1 ≤ p < ∞`, a nontrivial `φ ∈ H^p(𝕋^d)` is a Hilbert point
in `H^p(𝕋^d)` if and only if `P(|φ|^{p-2} φ) = l φ` for some `l > 0`. -/
theorem theorem_2_2_a (hp : 1 ≤ p) (hpt : p ≠ ∞) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔ ∃ l : ℝ, 0 < l ∧ IsRieszProj (dualFun p.toReal φ) fun z ↦ l * φ z := by
  refine ⟨fun H ↦ ?_, fun ⟨_, _, hP⟩ ↦ isHilbertPoint_of_isRieszProj hp hpt hφ h0 hP⟩
  obtain ⟨a, hP⟩ := exists_isRieszProj_mul hp hpt H
  have ha := ne_zero_of_isRieszProj_mul hp hpt hφ h0 hP
  have hφ2 := memHardy_two_of_isRieszProj_mul hp hpt hφ ha hP
  have := ENNReal.HolderConjugate.conjExponent hp
  have h3 : pairing φ (dualFun p.toReal φ) = conj a * pairing φ φ := by
    rw [hP.pairing_eq hpt (memLp_dualFun (q := ENNReal.conjExponent p) hpt hφ.memLp)
      (hφ2.memLp.const_mul _) hφ hφ2, pairing_const_mul_right]
  rw [pairing_dualFun hp hpt, pairing_self_eq] at h3
  have hN := integral_norm_rpow_pos (zero_lt_one.trans_le hp).ne' hpt hφ.memLp h0
  have hM : 0 < ∫ z, ‖φ z‖ ^ 2 ∂haarT ι := by
    simpa using integral_norm_rpow_pos two_ne_zero ENNReal.ofNat_ne_top hφ2.memLp h0
  set N := ∫ z, ‖φ z‖ ^ p.toReal ∂haarT ι
  set M := ∫ z, ‖φ z‖ ^ 2 ∂haarT ι
  have hreal : conj a = ((N / M : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hM.ne')]
    exact h3.symm
  have ha' : a = ((N / M : ℝ) : ℂ) := by
    rw [← Complex.conj_conj a, hreal, Complex.conj_ofReal]
  exact ⟨N / M, div_pos hN hM, ha' ▸ hP⟩

/-- Being a Hilbert point does not depend on the values on a null set. -/
theorem IsHilbertPoint.congr_ae {ψ : (ι → Circle) → ℂ} (h : IsHilbertPoint p φ)
    (e : φ =ᵐ[haarT ι] ψ) : IsHilbertPoint p ψ := by
  refine ⟨h.memHardy.congr_ae e, fun h0 ↦ h.ne_zero (e.trans h0), fun f hf hort ↦ ?_⟩
  have hpair : ∀ g : (ι → Circle) → ℂ, pairing g ψ = pairing g φ := fun g ↦
    integral_congr_ae (by filter_upwards [e] with z hz; rw [hz])
  have hort' : IsOrthogonal p f φ := by
    refine ⟨fun h2 ↦ by rw [← hpair]; exact hort.1 h2, fun h2 ε hε ↦ ?_⟩
    obtain ⟨c, hc, hc0, hlt⟩ := hort.2 h2 ε hε
    exact ⟨c, hc, by rwa [← hpair], hlt⟩
  rw [← eLpNorm_congr_ae e, ← eLpNorm_congr_ae (e.add (Filter.EventuallyEq.refl _ f))]
  exact h.norm_le f hf hort'

/-- For `p < 2`, it is enough to have (1.1) for the analytic polynomials `f` with `⟨f, φ⟩ = 0`. -/
theorem isHilbertPoint_of_lt_two (hp : 1 ≤ p) (hp2 : p < 2) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, IsAnalytic c → pairing (trigPoly c) φ = 0 →
      eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + trigPoly c) p (haarT ι)) : IsHilbertPoint p φ := by
  refine ⟨hφ, h0, fun f _ hort ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  obtain ⟨c, hc, hc0, hlt⟩ := hort.2 hp2 ε (ENNReal.coe_pos.2 hε)
  refine (h c hc hc0).trans ?_
  have : φ + trigPoly c = (φ + f) - (f - trigPoly c) := by abel
  rw [this]
  refine (eLpNorm_sub_le hp).trans ?_
  exact add_le_add le_rfl hlt.le

/-- A Hilbert point in `H^p(𝕋^d)` is in `H²(𝕋^d)`. -/
theorem IsHilbertPoint.memHardy_two (hp : 1 ≤ p) (h : IsHilbertPoint p φ) : MemHardy 2 φ := by
  rcases le_or_gt 2 p with h2 | h2
  · exact h.memHardy.mono_exponent h2
  have hpt : p ≠ ∞ := (h2.trans ENNReal.ofNat_lt_top).ne
  obtain ⟨l, hl, hP⟩ := (theorem_2_2_a hp hpt h.memHardy h.ne_zero).1 h
  exact memHardy_two_of_isRieszProj_mul hp hpt h.memHardy (by exact_mod_cast hl.ne') hP

/-- A Hilbert point in `H^p(𝕋^d)` is in the dual space `(H^p(𝕋^d))*`. -/
theorem IsHilbertPoint.dualNorm_lt_top (hp : 1 ≤ p) (h : IsHilbertPoint p φ) :
    dualNorm p φ < ∞ := by
  have key : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ c : (ι →₀ ℤ) →₀ ℂ, IsAnalytic c →
      ‖pairing (trigPoly c) φ‖ₑ ≤ C * eLpNorm (trigPoly c) p (haarT ι) := by
    rcases eq_or_ne p ∞ with hpt | hpt
    · have hφ1 : MemLp φ 1 (haarT ι) := h.memHardy.memLp.mono_exponent hp
      refine ⟨_, hφ1.eLpNorm_lt_top.ne, fun c hc ↦ ?_⟩
      rw [hpt, mul_comm]
      exact eNorm_pairing_le (p := ∞) (q := 1) (memHardy_trigPoly hc ∞).memLp hφ1
    set q := ENNReal.conjExponent p
    have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
    have hψ : MemLp (dualFun p.toReal φ) q (haarT ι) := memLp_dualFun hpt h.memHardy.memLp
    obtain ⟨l, hl, hP⟩ := (theorem_2_2_a hp hpt h.memHardy h.ne_zero).1 h
    have hl0 : ‖(l : ℂ)‖ₑ ≠ 0 := by simpa using hl.ne'
    refine ⟨‖(l : ℂ)‖ₑ⁻¹ * eLpNorm (dualFun p.toReal φ) q (haarT ι),
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hl0) hψ.eLpNorm_lt_top.ne, fun c hc ↦ ?_⟩
    have h1 := eNorm_pairing_le (memHardy_trigPoly hc p).memLp hψ
    rw [hP.pairing_trigPoly hc, pairing_const_mul_right, Complex.conj_ofReal, eNorm_mul] at h1
    rw [mul_assoc, mul_comm (eLpNorm _ _ _)]
    exact (ENNReal.mul_le_iff_le_inv hl0 eNorm_ne_top).1 h1
  obtain ⟨C, hC, hle⟩ := key
  exact (iSup₂_le fun c hc ↦ ENNReal.div_le_of_le_mul (hle c hc)).trans_lt hC.lt_top

/-- The coefficients of `φ ∈ H^p`, `1 ≤ p ≤ 2`, are square summable, with `ℓ²` norm at most
`‖φ‖_*`: the bound on a finite set `S` of the spectrum. -/
private theorem sqrt_sum_sq_norm_coeff_le (hp : 1 ≤ p) (hp2 : p ≤ 2) (hφ : MemHardy p φ)
    (h : dualNorm p φ < ∞) (S : Finset (ι →₀ ℤ)) (hS : ∀ α ∈ S, coeff φ α ≠ 0) :
    √(∑ α ∈ S, ‖coeff φ α‖ ^ 2) ≤ (dualNorm p φ).toReal := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hint : Integrable φ (haarT ι) := hφ.memLp.integrable hp
  set D := dualNorm p φ
  set d : (ι →₀ ℤ) →₀ ℂ := Finsupp.onFinset S (fun α ↦ if α ∈ S then coeff φ α else 0)
    (fun α hα ↦ by by_contra hn; simp [hn] at hα) with hd
  have hdval : ∀ α ∈ S, d α = coeff φ α := fun α hα ↦ by simp [hd, hα]
  have hdsupp : d.support = S := by
    refine Finset.Subset.antisymm Finsupp.support_onFinset_subset fun α hα ↦ ?_
    rw [Finsupp.mem_support_iff, hdval α hα]
    exact hS α hα
  have hdan : IsAnalytic d := fun α hα ↦ by
    rw [hdsupp] at hα
    by_contra hn
    exact hS α hα (hφ.coeff_eq_zero α hn)
  set A := ∑ α ∈ S, ‖coeff φ α‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpair : pairing (trigPoly d) φ = (A : ℂ) := by
    rw [pairing_trigPoly hint, Finsupp.sum, hdsupp, hA, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hdval α hα, Complex.mul_conj', Complex.ofReal_pow]
  have hd2 : eLpNorm (trigPoly d) 2 (haarT ι) = ENNReal.ofReal √A := by
    rw [eLpNorm_two_trigPoly, hdsupp, hA]
    congr 2
    exact Finset.sum_congr rfl fun α hα ↦ by rw [hdval α hα]
  have h1 := eNorm_pairing_trigPoly_le (φ := φ) hp0 hdan
  have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal (D.toReal * √A) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne, ← hd2]
    rw [hpair, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hA0] at h1
    exact h1.trans (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hp2) _)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero]; exact ENNReal.toReal_nonneg
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
  rwa [Real.mul_self_sqrt hA0]

/-- A polynomial whose coefficients are bounded by those of `φ ∈ H^p`, `1 ≤ p ≤ 2`, has `L²` norm
at most `‖φ‖_*`. -/
private theorem eLpNorm_two_trigPoly_le_dualNorm (hp : 1 ≤ p) (hp2 : p ≤ 2) (hφ : MemHardy p φ)
    (h : dualNorm p φ < ∞) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : ∀ α ∈ c.support, coeff φ α ≠ 0 ∧ ‖c α‖ ≤ ‖coeff φ α‖) :
    eLpNorm (trigPoly c) 2 (haarT ι) ≤ dualNorm p φ := by
  rw [eLpNorm_two_trigPoly, ← ENNReal.ofReal_toReal h.ne]
  refine ENNReal.ofReal_le_ofReal (le_trans (Real.sqrt_le_sqrt ?_)
    (sqrt_sum_sq_norm_coeff_le hp hp2 hφ h c.support fun α hα ↦ (hc α hα).1))
  exact Finset.sum_le_sum fun α hα ↦ by gcongr; exact (hc α hα).2

/-- `H^p(𝕋^d) ∩ (H^p(𝕋^d))* ⊆ H²(𝕋^d)`. -/
theorem memHardy_two_of_dualNorm_lt_top (hp : 1 ≤ p) (hφ : MemHardy p φ) (h : dualNorm p φ < ∞) :
    MemHardy 2 φ := by
  rcases le_or_gt 2 p with h2 | h2
  · exact hφ.mono_exponent h2
  have hint : Integrable φ (haarT ι) := hφ.memLp.integrable hp
  obtain ⟨ν, c, hν, -, hc, -, ht⟩ := exists_average_tendsto hint
  have hcoeff : ∀ N, ∀ α ∈ (c N).support, coeff φ α ≠ 0 ∧ ‖c N α‖ ≤ ‖coeff φ α‖ := by
    intro N α hα
    have := hν N
    have h1 : ‖∫ ζ, mono α ζ ∂ν N‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (.of_forall fun z ↦ (norm_mono α z).le)).trans ?_
      simp
    refine ⟨fun h0 ↦ Finsupp.mem_support_iff.1 hα (by rw [hc, h0, mul_zero]), ?_⟩
    rw [hc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hbound : ∀ N, eLpNorm (trigPoly (c N)) 2 (haarT ι) ≤ dualNorm p φ := fun N ↦
    eLpNorm_two_trigPoly_le_dualNorm hp h2.le hφ h (hcoeff N)
  have hm : ∀ N, AEStronglyMeasurable (trigPoly (c N)) (haarT ι) := fun N ↦
    (continuous_trigPoly _).aestronglyMeasurable
  have hL1 : Tendsto (fun N ↦ eLpNorm (trigPoly (c N) - φ) 1 (haarT ι)) atTop (𝓝 0) := by
    refine ((ht 1 le_rfl (memLp_one_iff_integrable.2 hint)).2 ENNReal.one_ne_top).congr fun N ↦ ?_
    rw [eLpNorm_sub_comm]
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have hle : eLpNorm φ 2 (haarT ι) ≤ dualNorm p φ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm (ns n)) φ hint.aestronglyMeasurable hae).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦ hbound (ns n)))
  refine ⟨?_, hφ.coeff_eq_zero⟩
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hle.trans_lt h)

/-- The remark after Theorem 2.2: if `φ ∈ H^p(𝕋^d)` is not in `H²(𝕋^d)`, then `‖φ‖_{(H^p)*} = ∞`, so
that both sides of the identity in Theorem 2.2 (b) are infinite. -/
theorem dualNorm_eq_top (hp : 1 ≤ p) (hφ : MemHardy p φ) (h2 : ¬ MemHardy 2 φ) :
    dualNorm p φ = ∞ := by
  by_contra h
  exact h2 (memHardy_two_of_dualNorm_lt_top hp hφ (lt_top_iff_ne_top.2 h))

/-- The relation `⟨f, φ⟩ = 0` at a Hilbert point `φ` in `H^p(𝕋^d)`, `1 ≤ p < ∞`, is the vanishing of
the functional `f ↦ ⟨f, |φ|^{p-2} φ⟩`, which is continuous on `H^p(𝕋^d)`. So the special definition
of the relation for `p < 2` is a posteriori obsolete. -/
theorem IsHilbertPoint.isOrthogonal_iff (hp : 1 ≤ p) (hpt : p ≠ ∞) (h : IsHilbertPoint p φ)
    (hf : MemHardy p f) : IsOrthogonal p f φ ↔ pairing f (dualFun p.toReal φ) = 0 := by
  set q := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
  have hψ : MemLp (dualFun p.toReal φ) q (haarT ι) := memLp_dualFun hpt h.memHardy.memLp
  obtain ⟨l, hl, hP⟩ := (theorem_2_2_a hp hpt h.memHardy h.ne_zero).1 h
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hmul : ∀ g : (ι → Circle) → ℂ, pairing g (fun z ↦ l * φ z) = l * pairing g φ :=
    fun g ↦ by rw [pairing_const_mul_right, Complex.conj_ofReal]
  rcases le_or_gt 2 p with h2 | h2
  · have hf2 := hf.mono_exponent h2
    have hφ2 := h.memHardy.mono_exponent h2
    rw [hP.pairing_eq hpt hψ (hφ2.memLp.const_mul _) hf hf2, hmul, mul_eq_zero,
      or_iff_right hl0]
    exact ⟨fun H ↦ H.1 h2, fun H ↦ ⟨fun _ ↦ H, fun h' ↦ absurd h2 h'.not_ge⟩⟩
  refine ⟨pairing_eq_zero_of_isOrthogonal h2 hψ hP, fun H ↦
    ⟨fun h' ↦ absurd h' h2.not_ge, fun _ ε hε ↦ ?_⟩⟩
  obtain ⟨c, hc, ht⟩ := (hf.mono_exponent hp).exists_tendsto
  obtain ⟨d, hd, hd1⟩ := exists_pairing_eq_one hp h.memHardy h.ne_zero
  have htp := (ht p hp hf.memLp).2 hpt
  have h1 := tendsto_pairing (q := q) (fun n ↦ (memHardy_trigPoly (hc n) p).memLp) htp hψ
  have h3 : Tendsto (fun n ↦ pairing (trigPoly (c n)) φ) atTop (𝓝 0) := by
    have := h1.const_mul (l : ℂ)⁻¹
    rw [H, mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [hP.pairing_trigPoly (hc n), hmul, inv_mul_cancel_left₀ hl0]
  set t : ℕ → ℂ := fun n ↦ pairing (trigPoly (c n)) φ
  have hdm := (memHardy_trigPoly hd p).memLp
  have hsum : Tendsto (fun n ↦ eLpNorm (f - trigPoly (c n)) p (haarT ι) +
      ‖t n‖ₑ * eLpNorm (trigPoly d) p (haarT ι)) atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.mul_const (b := eLpNorm (trigPoly d) p (haarT ι)) h3.eNorm
      (.inr hdm.eLpNorm_lt_top.ne)
    rw [eNorm_zero, zero_mul] at h4
    simpa using htp.add h4
  obtain ⟨n, hn⟩ := (hsum.eventually_lt_const hε).exists
  refine ⟨c n - t n • d, (hc n).sub (hd.smul _), ?_, lt_of_le_of_lt ?_ hn⟩
  · rw [pairing_trigPoly_sub_smul (h.memHardy.memLp.integrable hp), hd1, mul_one]
    exact sub_self _
  · have : f - trigPoly (c n - t n • d) = (f - trigPoly (c n)) + t n • trigPoly d := by
      rw [trigPoly_sub_smul]; abel
    rw [this, ← eLpNorm_const_smul]
    exact eLpNorm_add_le hp

/-- At a Hilbert point `φ` in `H^p(𝕋^d)` and for `f ∈ H^p(𝕋^d) ∩ H²(𝕋^d)`, the relation
`⟨f, φ⟩ = 0` is the usual one, for all `p ≥ 1`. -/
theorem IsHilbertPoint.isOrthogonal_iff_pairing (hp : 1 ≤ p) (h : IsHilbertPoint p φ)
    (hf : MemHardy p f) (hf2 : MemHardy 2 f) : IsOrthogonal p f φ ↔ pairing f φ = 0 := by
  rcases eq_or_ne p ∞ with hpt | hpt
  · have h2 : (2 : ℝ≥0∞) ≤ p := hpt ▸ le_top
    exact ⟨fun H ↦ H.1 h2, fun H ↦ ⟨fun _ ↦ H, fun h' ↦ absurd h2 h'.not_ge⟩⟩
  set q := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
  have hψ : MemLp (dualFun p.toReal φ) q (haarT ι) := memLp_dualFun hpt h.memHardy.memLp
  obtain ⟨l, hl, hP⟩ := (theorem_2_2_a hp hpt h.memHardy h.ne_zero).1 h
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [h.isOrthogonal_iff hp hpt hf,
    hP.pairing_eq hpt hψ ((h.memHardy_two hp).memLp.const_mul _) hf hf2,
    pairing_const_mul_right, Complex.conj_ofReal, mul_eq_zero, or_iff_right hl0]

/-- The norm (2.1) as a supremum over `H^p(𝕋^d)`, if `φ ∈ L^q(𝕋^d)`, `1/p + 1/q = 1`. -/
theorem dualNorm_eq_iSup_memHardy {q : ℝ≥0∞} [p.HolderConjugate q] (hφ : MemLp φ q (haarT ι)) :
    dualNorm p φ = ⨆ (g : (ι → Circle) → ℂ) (_ : MemHardy p g),
      ‖pairing g φ‖ₑ / eLpNorm g p (haarT ι) := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine le_antisymm (iSup₂_le fun c hc ↦ le_iSup₂ (f := fun (g : (ι → Circle) → ℂ)
    (_ : MemHardy p g) ↦ ‖pairing g φ‖ₑ / eLpNorm g p (haarT ι)) (trigPoly c)
    (memHardy_trigPoly hc p)) (iSup₂_le fun g hg ↦ ENNReal.div_le_of_le_mul ?_)
  by_cases h0 : eLpNorm g p (haarT ι) = 0
  · rw [pairing_eq_zero_of_eLpNorm_eq_zero hp0 h0, eNorm_zero]
    exact zero_le
  rcases eq_or_ne (dualNorm p φ) ∞ with hD | -
  · rw [hD, ENNReal.top_mul h0]
    exact le_top
  obtain ⟨c, hc, ht⟩ := (hg.mono_exponent hp).exists_tendsto
  have hle : ∀ n, ‖pairing (trigPoly (c n)) φ‖ₑ ≤ dualNorm p φ * eLpNorm g p (haarT ι) :=
    fun n ↦ (eNorm_pairing_trigPoly_le hp0 (hc n)).trans
      (mul_le_mul_right ((ht p hp hg.memLp).1 n) _)
  rcases eq_or_ne p ∞ with hpt | hpt
  swap
  · exact le_of_tendsto' (tendsto_pairing (q := q)
      (fun n ↦ (memHardy_trigPoly (hc n) p).memLp) ((ht p hp hg.memLp).2 hpt) hφ).eNorm hle
  have hφ1 : Integrable φ (haarT ι) := hφ.integrable (ENNReal.HolderConjugate.one_le q p)
  have hg1 : MemLp g 1 (haarT ι) := hg.memLp.mono_exponent hp
  have hL1 : Tendsto (fun n ↦ eLpNorm (trigPoly (c n) - g) 1 (haarT ι)) atTop (𝓝 0) := by
    refine ((ht 1 le_rfl hg1).2 ENNReal.one_ne_top).congr fun n ↦ ?_
    rw [eLpNorm_sub_comm]
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have htop : eLpNorm g ∞ (haarT ι) ≠ ∞ := (hpt ▸ hg.memLp).eLpNorm_lt_top.ne
  have hbd : ∀ n z, ‖trigPoly (c n) z‖ ≤ (eLpNorm g ∞ (haarT ι)).toReal := by
    intro n z
    have h1 := (enorm_le_eLpNorm_top (continuous_trigPoly (c n)) z).trans
      ((ht ∞ le_top (hpt ▸ hg.memLp)).1 n)
    simpa using ENNReal.toReal_mono htop h1
  have hlim : Tendsto (fun n ↦ pairing (trigPoly (c (ns n))) φ) atTop (𝓝 (pairing g φ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ (eLpNorm g ∞ (haarT ι)).toReal * ‖φ z‖)
      (fun n ↦ (integrable_trigPoly_mul_conj hφ1 _).aestronglyMeasurable)
      (hφ1.norm.const_mul _) (fun n ↦ .of_forall fun z ↦ ?_) ?_
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hbd _ _) (norm_nonneg _)
    · filter_upwards [hae] with z hz
      exact hz.mul_const _
  exact le_of_tendsto' hlim.eNorm fun n ↦ hle _

/-- It is enough to have (1.1) for the functions of `H^p ∩ H²`. -/
lemma isHilbertPoint_of_forall_memHardy_two (hp : 1 ≤ p) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0)
    (H : ∀ f, MemHardy p f → MemHardy 2 f → pairing f φ = 0 →
      eLpNorm φ p (haarT ι) ≤ eLpNorm (φ + f) p (haarT ι)) : IsHilbertPoint p φ := by
  rcases le_or_gt 2 p with h2 | h2
  · exact ⟨hφ, h0, fun f hf hort ↦ H f hf (hf.mono_exponent h2) (hort.1 h2)⟩
  exact isHilbertPoint_of_lt_two hp h2 hφ h0 fun c hc hc0 ↦
    H _ (memHardy_trigPoly hc p) (memHardy_trigPoly hc 2) hc0

/-- The pairing on `L²` is additive in the first function. -/
private theorem pairing_add_left {g h k : (ι → Circle) → ℂ} (hg : MemLp g 2 (haarT ι))
    (hh : MemLp h 2 (haarT ι)) (hk : MemLp k 2 (haarT ι)) :
    pairing (g + h) k = pairing g k + pairing h k := by
  simp only [pairing, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_conj (p := 2) (q := 2) hg hk)
    (integrable_mul_conj (p := 2) (q := 2) hh hk)

/-- `⟨φ, φ⟩ ≠ 0` if `φ ∈ L²` is not zero a.e. -/
private theorem pairing_self_ne_zero (hφ : MemLp φ 2 (haarT ι)) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    pairing φ φ ≠ 0 := by
  have := integral_norm_rpow_pos two_ne_zero ENNReal.ofNat_ne_top hφ h0
  rw [pairing_self_eq]
  exact_mod_cast (show (0 : ℝ) < ∫ z, ‖φ z‖ ^ 2 ∂haarT ι by simpa using this).ne'

/-- **Theorem 2.2 (b).** For `1 ≤ p ≤ ∞`, a nontrivial `φ ∈ H^p(𝕋^d) ∩ H²(𝕋^d)` is a Hilbert point
in `H^p(𝕋^d)` if and only if `‖φ‖_{H^p} ‖φ‖_{(H^p)*} = ‖φ‖_{H²}²`. -/
theorem theorem_2_2_b (hp : 1 ≤ p) (hφ : MemHardy p φ) (hφ2 : MemHardy 2 φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔
      eLpNorm φ p (haarT ι) * dualNorm p φ = eLpNorm φ 2 (haarT ι) ^ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set a := eLpNorm φ p (haarT ι) with ha
  set B := eLpNorm φ 2 (haarT ι) ^ 2
  have haP : B = ‖pairing φ φ‖ₑ := eLpNorm_two_sq hφ2.memLp
  have hP0 := pairing_self_ne_zero hφ2.memLp h0
  have hat : a ≠ ∞ := hφ.memLp.eLpNorm_lt_top.ne
  have ha0 : a ≠ 0 := fun h ↦ h0 ((eLpNorm_eq_zero_iff hp0).1 h)
  have hB0 : B ≠ 0 := by rw [haP]; simpa using hP0
  have hBt : B ≠ ∞ := by rw [haP]; exact eNorm_ne_top
  constructor
  · intro H
    refine le_antisymm ?_ ?_
    swap
    · rw [haP, mul_comm]
      exact eNorm_pairing_le_dualNorm_two hp hφ2.memLp hφ hφ2
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl ha0) (.inl hat)]
    refine iSup₂_le fun c hc ↦ ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl ha0) (.inl hat)]
    set g := trigPoly c
    set t := pairing g φ with ht
    rcases eq_or_ne t 0 with h | h
    · simp [h]
    set s := t / pairing φ φ with hs
    have hs0 : s ≠ 0 := div_ne_zero h hP0
    have hgp : MemHardy p g := memHardy_trigPoly hc p
    have hg2 : MemHardy 2 g := memHardy_trigPoly hc 2
    set k : (ι → Circle) → ℂ := fun z ↦ s⁻¹ * (g z + -s * φ z) with hk
    have hkp : MemHardy p k := (hgp.add hp (hφ.const_mul _)).const_mul _
    have hk2 : MemHardy 2 k := (hg2.add one_le_two (hφ2.const_mul _)).const_mul _
    have hk0 : pairing k φ = 0 := by
      have h1 : pairing (g + fun z ↦ -s * φ z) φ = 0 := by
        rw [pairing_add_left hg2.memLp (hφ2.memLp.const_mul _) hφ2.memLp,
          pairing_const_mul_left, ← ht, hs, neg_mul, div_mul_cancel₀ _ hP0, add_neg_cancel]
      rw [hk, pairing_const_mul_left]
      exact mul_eq_zero_of_right _ h1
    have h1 := H.norm_le k hkp ((H.isOrthogonal_iff_pairing hp hkp hk2).2 hk0)
    have h2 : φ + k = s⁻¹ • g := by
      funext z
      simp only [hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [h2, eLpNorm_const_smul, eNorm_inv hs0, ← ha] at h1
    rw [← ENNReal.mul_le_iff_le_inv (by simpa using hs0) eNorm_ne_top] at h1
    have h3 : t = s * pairing φ φ := (div_mul_cancel₀ _ hP0).symm
    rw [h3, eNorm_mul, ← haP, mul_right_comm, mul_comm B]
    exact mul_le_mul_left h1 _
  · intro H
    refine isHilbertPoint_of_forall_memHardy_two hp hφ h0 fun f hf hf2 hf0 ↦ ?_
    have hsum : MemHardy p (φ + f) := hφ.add hp hf
    have h1 := eNorm_pairing_le_dualNorm_two hp hφ2.memLp hsum (hφ2.add one_le_two hf2)
    rw [pairing_add_left hφ2.memLp hf2.memLp hφ2.memLp, hf0, add_zero, ← haP] at h1
    refine (ENNReal.mul_le_mul_iff_right hB0 hBt).1 ?_
    calc B * a ≤ dualNorm p φ * eLpNorm (φ + f) p (haarT ι) * a := mul_le_mul_left h1 _
      _ = B * eLpNorm (φ + f) p (haarT ι) := by rw [← H]; ring

/-- **Corollary 2.3.** A nontrivial `φ ∈ H^p(𝕋^d)`, `1 ≤ p ≤ ∞`, is a Hilbert point in `H^p(𝕋^d)` if
and only if it is in `H²(𝕋^d) ∩ (H^p(𝕋^d))*` and the orthogonal projection
`P_φ f = ⟨f, φ⟩ / ‖φ‖₂² φ` is a contraction of `H^p(𝕋^d)`. The contraction is stated on
`H^p(𝕋^d) ∩ H²(𝕋^d)`, where the integral `⟨f, φ⟩` converges; this is `H^p(𝕋^d)` if `p ≥ 2` and it is
dense in it if `p < 2`. -/
theorem corollary_2_3 (hp : 1 ≤ p) (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsHilbertPoint p φ ↔ MemHardy 2 φ ∧ dualNorm p φ < ∞ ∧
      ∀ f, MemHardy p f → MemHardy 2 f →
        eLpNorm (lineProj φ f) p (haarT ι) ≤ eLpNorm f p (haarT ι) := by
  have hproj : ∀ f : (ι → Circle) → ℂ, lineProj φ f = (pairing f φ / pairing φ φ) • φ :=
    fun f ↦ rfl
  constructor
  · intro H
    have hφ2 := H.memHardy_two hp
    have hD := H.dualNorm_lt_top hp
    refine ⟨hφ2, hD, fun f hf hf2 ↦ ?_⟩
    have hP0 := pairing_self_ne_zero hφ2.memLp h0
    have h22 := (theorem_2_2_b hp hφ hφ2 h0).1 H
    rw [eLpNorm_two_sq hφ2.memLp] at h22
    have h1 := eNorm_pairing_le_dualNorm_two hp hφ2.memLp hf hf2
    rw [hproj, eLpNorm_const_smul, div_eq_mul_inv, eNorm_mul, eNorm_inv hP0, mul_right_comm,
      ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
    rw [← h22]
    ring
  · rintro ⟨hφ2, -, H⟩
    refine isHilbertPoint_of_forall_memHardy_two hp hφ h0 fun f hf hf2 hf0 ↦ ?_
    have hP0 := pairing_self_ne_zero hφ2.memLp h0
    have h1 := H (φ + f) (hφ.add hp hf) (hφ2.add one_le_two hf2)
    rwa [hproj, pairing_add_left hφ2.memLp hf2.memLp hφ2.memLp, hf0, add_zero,
      div_self hP0, one_smul] at h1

/-- All the nontrivial functions of `H²(𝕋^d)` are Hilbert points in `H²(𝕋^d)`. -/
theorem isHilbertPoint_two_iff : IsHilbertPoint 2 φ ↔ MemHardy 2 φ ∧ ¬ φ =ᵐ[haarT ι] 0 := by
  refine ⟨fun h ↦ ⟨h.memHardy, h.ne_zero⟩, fun ⟨hφ, h0⟩ ↦
    (theorem_2_2_a one_le_two ENNReal.ofNat_ne_top hφ h0).2 ⟨1, one_pos, ?_⟩⟩
  have h1 : dualFun (2 : ℝ≥0∞).toReal φ = φ := by
    funext z
    simp [dualFun]
  have hint : Integrable φ (haarT ι) := hφ.memLp.integrable one_le_two
  simp only [h1, Complex.ofReal_one, one_mul]
  refine ⟨hint, hint, funext fun α ↦ ?_⟩
  by_cases hα : α ∈ cone ι
  · rw [indicator_of_mem hα]
  · rw [indicator_of_notMem hα, hφ.coeff_eq_zero α hα]

/-- The limit `p → ∞` in (1.1): a function of `H^∞(𝕋^d)` that is a Hilbert point in `H^p(𝕋^d)` for
all large `p < ∞` is a Hilbert point in `H^∞(𝕋^d)`. -/
theorem isHilbertPoint_top_of_eventually (hφ : MemHardy ∞ φ)
    (h : ∀ᶠ n : ℕ in atTop, IsHilbertPoint n φ) : IsHilbertPoint ∞ φ := by
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨hφ, hn.ne_zero, fun f hf hort ↦ ?_⟩
  have h0 : pairing f φ = 0 := hort.1 le_top
  refine le_of_tendsto_of_tendsto (tendsto_eLpNorm_atTop φ) (tendsto_eLpNorm_atTop (φ + f)) ?_
  filter_upwards [h, eventually_ge_atTop 2] with n hn h2
  have h2' : (2 : ℝ≥0∞) ≤ n := by exact_mod_cast h2
  exact hn.norm_le f (hf.mono_exponent le_top)
    ⟨fun _ ↦ h0, fun h' ↦ absurd h2' h'.not_ge⟩

/-- **Corollary 2.5.** If `φ = C I` with a constant `C ≠ 0` and an inner function `I`, then `φ` is a
Hilbert point in `H^p(𝕋^d)` for every `1 ≤ p ≤ ∞`. -/
theorem corollary_2_5 {I : (ι → Circle) → ℂ} (hI : IsInner I) {C : ℂ} (hC : C ≠ 0) (hp : 1 ≤ p) :
    IsHilbertPoint p fun z ↦ C * I z := by
  have hφtop : MemHardy ∞ fun z ↦ C * I z := hI.memHardy.const_mul C
  have h0 : ¬ (fun z ↦ C * I z) =ᵐ[haarT ι] 0 := fun h ↦ by
    have : ∀ᵐ _z ∂haarT ι, False := by
      filter_upwards [h, hI.norm_eq_one] with z h1 h2
      have h3 : I z = 0 := (mul_eq_zero.1 h1).resolve_left hC
      rw [h3, norm_zero] at h2
      exact zero_ne_one h2
    exact (IsProbabilityMeasure.ne_zero (haarT ι))
      (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 this))
  have key : ∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ → IsHilbertPoint r fun z ↦ C * I z := by
    intro r hr hrt
    have hφ : MemHardy r fun z ↦ C * I z := hφtop.mono_exponent le_top
    set l : ℝ := ‖C‖ ^ (r.toReal - 2)
    have hae : dualFun r.toReal (fun z ↦ C * I z) =ᵐ[haarT ι] fun z ↦ l * (C * I z) := by
      filter_upwards [hI.norm_eq_one] with z hz
      rw [dualFun, norm_mul, hz, mul_one]
    have hint : Integrable (fun z ↦ (l : ℂ) * (C * I z)) (haarT ι) :=
      (hφ.memLp.integrable hr).const_mul _
    refine (theorem_2_2_a hr hrt hφ h0).2
      ⟨l, Real.rpow_pos_of_pos (norm_pos_iff.2 hC) _, hint.congr hae.symm, hint, ?_⟩
    rw [coeff_congr hae]
    funext α
    by_cases hα : α ∈ cone ι
    · rw [indicator_of_mem hα]
    · rw [indicator_of_notMem hα]
      exact ((hφ.const_mul (l : ℂ)).coeff_eq_zero α hα)
  rcases eq_or_ne p ∞ with hpt | hpt
  swap
  · exact key p hp hpt
  rw [hpt]
  refine isHilbertPoint_top_of_eventually hφtop ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact key n (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

end HilbertPoints
