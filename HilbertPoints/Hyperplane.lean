/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HilbertPoints.Duality

/-!
# Supporting hyperplanes

Corollary 2.4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace HilbertPoints

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {φ : (ι → Circle) → ℂ}

/-- `T` is (the direction of) a supporting hyperplane at `φ` to the ball
`B_p = {f ∈ H^p(𝕋^d) : ‖f‖_p ≤ ‖φ‖_p}` of (1.2): `T` is a closed subspace of codimension one, and
the hyperplane `φ + T` does not meet the interior of `B_p`. -/
structure IsSupportingHyperplane [Fact (1 ≤ p)] (φ : (ι → Circle) → ℂ)
    (T : Submodule ℂ (hardySubmodule ι p)) : Prop where
  /-- The subspace is closed. -/
  isClosed : IsClosed (T : Set (hardySubmodule ι p))
  /-- The subspace has codimension one. -/
  isCoatom : IsCoatom T
  /-- The hyperplane does not meet the interior of the ball. -/
  norm_le : ∀ f ∈ T, eLpNorm φ p (haarT ι) ≤
    eLpNorm (φ + ⇑(f : Lp ℂ p (haarT ι))) p (haarT ι)

/-- The class in `L^p` of a function of `H^p`. -/
@[expose] def MemHardy.toHardy [Fact (1 ≤ p)] {f : (ι → Circle) → ℂ} (hf : MemHardy p f) :
    hardySubmodule ι p :=
  ⟨hf.memLp.toLp f, fun α hα ↦ by
    rw [coeff_congr hf.memLp.coeFn_toLp]; exact hf.coeff_eq_zero α hα⟩

/-- The functional `f ↦ ⟨f, |φ|^{p-2} φ⟩` on `H^p(𝕋^d)`. -/
private def pairingDualFun [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ) :
    hardySubmodule ι p →ₗ[ℂ] ℂ :=
  have : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent Fact.out
  have hint : ∀ g : Lp ℂ p (haarT ι),
      Integrable (fun z ↦ g z * conj (dualFun p.toReal φ z)) (haarT ι) := fun g ↦
    integrable_mul_conj (Lp.memLp g)
      (memLp_dualFun (q := ENNReal.conjExponent p) hpt hφ.memLp)
  { toFun := fun f ↦ pairing (f : Lp ℂ p (haarT ι)) (dualFun p.toReal φ)
    map_add' := fun f g ↦ by
      simp only [pairing, Submodule.coe_add]
      rw [← integral_add (hint _) (hint _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (f : Lp ℂ p (haarT ι)) g] with z hz
      rw [hz, Pi.add_apply, add_mul]
    map_smul' := fun a f ↦ by
      simp only [pairing, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul a (f : Lp ℂ p (haarT ι))] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc] }

/-- The functional does not vanish at `φ`, since `⟨φ, |φ|^{p-2} φ⟩ = ‖φ‖_p^p`. -/
private theorem pairingDualFun_ne_zero [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) : pairingDualFun hpt hφ ≠ 0 := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  intro h
  have h1 : pairing hφ.toHardy.val (dualFun p.toReal φ) = 0 := LinearMap.congr_fun h hφ.toHardy
  have h2 : pairing hφ.toHardy.val (dualFun p.toReal φ) = pairing φ (dualFun p.toReal φ) :=
    integral_congr_ae (by
      filter_upwards [hφ.memLp.coeFn_toLp] with z hz
      rw [← hz]; rfl)
  rw [h2, pairing_dualFun hp hpt] at h1
  have h3 : ∫ z, ‖φ z‖ ^ p.toReal ∂haarT ι = 0 := by exact_mod_cast h1
  refine h0 ?_
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity)
    (hφ.memLp.integrable_norm_rpow hp0 hpt)] at h3
  filter_upwards [h3] with z hz
  exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _)
    (ENNReal.toReal_pos hp0 hpt).ne').1 hz)

/-- The kernel of the functional is closed. -/
private theorem isClosed_ker_pairingDualFun [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ) :
    IsClosed (LinearMap.ker (pairingDualFun hpt hφ) : Set (hardySubmodule ι p)) := by
  have := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  refine IsSeqClosed.isClosed fun F g hF hlim ↦ ?_
  have h1 : Tendsto (fun n ↦ eLpNorm ((g : Lp ℂ p (haarT ι)) - (F n : Lp ℂ p (haarT ι)) :
      (ι → Circle) → ℂ) p (haarT ι)) atTop (𝓝 0) := by
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      ((continuous_subtypeVal.tendsto g).comp hlim)
    exact h2.congr fun n ↦ eLpNorm_sub_comm _ _ _ _
  have h3 := tendsto_pairing (fun n ↦ Lp.memLp (F n : Lp ℂ p (haarT ι))) h1
    (memLp_dualFun (q := ENNReal.conjExponent p) hpt hφ.memLp)
  exact tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n ↦ (hF n).symm)

/-- The kernel of the functional is a supporting hyperplane, by Lemma 2.1. -/
private theorem isSupportingHyperplane_ker [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    IsSupportingHyperplane φ (LinearMap.ker (pairingDualFun hpt hφ)) := by
  have hco := LinearMap.isCoatom_ker_of_surjective
    (LinearMap.surjective (pairingDualFun_ne_zero hpt hφ h0))
  refine ⟨isClosed_ker_pairingDualFun hpt hφ, hco, fun f hf ↦ ?_⟩
  refine (lemma_2_1 hpt hφ h0 ((LinearMap.ker (pairingDualFun hpt hφ)).map
    (hardySubmodule ι p).subtype)).2 (fun g hg ↦ ?_) _ (Submodule.mem_map_of_mem hf)
  obtain ⟨g', hg', rfl⟩ := Submodule.mem_map.1 hg
  have h1 : pairing (g' : Lp ℂ p (haarT ι)) (dualFun p.toReal φ) = 0 := hg'
  rw [pairing_swap]
  exact (congrArg conj h1).trans (map_zero _)

/-- The supporting hyperplanes at `φ` are the zeros of `f ↦ ⟨f, |φ|^{p-2} φ⟩`, and there is one. -/
private theorem exists_hyperplane [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (h0 : ¬ φ =ᵐ[haarT ι] 0) : ∃ K : Submodule ℂ (hardySubmodule ι p),
      IsSupportingHyperplane φ K ∧
      (∀ f : hardySubmodule ι p, f ∈ K ↔ pairing (f : Lp ℂ p (haarT ι)) (dualFun p.toReal φ) = 0) ∧
      ∀ T, IsSupportingHyperplane φ T → T = K := by
  have hsupp := isSupportingHyperplane_ker hpt hφ h0
  refine ⟨_, hsupp, fun f ↦ Iff.rfl, fun T hT ↦ ?_⟩
  have hle : T ≤ LinearMap.ker (pairingDualFun hpt hφ) := by
    intro f hf
    have h1 := (lemma_2_1 hpt hφ h0 (T.map (hardySubmodule ι p).subtype)).1 (fun g hg ↦ by
      obtain ⟨g', hg', rfl⟩ := Submodule.mem_map.1 hg
      exact hT.norm_le g' hg') _ (Submodule.mem_map_of_mem hf)
    rw [pairing_swap] at h1
    exact (map_eq_zero _).1 h1
  rcases (hT.isCoatom.le_iff).1 hle with h | h
  · exact absurd h hsupp.isCoatom.1
  · exact h.symm

/-- The supporting hyperplane `T_p` is well defined for `1 ≤ p < ∞` (the paper has `1 < p < ∞`). -/
theorem existsUnique_isSupportingHyperplane [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) :
    ∃! T : Submodule ℂ (hardySubmodule ι p), IsSupportingHyperplane φ T := by
  obtain ⟨K, hK, -, huniq⟩ := exists_hyperplane hpt hφ h0
  exact ⟨K, hK, huniq⟩

/-- **Corollary 2.4.** Let `1 ≤ p < ∞` (the paper has `1 < p < ∞`) and let
`φ ∈ H²(𝕋^d) ∩ H^p(𝕋^d)` be nontrivial, with supporting hyperplanes `T_p` and `T_2`. Then
`φ` is a Hilbert point in `H^p(𝕋^d)` if and only if `T_p ∩ H²(𝕋^d) = T_2 ∩ H^p(𝕋^d)`. -/
theorem corollary_2_4 [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ)
    (hφ2 : MemHardy 2 φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) {Tp : Submodule ℂ (hardySubmodule ι p)}
    {T2 : Submodule ℂ (hardySubmodule ι 2)} (hTp : IsSupportingHyperplane φ Tp)
    (hT2 : IsSupportingHyperplane φ T2) :
    IsHilbertPoint p φ ↔ ∀ (f : (ι → Circle) → ℂ) (hf : MemHardy p f) (hf2 : MemHardy 2 f),
      hf.toHardy ∈ Tp ↔ hf2.toHardy ∈ T2 := by
  have hp : 1 ≤ p := Fact.out
  have hcongr : ∀ {r : ℝ≥0∞} {f g : (ι → Circle) → ℂ} (hf : MemLp f r (haarT ι)),
      pairing (hf.toLp f) g = pairing f g := fun hf ↦ integral_congr_ae (by
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz])
  have hmemp : ∀ (f : (ι → Circle) → ℂ) (hf : MemHardy p f),
      hf.toHardy ∈ Tp ↔ pairing f (dualFun p.toReal φ) = 0 := by
    intro f hf
    obtain ⟨K, -, hK, huniq⟩ := exists_hyperplane hpt hφ h0
    rw [huniq Tp hTp, hK, ← hcongr hf.memLp]
    rfl
  have h22 : dualFun (2 : ℝ≥0∞).toReal φ = φ := by
    funext z
    simp [dualFun]
  have hmem2 : ∀ (f : (ι → Circle) → ℂ) (hf : MemHardy 2 f),
      hf.toHardy ∈ T2 ↔ pairing f φ = 0 := by
    intro f hf
    obtain ⟨K, -, hK, huniq⟩ := exists_hyperplane ENNReal.ofNat_ne_top hφ2 h0
    rw [huniq T2 hT2, hK, h22, ← hcongr hf.memLp]
    rfl
  constructor
  · intro H f hf hf2
    rw [hmemp f hf, hmem2 f hf2, ← H.isOrthogonal_iff hp hpt hf,
      H.isOrthogonal_iff_pairing hp hf hf2]
  · intro H
    refine isHilbertPoint_of_forall_memHardy_two hp hφ h0 fun f hf hf2 hf0 ↦ ?_
    have h1 := hTp.norm_le _ ((H f hf hf2).2 ((hmem2 f hf2).2 hf0))
    refine h1.trans_eq (eLpNorm_congr_ae ?_)
    filter_upwards [hf.memLp.coeFn_toLp] with z hz
    have hz' : (hf.toHardy : Lp ℂ p (haarT ι)) z = f z := hz
    rw [Pi.add_apply, Pi.add_apply, hz']

end HilbertPoints
