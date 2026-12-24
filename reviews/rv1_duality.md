# Review rv1: Sections 1 (definitions) and 2, Theorem 1.1

Reviewed: `HilbertPoints/{Defs,Basic,Duality,Hyperplane,OneVariable}.lean`, `blueprint/A_basics.md`, `blueprint/B_duality.md`, `NOTEBOOK.md` (A1, B5, B6, B19, C2), at commit d574417, against the PDF (pp. 131–140). In `Torus/*` only the statements of the quoted lemmas.
Lean checks: `scratch/rv1/{A,B,D}.lean` (they use the `sorry`ed scaffold where said).

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` | Accept. Faithful, no harmful junk value found. |
| `Basic` | Accept. All statements true. Three removable hypotheses (minor, optional). |
| `Duality` | Accept. All statements true and faithful; the written proofs are complete. |
| `Hyperplane` | Accept after one change (finding 1, major): the hypothesis `1 < p` is not used. |
| `OneVariable` | Accept. True; the proof is correct; one step should be written out (finding 3). |
| `A_basics.md`, `B_duality.md` | Correct. Small edits (findings 3–5). |
| `NOTEBOOK.md` | A1 must be made precise (finding 2); some entries are missing (findings 6–9). |

No blocker. One major.

## Major

**1. `existsUnique_isSupportingHyperplane`, `corollary_2_4` (`Hyperplane`): `(hp : 1 < p)` is unused.** The document's proof uses only Lemma 2.1, `memLp_dualFun`, `pairing_dualFun`, `isOrthogonal_iff` and `isOrthogonal_iff_pairing`, and all of them hold for `p = 1` (there `φ ≠ 0` a.e. by `MemHardy.ae_ne_zero`, inside Lemma 2.1).
So both statements are true for `1 ≤ p < ∞`; `1 ≤ p` is already `[Fact (1 ≤ p)]`. An implementer following the document gets the `unusedVariables` warning (checked: the linter reports such a hypothesis) and by `GUIDE_impl` must stop.
Checked in Lean without `hp`: existence and uniqueness (`exu` in `B.lean`, complete relative to `Basic` and `lemma_2_1`), and Corollary 2.4 (`cor24'` in `A.lean`, relative to `Duality` and to `f ∈ T ↔ ⟨f,ψ⟩ = 0`, which is what `exu` proves).
*Fix:*
```lean
theorem existsUnique_isSupportingHyperplane [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hφ : MemHardy p φ) (h0 : ¬ φ =ᵐ[haarT ι] 0) : …
theorem corollary_2_4 [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hφ : MemHardy p φ) …
```
Docstrings: "for `1 ≤ p < ∞` (the paper has `1 < p < ∞`)". Regenerate `HilbertPointsChallenge.lean`, which repeats both statements (lines 895 and 909). Add to `NOTEBOOK.md`: Corollary 2.4 holds also for `p = 1`.

## Minor

**2. `NOTEBOOK.md` A1 is imprecise in two points.** (i) In the paper `ψ := P(|φ|^{p-2}φ)`, not `|φ|^{p-2}φ`; with the second function the decomposition would leave `H^p`. (ii) The gap exists only for `1 ≤ p < 2`. For `p > 2` the roles are reversed: `f = ⟨f,φ⟩φ/‖φ‖₂² + h` with `⟨h,φ⟩ = 0`, so `h ∈ Y` by the definition of `Y` (and density), and the argument of the paper is correct.
*Fix:* "p. 137, Theorem 2.2 (a), necessity, `1 ≤ p < 2`. … the paper decomposes `f = ⟨f,ψ⟩ψ/‖ψ‖² + h`, `ψ = P(|φ|^{p-2}φ)`, … For `p > 2` the roles are reversed and the step is correct. The repair is the same for all `p`." The same in `B_duality.md`, line 13.

**3. `B_duality.md`, `exists_memHardy_exp`: `|Re h_N| = |ν_N * v| ≤ K` needs an argument.** `Re h = v` only a.e. and `ν_N` is an arbitrary probability measure, so one cannot replace `h` by `v` inside `∫ h(ζz) dν_N(ζ)` for a fixed `z`; `average_congr_ae` is private in `Torus/Average`.
*Fix:* add "Replace first `h` by `v + i Im h`, which is equal to `h` a.e.; then `Re h = v` everywhere, and `|Re ∫ h(ζz) dν_N(ζ)| ≤ K` for every `z` (also when the integral diverges and has the value `0`)." Checked: `re_average` in `D.lean`.

**4. `B_duality.md`, Lemma 2.1:** "The conjugation of the integral changes the order of the pairing" is wrong there. `pairing (dualFun p.toReal φ) f` is literally the integral in `shapiro`. The conjugation is needed where `⟨f, ψ⟩` is used: Theorem 2.2 (a), `isOrthogonal_iff`, `Hyperplane`. *Fix:* move the sentence to Theorem 2.2 (a).

**5. Documents, small.** (i) `A_basics.md`, line 9: `exists_average_tendsto` now exists (d574417) with the content described; write "added" instead of "is needed". (ii) Theorem 2.2 (b), sufficiency: "approximation in `L²` and, if `p < ∞`, in `L^p`": only `L²` convergence and `‖g_N‖_p ≤ ‖g‖_p` are used, for every `p`; the distinction can be deleted.
(iii) `theorem_1_1` needs that `IsHilbertPoint` is stable under equality a.e.; no such lemma is in the scaffold. Name it in the document, for instance `theorem IsHilbertPoint.congr_ae (h : IsHilbertPoint p φ) (e : φ =ᵐ[haarT ι] ψ) : IsHilbertPoint p ψ` in `Duality`.
(iv) The step "for `p < 2` it is enough to have `‖φ‖_p ≤ ‖φ + g‖_p` for the analytic polynomials `g` with `⟨g,φ⟩ = 0`" is used in 2.2 (b), 2.3 and 2.4: make it one lemma.

**6. Missing in `NOTEBOOK.md`, p. 138.** "`T_p` is well defined because `H^p(𝕋^d)` is uniformly convex": the uniqueness of the supporting hyperplane at a point of the sphere is smoothness of the norm, not convexity. For `1 < p < ∞` the space is also uniformly smooth, so the conclusion is right. (Lemma 2.1 gives it directly, for `p = 1` too.)

**7. Missing in `NOTEBOOK.md`, Corollary 2.4, p. 138:** `φ` must be nontrivial (as in item 11). For `φ = 0` the ball `B_p` is a point and `T_p` is not defined. Lean has `h0`.

**8. Missing in `NOTEBOOK.md`, p. 138, reformulation of Corollary 2.3.** "*the* projection from `H^p` to `span{φ}`": for `p = ∞` a contractive projection onto a line is not unique. For `φ = 1`, `f ↦ f(0)` and `f ↦ f(1/2)` (Poisson extension) are both contractive on `H^∞(𝕋)`. Read: "a contractive projection from `H^p(𝕋^d)` onto `span{φ}` coincides with …". This remark is not formalized; add it to "Not formalized" in `README.md` (it is a restatement of `corollary_2_3`).

**9. `NOTEBOOK.md` C2 should give the second reason for the change of argument (p. 140).** The derivative at `η = 0` under the integral sign is not justified in the paper. `arg E` is the conjugate function of `log|E| ∈ L¹`, which is only in weak `L¹`, and `|E|² arg E` need not be integrable.
Example: `log|E| = -1/(t log² t)` for small `t > 0` and `0` for `t < 0`; then `|arg E| ≳ 1/(|t| log(1/|t|))` for `t < 0`, where `|E| = 1`. The formula is still true, because `m{|arg E| > s} = o(1/s)`, but this must be said. With the truncation, `h ∈ L²` and dominated convergence is enough. *Fix:* add this to C2, or as an item of part A.

**10. Also for `NOTEBOOK.md` B6:** (1.3) defines `P` on `L²`, but for `p > 2` it is applied to `|φ|^{p-2}φ ∈ L^q`, `q < 2`. Lean uses the Fourier coefficients (`IsRieszProj`); `A_basics.md` says it, the notebook does not.

**11. A remark of the paper without a Lean statement (p. 136, after Theorem 2.2).** If `φ ∈ H^p ∖ H²`, `1 ≤ p < 2`, the identity of (b) reads `∞ = ∞`, so `φ ∈ H²` cannot be dropped. One line from `memHardy_two_of_dualNorm_lt_top` (checked in `D.lean`). Optional addition to `Duality`:
```lean
theorem dualNorm_eq_top (hp : 1 ≤ p) (hφ : MemHardy p φ) (h2 : ¬ MemHardy 2 φ) : dualNorm p φ = ∞
```

**12. Removable hypotheses, optional** (the natural proofs use them, so there is no linter problem). In this Mathlib `eLpNorm f p μ = ∞` if `f` is not a.e. strongly measurable, hence:
- `tendsto_pairing`: `hf` follows from `hF` and `h` (`tendsto_pairing'` in `D.lean`);
- `tendsto_eLpNorm_atTop`: `hf` can be dropped, both sides are `∞` (`top'` in `A.lean`);
- `IsRieszProj.pairing_eq`: `hpt` can be dropped; for `p = ∞`, `ψ ∈ L¹`, use the argument of `dualNorm_eq_iSup_memHardy`;
- `isHilbertPoint_top_of_eventually`: `∃ᶠ n` instead of `∀ᶠ n` is enough (`freq` in `A.lean`).

## What was checked and found correct

- **`Defs`.** `IsOrthogonal` is the convention of p. 132, with analytic polynomials. `dualNorm`: `0/0 = 0` in `ℝ≥0∞`, the denominator is `0` only for the zero polynomial and never `∞`. `dualFun` at the zeros of `φ` is `0` for every `p`, also `p = 1` and `p = 2` (`0^0 · 0`).
 `lineProj` with `φ ∉ L²` is junk (`x/0`), but `corollary_2_3` has `MemHardy 2 φ` as a conjunct. `IsInner`, `areaD`, `linAt`, `radialMean`, `step`, `cubicCoeff` agree with pp. 132–133, (3.2), (4.1), (6.1). `ι = ∅` gives no counterexample.
- **`Basic`.** Each statement for `p = 0, 1, ∞`. `mul_trigPoly` and `add` need `1 ≤ p` for integrability. `pairing_dualFun` is true for non-measurable `φ`; it fails for `p = 0, ∞`, which are excluded.
- **Lemma 2.1:** the paper needs `Y` closed, Lean does not; true.
- **Theorem 2.2 (a):** the repair of ⇒ was checked line by line, including the conjugate in `ψ̂(α) = ā φ̂(α)`, `a ≠ 0` before `φ ∈ H²` for `p < 2`, and `p = 1` with `ψ ∈ L^∞`.
- **Theorem 2.2 (b):** true with `dualNorm = ∞` allowed (then the left side is `∞` and the right side finite). `hφ2` and `h0` are necessary.
- **Corollary 2.3:** the contraction on `H^p ∩ H²` is the right reading for `p < 2`. `dualNorm p φ < ∞` follows from the contraction, but it is in the paper's statement: keep it.
- **`isHilbertPoint_top_of_eventually`:** `hφ : MemHardy ∞ φ` is necessary.
- **`IsSupportingHyperplane`:** `isClosed` follows from the other two fields when `φ ∈ H^p` is nontrivial; harmless and faithful, keep it.
- **Theorem 1.1.** `p < ∞`: `l|φ|² = |φ|^p` a.e. and `φ ≠ 0` a.e. (needed: otherwise `|φ| ∈ {0, l^{1/(p-2)}}` only). `p = ∞`: `|f_η| = |φ|e^{ηv} ≤ M` for `0 < η ≤ 1`, the sign of the inequality, the domination `|h|e^{|v|}|φ|² ∈ L¹`, and `ĥ = 2v̂` on `n > 0`, `v̂(0)` at `0` are right.
- **`Torus/*`.** `ae_eq_of_coeff_eq`, `coeff_trigPoly`, `integral_norm_sq_trigPoly`, `exists_trigPoly_tendsto`, `exists_average_tendsto`, `isContractiveLp_two`, `MemHardy.ae_ne_zero` (countable `ι`), `shapiro`, `IsCoset.isContractiveLp`, `example_2_2`, `measurePreserving_monoMap`, `exists_fejer`, `hardySubmodule`, `coeff_congr` exist and say what is claimed.
 The folder contains no `sorry`; `#print axioms` on `shapiro`, `MemHardy.ae_ne_zero`, `exists_average_tendsto`, `isContractiveLp_two`, `ae_eq_of_coeff_eq` gives only the three standard axioms.
- **Errata 5, 6, 19** agree with the PDF. All numbered results of Section 2 and Theorem 1.1 have a Lean statement.
