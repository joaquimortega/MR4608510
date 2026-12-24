# Referee report rv2: Section 3 and Lemma 4.1

Scope: `EvenPowers`, `DiscMeans`, `LinearFormula`, `Subharmonic`, `LinearHilbert`, `Circles`; `blueprint/C_linear.md`; NOTEBOOK A2, A4, 7–11, C1, C3. Compared with the printed offprint (pp. 133, 140–148).

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| `EvenPowers` | all true, faithful | complete |
| `DiscMeans` | all true, faithful; (3.8) is missing (M2) | `radialMean_pos` needs a line (m1) |
| `LinearFormula` | all true, faithful; one superfluous instance, which comes from `Defs` (M1) | complete (m2, m3) |
| `Subharmonic` | all true, faithful | complete |
| `LinearHilbert` | all true, faithful | complete, except empty `ι` in one of the two routes (m4) and a step in `isHilbertPoint_sum_pow` (m5) |
| `Circles` | all true, faithful | correct, with one false assertion on a null set (m6) |

**No blocker. Two majors (M1, M2), neither about the truth of a theorem.** One erratum of the paper is missing (E1), one should be reworded (E2).

## Majors

**M1. `Defs.rieszCoeff`: the instance `[DecidableEq ι]` is not used.** `Finsupp.single` is classical. The linter `unusedArguments` says "rieszCoeff: argument 3: [DecidableEq ι]" (run in `scratch/rv2/L.lean`). `Defs` is about to be frozen, and the quality pass requires `#lint` without errors. `step` has the instance only because it calls `rieszCoeff`.
*Fix:* `def rieszCoeff [Fintype ι] (p : ℝ) (c : ι → ℂ) (j : ι) : ℂ := …` and `def step [Fintype ι] (p : ℝ) (c : ι → ℂ) (j : ι) : ℂ := …`, same bodies (elaborated in `scratch/rv2/R.lean`). Then remove `[DecidableEq ι]` from the statements that mention only them: `isRieszProj_lin`; in `Dynamics` `norm2_step`, `step_eq_self_iff`, `continuousAt_step`, `iterate_step_eq_zero`, `exists_iterate_step_eq`, `norm_iterate_step_eq`, `norm_iterate_step_lt`, `theorem_4_2`; in `Critical` `exists_hasFDerivAt_khinchin_rpow`, `exists_hasFDerivAt_khinchin`. Statements with `linAt` or `radialMean` keep it. The same change in `HilbertPointsChallenge.lean`.

**M2. The numbered formula (3.8) of the paper is not stated, and two modules that do not import each other need it.** Lemma 3.1 (`Subharmonic`) and Lemma 4.1 (`Circles`) both start with "Fubini and `w ↦ wz`". `Circles` needs it for `∫⁻`, because there `M(R) = ∫_𝕋|Rz+c|^q` may be `∞` (`q = -1`, `R = |c|`) and a Bochner integral would be `0`.
*Fix:* add to `DiscMeans`, after `discMean_norm` (both elaborate, `scratch/rv2/T.lean`):
```lean
/-- (3.8), by the rotation `w ↦ w z`. -/
theorem eq_3_8 (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    discMean q a b c = ∫ w, (∫ z : Circle, ‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q ∂haarC) ∂areaD
/-- (3.8) for the integral of nonnegative functions. -/
theorem ofReal_discMean (hq : -2 < q) {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ENNReal.ofReal (discMean q a b c) =
      ∫⁻ w, (∫⁻ z : Circle, ENNReal.ofReal (‖(‖a * w + b‖ : ℂ) * z + c‖ ^ q) ∂haarC) ∂areaD
```
Proof: `integrable_discMean`, Tonelli/Fubini, invariance of `areaD` under `w ↦ wz` and of `haarC` under rotations.

## Minors

- **m1. `radialMean_pos`, proof.** "The integrand is `> 0` a.e." needs `φ_j(z,r) ≠ 0` a.e. The lemma `ae_lin_ne_zero` is not available: it is in `LinearFormula`, which imports `DiscMeans`. *Fix, in the document:* "By `radialMean_eq_integral_areaD`; for every `z`, `c_j w + C(z)` vanishes for at most one `w`, so the inner integral is `> 0` (it converges), and it is an integrable function of `z`."
- **m2. `LinearFormula`, the case `c_j = 0`.** `iterate_step_eq_zero` (`Dynamics`) is stated for every real `p`, but `rieszCoeff_eq` assumes `1 ≤ p`. *Fix:* add `theorem rieszCoeff_eq_zero (p : ℝ) {c : ι → ℂ} {j : ι} (hj : c j = 0) : rieszCoeff p c j = 0` (rotate `z_j`; no integrability is needed) and quote it in both places.
- **m3. `LinearFormula`, document.** (a) In `isRieszProj_of_homogeneous` the substitution gives `ψ̂(α) = u^{1-|α|}ψ̂(α)`, not `u^{|α|-1}`; the conclusion is the same. (b) In `rieszCoeff_eq` the bound `Df(x) ≤ x^s`, `s < 0`, and the limit are only valid for `x > 0`; say that `φ_j(z,r) ≠ 0` for a.e. `(r,z)`, by `ae_lin_ne_zero` for the coefficients `update c j (r c_j)`, `r > 0`.
- **m4. `lemma_3_2`, second route.** For `ι` empty `{|α| = 1}` is empty, and `IsCoset` sets are not. *Fix:* "if `ι` is empty the left side is `0`; otherwise…", or keep only the paper's route (`lin_coeff_eq_integral` and Minkowski).
- **m5. `isHilbertPoint_sum_pow`, proof.** "It is `0` outside `mℤ^d`" is not justified. *Fix:* "if `m ∤ α_j`, rotate `z_j` by `e^{2πi/m}`: `G(z^m)` does not change and the coefficient is multiplied by `e^{-2πiα_j/m} ≠ 1`".
- **m6. Lemma 4.1, proof.** "`M > 0`" is false for `R = 0`, `c = 0`, `q ≠ 0` (`0^q = 0` in Lean). *Fix:* "`M(R) > 0` for `R > 0`, and `|1+xw| = 0` only for `w = -1/x`".
- **m7. Polar coordinates for `∫⁻`.** `integral_areaD` is for integrable real functions, but `exists_lintegral_areaD_le`, `integrable_norm_linAt_rpow` and `lintegral_areaD_le` use the version for `∫⁻`. *Fix:* add to `DiscMeans`
  `theorem lintegral_areaD {F : ℂ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ w, F w ∂areaD = ∫⁻ r in Ioc (0 : ℝ) 1, (∫⁻ z : Circle, F (r * z) ∂haarC) * ENNReal.ofReal (2 * r)` (elaborates; from `Complex.lintegral_comp_polarCoord_symm`), and derive `integral_areaD` in the same way.
- **m8. Hypotheses that can be weakened (optional; the present ones are those of the paper).** `norm_mul_add_lt` and `lemma_3_1` hold for `0 ≤ b`, `radialMean_lt` without `hk : c k ≠ 0`, and `lemma_4_1`, `mul_radialMean_lt` for `0 < p`. In the written proofs `hk` and `0 < b` are used, so no linter complains. I would leave them.
- **m9. README, "Not formalized".** Add the Szegő kernel formula (3.1) and the remark after the proof of Theorem 1.2 (analytic continuation in `p` instead of polynomial approximation); neither is used.

## Errata (NOTEBOOK)

- **E1, missing. p. 147, proof of Lemma 4.1, the first two displayed formulas: the right-hand sides are interchanged.** The rotation `w ↦ wz` gives `|xz+w+c| → |(x+w)z+c|`, so `∬|xz+w+c|^{p-2} = ∬Φ(|x+w|,z,c)` and `∬|z+xw+c|^{p-2} = ∬Φ(|1+xw|,z,c)`; the paper prints `Φ(|1+xw|)` in the first and `Φ(|x+w|)` in the second. Monte Carlo, `x = 2`, `c = 0.7`, `p = 4`: `∬|xz+w+c|² = 4.990`, with `|x+w|` `4.991`, with `|1+xw|` `3.490`. The rest of the proof (`A₂' ≤ xA₁'`) is the correct comparison. *Fix:* new item in part B.
- **E2, A2 should be reworded.** The printed strict inequality for the circles is true for every `w ∈ 𝔻`, not only near `-b/a`: `M(R) = ∫_𝕋|Rz+c|^q`, `q > 0`, is a nondecreasing convex function of `log R`, so `M(R) = M(S)`, `R < S`, would make `M` constant on `[0,S]`, against `M(0) = |c|^q < M(R)`. What is missing is the reason. *Fix:* "Subharmonicity alone gives `≤`. The strict inequality is true, but it needs the strict mean value inequality for `|z+c|^{p-2}`. In Lean it is used only for `w` near `-b/a`, which is enough after integration."
- **A4: correct**, page included. For `c = (1,1,0)` the divergence occurs only for `p = 1`.
- **7, 8, 9, 11: correct**, pages included.
- **10: correct**; the formulas for `A_1`, `A_2` are on pp. 147–148.
- **C1: correct**, the identity was checked by hand; it is a legitimate reason to leave the argument of the paper.
- **C3: incomplete.** From `sin α = x sin β` and `sin t/t` decreasing one gets `xβ ≤ α` only if `β ≤ α` is known. *Fix:* add "and `β ≤ α`, because `α + β = θ` and `tan β = sin θ/(x+cos θ) ≤ tan(θ/2)`".
- **Optional clarification, p. 141–142.** (3.3) is written for every `p`, but for `p = 1`, `c = (1,1)` the integral `A` is `∞`; it is used only for even `p`. "By Fubini's theorem" in the limit `δ → 0⁺` is dominated convergence, with the convergence of the integrals `I_j` for `p < 2`.

## What was checked

**Truth, junk values.**
- Orientation: in `discMean q a b c` the coefficient of the disc variable is `a`. So `lemma_3_1` (larger coefficient on the disc, smaller integral), `lemma_4_1`, `lemma_3_3` (index `0` is the larger coefficient), `radialMean_lt` and `mul_radialMean_lt` agree with the paper. Coercions were checked with `pp.coercions.types`.
- `discMean_norm`, `radialMean_congr`, `radialMean_comp_equiv`, `radialMean_eq_of_norm_eq` have no hypothesis on `q`. That is right: only measure-preserving changes of variables are used, at fixed `r`, and they preserve the value `0` of divergent integrals.
- `rieszCoeff_eq`, `theorem_1_2`, `c_j = 0`, `p = 1`: whatever the value of `radialMean`, it is multiplied by `0`, and the coefficient is `0`.
- `norm_dualFun_lin_le`, `p = 1`, at zeros of `φ` or `c = 0`: `0 ≤ 0^0 = 1`.
- `eq_3_7` for `c = 0` (the interval is `{0}`, `f'` arbitrary): both sides are `0`. The values of `f` outside the interval do not enter.
- Empty `ι`: `dualNorm_top_lin`, `eLpNorm_top_lin`, `sum_norm_le_sqrt_card_mul_norm2`, `isRieszProj_of_homogeneous` are true; Theorems 1.3 and 1.4 have no instance.
- `isHilbertPoint_lin_iff`: the constant is positive by `radialMean_pos`, so `l > 0` is not a gap.
- `radialMean_eq_integral_discMean` needs `j ≠ k`; `integrable_discMean_sum` does not, and does not assume it.

**Numerics** (scripts outside the project).
- Theorem 1.2, `c = (1+i/2, 0.7, -0.4i)`, `p = 1, 1.5, 3, 4`: both sides agree to 5 digits for `p = 3, 4`, to `2·10⁻⁵` for `p = 1.5` and to `2·10⁻⁴` for `p = 1` (singular integrand).
- Lemma 3.1 (`p-2 ∈ (0.05, 4)`) and Lemma 4.1 (`p-2 ∈ (-0.9, 4)`), 40 random `(a,b,c)` each, `c ∈ [0,5]`: no failure; the smallest quotient in Lemma 4.1 was `1.04`.
- `mul_arg_le_arg`, `10⁶` random points: minimum `≥ 0`.
- `lintegral_areaD_le`, area densities for `x = 1.01, 1.3, 2, 5`: the inequality holds up to the error of the grid (`10⁻⁵`).
- Lemma 3.3, `a = 2`, `b = 1`, `p = 1, 1.5, 1.99`: holds.

**Proofs, step by step.** Checked by hand: the computation of `C1`; the bounds and the limit in `rieszCoeff_eq`; the strict mean value inequality; (3.9); the derivative `F'` and its lower bound; the two arcs in `lintegral_areaD_le`; the homogeneity in Lemma 4.1; the case `p = ∞` of Theorem 1.4.

**Library names.** They exist with the needed form: `Finset.sum_pow_eq_sum_piAntidiag`, `Complex.integral_comp_polarCoord_symm`, `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow` (on `[0,R)`; use `R = S+1`), `AnalysisToolkit.integral_circle_eq_circleAverage`, `MemHardy.ae_ne_zero`, `example_2_2`, `IsCoset.isContractiveLp`, `measurePreserving_monoMap`, `enorm_le_eLpNorm_top`.

**Coverage.** All numbered results of Section 3 and Lemma 4.1 are stated, except (3.1), (3.3), (3.5) and (3.8). (3.3) and (3.5) are replaced by the direct computation of C1; for (3.1) see m9, for (3.8) see M2.

**Not checked.** No statement was proved in Lean; the scratch files only elaborate statements and run the linter. The modules of the other referees were read only where they use these ones.
