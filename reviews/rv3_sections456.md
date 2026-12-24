# rv3 — Sections 4 (without Lemma 4.1), 5 and 6

Reviewed: `Dynamics`, `Critical`, `SteinhausLimit`, `Khinchin`, `FourMonomials`, `HalfPlane`, `Example`, `Recursions`; `D_dynamics_khinchin.md`, `E_examples.md`; NOTEBOOK A3, 12–18, C4, C5; the PDF, pp. 134–135 and 147–157. Read at commit `d2bb0f2`; the NOTEBOOK and the removal of `[DecidableEq ι]` were checked again in the working tree at 15:45. Proposed statements marked (E) elaborate in `scratch/rv3/fixes.lean`.

| Module | Verdict |
|---|---|
| `Dynamics` | **not accepted**: B1 (`StrongQuestion41` is false); also M3, m1. The other statements are true. |
| `Critical` | accepted; remarks m2, m3 on the document |
| `SteinhausLimit` | statements accepted; M4 (document) |
| `Khinchin` | statements accepted; m4 (interface) |
| `FourMonomials` | accepted |
| `HalfPlane` | `eq_zero_of_natCast_eq_zero` accepted; `differentiableOn_integral_rpow` true, but not applicable as stated: M1 |
| `Example` | statements true; M1, M2, m5, m6, m7 |
| `Recursions` | statements true; m8, m9 |

## Blocker

**B1. `StrongQuestion41` is false, so `conjecture31_of_strongQuestion41` is vacuous; and Conjecture 3.1 itself is false for `d = 3`.** (`Dynamics`, `LinearHilbert.Conjecture31`, NOTEBOOK A3 and 16, README "Not formalized", document D.)

*(a) `StrongQuestion41` is false for every `1 < p < 2` (written proof).* Let `c = (1,1,b)`, `b > 0`, `I_j = radialMean (p-2) c j`. As `b → 0⁺`:
- `liminf I_3 ≥ E|z_1+z_2|^{p-2} = Γ(p-1)/Γ(p/2)²` (Fatou);
- `I_1 → Γ(p)/Γ(1+p/2)²` (continuity of `rieszCoeff`, and `2·(p/2)·I_1 = E|z_1+z_2|^p`).

The quotient of the limits is `p²/(4(p-1)) > 1`, because `(p-2)² > 0`. (For `p = 1`, `I_3 → ∞`.) So for small `b` the ratio `c_3/c_1` **increases** in a step. Start at a normalized `(1,1,b)`, `0 < b < 1`: here `M = {1,2}`, all `c_j^{(n)} > 0`, `c_1^{(n)} = c_2^{(n)}`. If the iterates tended to `(1,1,0)/√2`, the ratio would tend to `0` through positive values and increase from some `n` on, which is impossible. Numerically, `p = 3/2`, start `b = 0.05`: the ratio is `0.119` after 14 steps.

*(b) Conjecture 3.1 is false.* `φ = z_1 + z_2 + b z_3`, `0 < b < 1`, is a Hilbert point in `H^p(𝕋³)` for

| `p` | 1 | 1.2 | 1.5 | 1.9 |
|---|---|---|---|---|
| `b` | 0.78765 | 0.65211 | 0.43554 | 0.10276 |

Two independent computations: (1) the coefficients of `P(|φ|^{p-2}φ)` by a two-dimensional quadrature (4000² points; for `p = 1.2, 1.5` the root is stable in 5 digits from 1000² to 4000²): the three quotients `r_j/c_j` agree to about 8 digits (`0.56165889…` for `p = 1`, `0.77026206…` for `p = 1.5`); (2) one-dimensional integrals with `₂F₁` at 20–25 digits: `I_3 - I_1` at `p = 1.5` is `+0.0322` (`b = 0.2`), `+0.0031` (`0.4`), `-0.0086` (`0.6`); and `log 𝒦_p` on the normalized line `(1,1,b)` has an interior maximum: at `p = 1.5`, `-0.044250` (`b = 0`), `-0.043417` (`0.5`), `-0.044217` (`1`). The same code reproduces row 5 of Table 4.1.

*Proof for `p < 2` near `2`, without numerics.* `h(b) = I_3 - I_1` is continuous on `(0,1]` (`I_j = (2/p) r_j/c_j`), and `h > 0` near `0` by (a). Fix `b = 1/2`. As `q = p-2 → 0⁻`, `h(1/2)/q → J_3 - J_1`, where `J_j` is `radialMean` with `log|·|` instead of `|·|^q`; the proof of Lemma 3.1 with the subharmonic function `log|z+c|` gives `J_3 > J_1` (numerically `0.1063 > 0.0581`). So `h(1/2) < 0` for `p` near `2`, and `h(b) = 0` for some `b ∈ (0, 1/2)`. By symmetry `I_1 = I_2`; `isHilbertPoint_lin_iff` gives a Hilbert point whose nonzero coefficients have moduli `1, 1, b`.

*Consequences.* The sentence "a positive answer to Question 4.1 would lead to a proof of Conjecture 3.1" (p. 150) and its version on p. 134 cannot be repaired. Question 4.1 is **not** refuted: `(1,1,b)` is a saddle, and starts near it with one largest coefficient go to `z_1` in my tests (`d = 3, 4`; `p = 1, 1.3`). No theorem of the paper is affected. `eq_zero_of_question41` is true and stays.

*Fix.*
1. Delete `StrongQuestion41` and `conjecture31_of_strongQuestion41` (also in `comparator/*.json`, `HilbertPointsChallenge.lean`).
2. Change the docstring of `Conjecture31`: not "open for `d ≥ 3`" but "false for `d = 3` and `p < 2` near `2`"; the same in the README.
3. Add `theorem not_conjecture31 : ¬ Conjecture31` (E), proof above. If it is not proved, say "numerically false" and claim no more.
4. Optionally add the local statement of (a) (E): `1 < p → p < 2 → ∀ᶠ b : ℝ in 𝓝[>] 0, radialMean (p-2) ![1,1,b] 0 < radialMean (p-2) ![1,1,b] 2`.
5. Rewrite NOTEBOOK A3 and 16 with (a) and (b).

As this contradicts a printed conjecture, the authors should look at it before it is published anywhere.

## Major

**M1. `differentiableOn_integral_rpow`: `hFB : ∀ x, F x ≤ B` fails in its second use.** For the right side of (6.4), `F(w) = |w_1+w_2+w_3|` on `Fin 3 → ℂ` with the measure `Measure.pi fun _ ↦ areaD`: it is bounded by `3` only almost everywhere. *Fix:* `(hFB : ∀ᵐ x ∂μ, F x ≤ B)`; the proof does not change.

**M2. A result of the paper is missing (p. 154):** there are at most finitely many `p ∈ [1,4) \ {2}` for which `φ` is a Hilbert point. The README does not list it as omitted. *Fix:* add to `Example` (E)
`theorem finite_setOf_isHilbertPoint_cubic : {p : ℝ | 1 ≤ p ∧ IsHilbertPoint (.ofReal p) cubic}.Finite`.
*Proof:* put `p = 2s + 1/2`, `F = |ψ|`, `G = |ψ|^{-3/2} ψ ζ_1ζ_2ζ̄_3³`, `|G| = |ψ|^{-1/2}`. `∫_𝕋|z+c|^{-1/2}dm_1 ≤ ∫|sin θ|^{-1/2}dm_1 < ∞` (distance to the line `ℝc`), so `differentiableOn_integral_rpow` makes `Φ` holomorphic in `Re p > 1/2`. It is not zero (`Φ(6) = 2`), so it has finitely many zeros in `[1,4]`; for `p > 4` use Theorem 6.2. (Holomorphy only for `Re p > 1` is not enough: zeros could accumulate at `1`.)

**M3. The statement of p. 134 for `2 < p < ∞` and arbitrary `φ_0` is missing** ("`c̃_j ≠ 0` if and only if `c_j ≠ 0`"); `theorem_4_2` needs all `c_j ≠ 0`. *Fix:* prove (E)
`theorem tendsto_iterate_step (hp : 2 < p) {c : ι → ℂ} (hc : c ≠ 0) : Tendsto (fun n ↦ (step p)^[n] c) atTop (𝓝 fun j ↦ (√(Finset.univ.filter fun i ↦ c i ≠ 0).card)⁻¹ * (c j / ‖c j‖))`
and deduce `theorem_4_2`. The written proof is the same: restrict to the `j` with `c_j ≠ 0`, the others stay `0` by (i). (In `theorem_4_2` the hypothesis `norm2 c = 1` is not needed; it may stay for faithfulness.)

**M4. Document D, `tendsto_integral_abs_re_rpow`: the probability space is not justified.** `tendstoInDistribution_inv_sqrt_mul_sum` needs `iIndepFun` for a sequence. On `haarT ℕ` nothing gives it: `haarT_eq_pi` is only for `Fintype`. *Fix:* use `Ω = ℕ → Circle` with `Measure.infinitePi fun _ ↦ haarC`; `iIndepFun_infinitePi` gives the independence; the law of the first `d` coordinates is `Measure.pi` (`infinitePi_map_restrict`), which is `haarT (Fin d)` by `haarT_eq_pi`; `Finset.sum_range` identifies the sums.

## Minor

- **m1. `iterate_step_eq_zero`** has no hypothesis on `p`, but D proves it with `rieszCoeff_eq` (`1 ≤ p`). Cite `rieszCoeff_eq_zero`, now in `LinearFormula`.
- **m2. `Critical`, method.** The paper uses Lagrange multipliers and Lemma 3.2; D uses the derivative and Theorem 2.2 (a). This is correct and shorter, but no reason is given: add it to NOTEBOOK C (it also gives `1 ≤ p < 2` at once).
- **m3. `isCriticalOnSphere_of_isMaxOn`.** The alternative (`IsLocalExtrOn.exists_multipliers_…`) needs `HasStrictFDerivAt`, which is not available: delete it. Simpler than the curve: `t ↦ 𝒦_p(c+tv) - 𝒦_p(c) norm2(c+tv)` is `≤ 0`, is `0` at `t = 0`, and its derivative there is `L v` for tangent `v`.
- **m4. `theorem_5_2`.** "Invariance under rotations and permutations" has no Lean statement for `khinchin`, and `khinchin_snoc_zero` only adds one last variable. Add `khinchin_congr (h : ∀ i, ‖c i‖ = ‖c' i‖) : khinchin p c = khinchin p c'` and, for an injection `e : κ → ι` with `c i = 0` outside its range, `khinchin p c = khinchin p (c ∘ e)`; `khinchin_snoc_zero` is the case `e = Fin.castSucc`.
- **m5. `eq_6_2`: `hp` is not used.** The change of variables is a measure preserving map and the integrand is measurable, so the identity holds for every real `p` (also if the integrals diverge). Fix: `theorem eq_6_2 (p : ℝ)` (E).
- **m6. `theorem_6_2`, `p = 4`.** E uses Theorem 6.1, but `Example` does not import `FourMonomials`. Follow the paper: `eq_6_3` with `n = 1` gives `Φ(4) = 0`, then `isHilbertPoint_cubic_iff`.
- **m7. `isHilbertPoint_cubic_iff`.** That the frequencies are in the lattice is not proved in E ("homogeneity of `ψ`" is not enough). `φ` is invariant under `(ωz_1, ω̄z_2, z_3)` and `(ωz_1, z_2, ω̄z_3)`, `ω = e^{2πi/3}`, so the coefficient at `α` is `0` unless `α_1 ≡ α_2 ≡ α_3 (mod 3)`; with `α ∈ ℕ₀³` and `|α| = 3` only `(3,0,0)`, `(0,3,0)`, `(0,0,3)`, `(1,1,1)` remain. The case analysis of E is then not needed.
- **m8. (6.7) is not stated,** although the README announces (6.2)–(6.8). Add (E) `coeff (dualFun (2 * (n + 1)) (lin (1 : Fin 2 → ℂ))) (single 0 (n + 1 - j : ℤ) + single 1 (j - n : ℤ)) = ((2 * n + 1).choose j : ℂ)`, and list "slices of Pascal's hexagonal pyramid" as not formalized.
- **m9. (6.6), method.** The paper continues analytically from even `p`; E integrates by parts, without a reason. The reason: the continuation needs a bound of `Γ(p)/(Γ(p/2+α_1)Γ(p/2+α_2))` in a half-plane (Stirling). Add it to NOTEBOOK C. Give the primitive, `(2cos(θ/2))^p sin(kθ)`: the boundary terms vanish also for `p = 1`.
- **m10. E, `p = ∞`.** The last parenthesis ("with the misprint `ζ̄₁³ζ₂³` corrected") does not agree with the present NOTEBOOK 15, which is right: the misprint is in the definition of `ζ_1`, and the printed function `1+ζ_1+ζ_2-εζ̄_1ζ_2³` is correct.
- **m11. p. 149, last lines before Table 4.1:** for `a > b > 0`, `a^{(n)}` increases strictly if `p < 2` and decreases strictly if `p > 2`. It is inside the proofs; state it or list it in the README.

## Errata missing in NOTEBOOK
1. p. 149, proof of Theorem 4.2: "the largest coefficient of the iterates [from `φ_∞`] will again be strictly decreasing" needs `c_j^{(∞)} ≠ 0` for all `j` (`(1,1,0)/√2` is a fixed point with `c_1 > 3^{-1/2}`). It is true because the ratios `c_1^{(n)}/c_j^{(n)}` do not increase. Add it to C4.
2. p. 153, the limit in Theorem 5.2: the central limit theorem gives convergence in law; for the norms one also needs uniform integrability (the even moments, `≤ m!`). Add it to C5.
3. p. 156, "valid also for any noninteger `p > 4`" → for every real `p > 4` (the odd integers are not covered by either case as printed).
4. p. 154: `H^p(𝕋^d)` → `H^p(𝕋³)` (three times: after Theorem 6.1 and after Theorem 6.2).
5. p. 149, remark: Theorem 4.2 gives Theorems 1.3 and 1.4 only for `2 < p < ∞`.

NOTEBOOK 12, 13, 14, 15, 17, 18 are correct against the PDF. A3 and 16 must be rewritten (B1). C4, C5 are correct.

## What was checked
**Truth in Lean.** `d = 0`: `norm2 c = 1` is impossible, the other statements are trivial. `p = 1`, `c_j = 0`: the product `radialMean · c_j` is `0`, whatever the value of the integral. `(√d)⁻¹`, `(√M.card)⁻¹` and the quotients in `eq_6_3` elaborate in `ℝ`/`ℂ`: no `ℕ` division or subtraction. `Real.Gamma` is `0` at its poles, so `eq_6_6` gives `x/0 = 0`, the right value. In `eq_6_4` the integrand converges (`p-6 > -2`), and the value at `w_1+w_2+w_3 = 0` is on a null set.

**Numerics.**
- `integral_abs_rpow_gaussianReal`: `p = 0.3, 1, 2.7, 5`, error `< 1e-20`.
- `hasDerivAt_khinchin_sqrt`: `d = 3`, `p = 2.6`, difference quotient `0.58584657`, formula `0.58584656`.
- `isRieszProj_fourMonomials`: the 64 triples, no exception to the claim; random `c`, error `< 1e-14`.
- (6.3) against the direct double sum and (6.4), `p = 2,…,16` even, exact: `0, 0, 2, 30, 332, 3280, 30690, 278866`.
- (6.4), other `p` (Monte Carlo, `2·10⁷` points): `p = 4.5`: `0.10396` / `0.1044 ± 0.0017`; `p = 5`: `0.35522` / `0.35523 ± 0.00028`; `p = 6.7`: `5.4911` / `5.4925 ± 0.0012`; `p = 9`: `101.88` / `101.93 ± 0.04`.
- (6.6): `p = 1, 1.5, 2, 3, 4, 5.3`, `α_2 = -4,…,5`, poles included, error `< 1e-8`. (6.7) as in m8: `n ≤ 3`, all `j`.
- `p = ∞`: maximum on a grid `2.99` for `ε = 0.01`, `2.901` for `ε = 0.1`.
- Recursion `c_{p+2}(α) = ∑_{i,j} c_p(α-e_i+e_j)`, `d = 3`, `p = 1.3, 2.5, 4.7`, three `α` each: equal to 14 digits (this only tests the signs of the shifts, since the identity holds pointwise before integration).

**Written proofs, step by step.** Correct, apart from the points above:
- Theorem 4.2 (monotone ratios, `isFixedPt_of_tendsto_iterate`), the two-variable case, `eq_zero_of_question41`;
- Lemma 1.5 and the Lipschitz bound for `p ≥ 1`; Lemma 5.1 (another parametrization than in the paper, equivalent); Theorem 5.2;
- the truncation argument for the moments;
- the frequency claim of Theorem 6.1;
- the uniqueness theorem: `1+|s| ≤ √2|1+s|`, `1-w_n = 2a'/(n+a') ≥ a'/n`, Jensen for a finite set of zeros;
- the continuation in (6.4): bound `C·9^{Re s}(1+|s|)^5` for `Re s ≥ 1`, the shift `s ↦ s+1`, zeros at `s = n-1`, identity theorem;
- `p = ∞`: `|1+u+v-εūv̄|² = |1+u+v|² - 2εRe((1+u+v)uv) + ε²`.

**Library names** cited in D and E exist: `tendstoInDistribution_inv_sqrt_mul_sum`, `hasFDerivAt_integral_of_dominated_loc_of_lip`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `Complex.integral_rpow_mul_exp_neg_rpow`, `strictMonoOn_of_deriv_pos`, `AnalysisToolkit.sum_log_div_norm_add_le_circleAverage`, `measurePreserving_monoMap`, `integral_cos_rpow` (private, MR4198688).
