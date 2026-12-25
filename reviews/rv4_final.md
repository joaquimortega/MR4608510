# Final review (rv4) of the formalization of "Hilbert points in Hardy spaces" (MR4608510)

Sources: the offprint (Algebra i Analiz 34:3 (2022), 131–158); `Defs.lean`; the 67 statements of `comparator/challenge.json`; `README.md`, `NOTEBOOK.md`, `blueprint/`, `fixed/`. Page numbers are those of the offprint. The modules `HalfPlane` and `Example` were completed during this review (commit `dbc9ed2`). At that commit there is no `sorry` in `HilbertPoints/`.

## Verdict

- **Conjecture 3.1 is false as printed, and `not_conjecture31` refutes the printed statement.** I found no gap in the proof. The axioms of `not_conjecture31`, and of the other 66 theorems, are `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms` at `dbc9ed2`). An independent numerical test agrees.
- The 67 statements are faithful to the paper. I found no vacuous hypothesis, no wrong range of `p` and no numeral with a wrong type.
- The errata are right and fair, with small exceptions (m2, m6). One erratum is missing (m11).
- The corrected paper is **not ready**: one repaired step is not justified for `p = 1` (M1), and three sentences still present Theorem 1.4 for `1 ≤ p < 2` as something that could be proved (M2).

## Blockers

None.

## Major points

**M1. `fixed/`, proof of Theorem 2.2 (a), tag 1.** The new text says "`φ` is a constant multiple of `ψ`, so that `φ` is in `H^q(𝕋^d)`, `q = p/(p-1)`".
*Reason.* For `1 < p < 2` this is true, because `P` is bounded on `L^q`. For `p = 1` it is not justified: `q = ∞`, and `P` does not map `L^∞` into `H^∞`. The theorem includes `p = 1`. The paper itself says at the end (p. 157) that it is not known whether there is an unbounded Hilbert point for some `p ≠ 2`; the new text would exclude it for `p = 1`. The Lean proof and `NOTEBOOK.md` item 1 do not have this problem.
*Correction.* Write: "so that `φ` is in `(H^p(𝕋^d))^*`, because `⟨f,ψ⟩ = ⟨f,|φ|^{p-2}φ⟩` is continuous on `H^p(𝕋^d)`; hence `⟨h,ψ⟩ = 0` implies `⟨h,φ⟩ = 0`, and `h` is in `Y`: if `g_N → h` are analytic polynomials, then `g_N - ⟨g_N,φ⟩g_1 → h`."

**M2. `fixed/`, three sentences are not consistent with the counterexample.**
- Introduction (p. 134): "If this convergence could be established for `d ≥ 3`, we would have a proof of Theorem 1.4 also in the range `1 ≤ p < 2`." It is not changed, although a note a few lines above says that this is false. The convergence for all initial points is false.
- Introduction (p. 134), directly after the added note: "To obtain some evidence supporting this conjecture, we consider the following dynamical system." The same phrase in Section 3 was changed.
- Section 4 (p. 150): "to extend Theorem 1.4 to the range `1 ≤ p < 2`, it would suffice to show that in this case, the largest coefficient of the iterates is strictly monotone increasing." Only the reference was corrected (tag 17). No such extension exists. For the fixed point `(1,1,b)/norm` the largest coefficient is constant.

*Correction.* Delete the first sentence, or replace it by "This convergence does not hold for all initial points, see the remark after Conjecture 3.1." In the second, write "In connection with this problem, we consider the following dynamical system." In the third, write "to prove the conclusion of Theorem 1.4 for polynomials with only one coefficient of largest modulus, it would suffice …". Add the three to item 3 of `NOTEBOOK.md`; they are not there.

**M3. `HilbertPointsChallenge.lean` is out of date.** `khinchin_le_norm2` has the hypothesis `1 ≤ p` in the challenge file, and no longer in `Khinchin.lean` (commit `55c2c27`). comparator requires equal statements, so it must fail for this theorem. The other 66 statements have the same text in both places.
*Correction.* Generate the challenge file again and run comparator.

**M4. `README.md` describes checks that are not recorded.** It cites `comparator/last_run.log` and `blueprint/QUALITY_PASS.md`, which do not exist; "NN files and about NNNN lines" is a placeholder. I did not run comparator, the linters or a full build.
*Correction.* Complete these after the last run, or remove the sentences.

## Minor points

- **m1. `fixed/`, Section 5, last remark (tag 3).** "Theorem 1.4 does not hold there, so there are critical points of `𝒦_p` with coefficients of different modulus" reads as a statement for all `1 ≤ p < 2`. It is proved only for `p` close to `2`. Add "at least for `p` close to `2`".
- **m2. `NOTEBOOK.md`, item 11.** Theorem 6.1 is on p. 153, not 152.
- **m3. `fixed/`, proof of Lemma 1.5 (tag 12).** The range is changed to `1 ≤ p < ∞`, but no argument is added. For `p < 2` the gradient needs one: `φ ≠ 0` a.e. and a Lipschitz bound (item 12 has it). Also (1-homogeneous case) the step from the tangent space to `‖φ+f‖ ≥ ‖φ‖` uses the convexity of the norm. Add one sentence.
- **m4. `fixed/`, remark after Conjecture 3.1.** "`I_3/I_1` tends to a limit that is at least … along a sequence" is awkward. Write "`liminf_{b→0+} I_3/I_1 ≥ p²/(4(p-1)) > 1`". (The limit exists and is this number, as item 3 says; Lean needs only the inequality.) Say also that `p` is first fixed so close to `2` that `I_3 < I_1` for `b = 1/2`.
- **m5. `d = 3` and `d ≥ 3`.** The introduction of `fixed/` says "false for `d ≥ 3`", the remark, `README.md` and Lean say `d = 3`. Both are right: a zero coefficient can be added, because only the integrals with `c_j ≠ 0` count in (3.10). Say it once.
- **m6. `NOTEBOOK.md`, item 3 and `fixed/`.** Item 3 says that the sentence on Question 4.1 "must be deleted"; `fixed/` keeps it in a weaker, correct form. Use one of them.
- **m7. `NOTEBOOK.md`, introduction.** "Three steps need an additional argument (part A)". The proof of Theorem 1.1 for `p = ∞` also needs one (derivative under the integral, now in C2). The proof of Lemma 1.5 for `p < 2` (item 12) too. Correct the count, or move C2 to part A.
- **m8. `NOTEBOOK.md`, item 6** has no counterpart in `fixed/`: there `P` is still "the Riesz projection from `L²` to `H²`" in (1.3), also for `p > 2`. One sentence is enough.
- **m9. List of what is not formalized (`blueprint/README.md`).** Missing: `𝒫_p` is not defined on the unit sphere of `H²` for `p > 2`, and the question on attracting and repelling fixed points (end of Section 4); (6.4) fails at `p = 4`; the last paragraph (unbounded Hilbert points, operator theory); the trivial lower bound in (1.6) for `p = ∞`. `README.md` calls this list "complete".
- **m10. `blueprint/notes_cex.md`** says that `not_conjecture31` depends on `sorryAx`. This is no longer true. `notes_exam.md` has the same kind of sentence. Update or remove.
- **m11. Missing erratum, p. 150, on Table 4.1.** "The ratio [`a^(n)/c^(n)`] decreases in the first two iterations and then increases thereafter." With the numbers of the table the ratios are `5.80, 4.98, 5.24, 7.82, 14.2`: it decreases only in the first iteration. (I computed the first rows again, with the same result.) The sentence is unchanged in `fixed/` and it is not in `NOTEBOOK.md`. Write "decreases in the first iteration".
- **m12. `NOTEBOOK.md`, item 13.** The display with `z_dz_d` is on p. 151; only Lemma 5.1 is on p. 152.
- **m13. Module list.** `ExampleMoments` (new, commit `dbc9ed2`) is not in the tables of `README.md` and `blueprint/README.md`.

## 1. Conjecture 3.1

**(a) The definition.** `Conjecture31` quantifies over all `d`, all real `1 ≤ p < 2` and all `c : Fin d → ℂ`, as printed. The conclusion `SameModulus` compares only nonzero coefficients. `IsHilbertPoint` is (1.1): `φ ∈ H^p`, `φ ≠ 0`, and the inequality for all `f ∈ H^p` with `⟨f,φ⟩ = 0`. For `p < 2`, `IsOrthogonal` is the closure of the analytic polynomials orthogonal to `φ`, as declared after (1.1).
The convention cannot matter here: `φ` is a polynomial, so `f ↦ ⟨f,φ⟩` is continuous on `H^p`, and the closure is its kernel. With the plain integral the same functions are Hilbert points. The paper says "The conjecture is open for `d ≥ 3`". An author cannot say that something else was refuted. What is refuted is the statement for all `1 ≤ p < 2`; for a fixed `p` far from `2`, for instance `p = 1`, there is only numerical evidence. `README.md` says this correctly.

**(b) The proof** (`blueprint/F_counterexample.md`). I checked each step.
- `I_1 = I_2` by symmetry, and by (3.10) only `I_1 = I_3` is needed.
- `b → 0`: `A = Γ(p-1)/Γ(p/2)²` needs `p > 1`, which is assumed. `B = (2/p)·(1/2)·Γ(p+1)/Γ(p/2+1)² = Γ(p)/Γ(p/2+1)²`. `A/B = (p/2)²/(p-1) > 1` for `p ≠ 2`.
- `p → 2`: the derivative in `q = p-2` at `0` is the logarithmic integral. Jensen's formula in `z_2` gives `log⁺`. (3.9) gives `J_3 > J_1`. Division by `q < 0` gives `I_3 < I_1`. The sign is right.
- The order of the choices is right: first `p` (for `b = 1/2`), then a small `b₀` that depends on `p`, then the intermediate value theorem on `[b₀, 1/2]`.
- Continuity in `b` is that of the coefficients of `P(|φ|^{p-2}φ)`, whose integrands are bounded for `p ≥ 1`.

There is no contradiction with Lemma 3.3: for `d = 2` the pair is compared without a third variable. Table 4.1 of the paper already shows the effect (`c/a` first increases); I reproduced its first rows.

**(c) Numerical check** (`scratch/rv4/check.py`, `check2.py`, `check3.py`). The root `b` of `I_1 = I_3` was computed from the coefficients of `P(|φ|^{p-2}φ)` on a grid of `𝕋²` (`z_1 = 1`):

| `p` | 1 | 1.2 | 1.5 | 1.9 |
|---|---|---|---|---|
| `b` | 0.7876 | 0.6521 | 0.4355 | 0.1028 |

These agree with `NOTEBOOK.md`. An integration over the disc gives the same for `p = 1.2, 1.5, 1.9` up to `2·10⁻⁴`; for `p = 1` it gives `0.791`, probably because that quadrature is less accurate at the singularity; the value of the table is the one from the grid, stable for three grids.
For `p = 1.5`, `b = 0.43553`: `⟨f,|φ|^{p-2}φ⟩ = 0` up to `3·10⁻⁷` for `f = z_1-z_2` and `f = bz_1-z_3`. The minimum of `‖φ+εf‖_p - ‖φ‖_p` over 8 arguments of `ε` is positive for `|ε| = 0.0005, 0.001, 0.002, 0.01`, and it grows like `|ε|²` (for `bz_1-z_3`: `9.5·10⁻⁸, 3.8·10⁻⁷, 1.5·10⁻⁶, 3.8·10⁻⁵`). Random combinations, and random analytic polynomials `f` with other monomials, also give positive values.
*Control.* For `b = 0.6` and `b = 0.3` the pairing is about `±3.5·10⁻³` and the norm decreases (`-1.5·10⁻⁶`, `-1.3·10⁻⁶` at `|ε| = 0.0005`), so the test does distinguish.
For `d = 3` and `p = 1, 1.2, 1.5, 1.8` a search from 40 random points found only `(1,1,1)` and `(1,1,b)`. This is no evidence against Question 4.1.

## 2. Statements

All 67 were compared with the PDF. Their text is the same in `HilbertPointsChallenge.lean` and in the modules, except for M3. Remarks, none of which needs a change:
- Theorem 1.2: for `p = 1`, `c_j = 0` the divergent integral has the value `0` in Lean, and the term is `0`. This is the reading of item 4.
- Lemma 2.1 does not assume `Y` closed; Corollary 2.4 includes `p = 1`; Theorem 6.1 and Theorem 1.3 assume `φ ≠ 0`, which is necessary.
- Corollary 2.3 states the contraction on `H^p ∩ H²`, which is dense for `p < 2`. This is said in the docstring.
- `IsSupportingHyperplane` gives the direction `T` of the hyperplane `φ + T`. This is how the proof of Corollary 2.4 uses `T_p`.
- (iii) and (iv) of Section 4 are stated for the moduli. With (ii) this gives the printed version.
- (6.7) has the index `n+1` for the printed `n`, and the corrected exponents. (6.6) at the poles: `Real.Gamma` is `0` there and `x/0 = 0`, so the value is `0`, as it should be.
- In (6.3), (6.4), (6.7) and `eq_3_6` the numerals are real or complex; `(n + 1 - j : ℤ)` is an integer subtraction.
- `Question41` is faithful, and it is correctly said that it does not imply Conjecture 3.1.

Every numbered theorem, lemma and corollary has a Lean counterpart. Without one: (3.1), the lower bound in (1.6) for `p < 2`, the slices of Pascal's pyramid, the examples on `𝕋⁴`, the numerical evidence, the remarks on Theorem 1.3 and on analytic continuation, the reformulation of Corollary 2.3 (all listed), and those of m9 (not listed).

## 3. Errata and corrected paper

I checked items 1–27 and C1–C7 against the PDF. Those that could be disputed:
- Item 1 is right: only `Y ⊆ ker⟨·,ψ⟩` was shown. It is easily repaired.
- Item 2 is right and mild: the function is strictly subharmonic, but the paper does not say it. The new text (strict at `w = -b/a`, then continuity) is correct.
- Item 20 is right: `w ↦ wz` sends `|xz+w+c|` to `|(x+w)z+c|`. The final comparison `A_2' ≤ xA_1'` is the one needed.
- Item 22 is right: uniqueness of the supporting hyperplane is smoothness, not convexity.
- Items 10, 14, 15, 18: I recomputed the formulas; the corrections are right.
- Item 24 is right: `(1,1,0)/√2` shows that the remark is needed.
- C2 and C3: the arguments are complete.

After M1, M2, m1, m3, m11 I know of no other wrong step in the red version. The conjecture is treated consistently in Sections 3 and 6; in the introduction and Section 4 see M2, in Section 5 see m1.

## 4. README

Apart from M4 and m9 the claims are supported. "All the theorems of the paper are true" is right with the readings of items 4 and 11.
