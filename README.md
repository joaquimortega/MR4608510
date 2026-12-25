# Formalization of Brevig, Ortega-Cerdà and Seip, *Hilbert points in Hardy spaces* (2022)

A Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Ortega-Cerdà, K. Seip, *Hilbert points in Hardy spaces*, Algebra i Analiz **34**:3 (2022), 131–158; St. Petersburg Math. J. **34** (2023), 405–425. [doi:10.1090/spmj/1760](https://doi.org/10.1090/spmj/1760). MR4608510.

The formalization was directed by one of the authors.

A nontrivial function `φ` of the Hardy space `H^p(𝕋^d)` is a *Hilbert point* if `‖φ‖_p ≤ ‖φ + f‖_p` for all `f ∈ H^p(𝕋^d)` orthogonal to `φ` in `L²`. For `d = 1` and `p ≠ 2` they are the multiples of the inner functions. The paper describes the Hilbert points `∑ c_j z_j` for `p > 2`: the nonzero coefficients have the same modulus. This gives a new proof of Khinchin's inequality for Steinhaus variables with the best constant, `2 < p < ∞`.

## Conjecture 3.1 of the paper is false

The paper conjectures that the description of the Hilbert points `∑ c_j z_j` for `p > 2` holds also for `1 ≤ p < 2`. **It does not hold for `d = 3`:** for every `p < 2` close to `2` there is `0 < b < 1` such that `z₁ + z₂ + b z₃` is a Hilbert point in `H^p(𝕋³)` (`eventually_exists_isHilbertPoint`, `not_conjecture31`, in `Counterexample.lean`; proof in [`blueprint/F_counterexample.md`](blueprint/F_counterexample.md)). This was found during the formalization and it is not in the paper. Adding zero coefficients gives the same for every `d ≥ 3` (this remark is not formalized). For `p` not close to `2`, for instance `p = 1`, there is numerical evidence and no proof. No theorem of the paper is affected.

## What is proved

All the numbered results of the paper with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `HilbertPoints`.

| Paper | Lean | File |
|---|---|---|
| Lemma 2.1 (Shapiro) | `lemma_2_1` | `Duality.lean` |
| Theorem 2.2, and (1.3): duality | `theorem_2_2_a`, `theorem_2_2_b` | `Duality.lean` |
| Corollaries 2.3, 2.5 | `corollary_2_3`, `corollary_2_5` | `Duality.lean` |
| Corollary 2.4: supporting hyperplanes | `existsUnique_isSupportingHyperplane`, `corollary_2_4` | `Hyperplane.lean` |
| Theorem 1.1: one variable | `theorem_1_1` | `OneVariable.lean` |
| Theorem 1.2: the formula for `P(\|φ\|^{p-2} φ)`; (3.6), (3.7), (3.8) | `theorem_1_2`, `isRieszProj_lin`, `eq_3_6`, `eq_3_7`, `eq_3_8` | `LinearFormula.lean`, `EvenPowers.lean`, `DiscMeans.lean` |
| Lemmas 3.1, 3.3 | `lemma_3_1`, `lemma_3_3` | `Subharmonic.lean` |
| Theorems 1.3, 1.4, Lemma 3.2, (3.10), the case `d = 2` | `theorem_1_3`, `theorem_1_4`, `lemma_3_2`, `isHilbertPoint_lin_iff`, `sameModulus_of_isHilbertPoint_two_variables` | `LinearHilbert.lean` |
| Lemma 4.1 | `lemma_4_1` | `Circles.lean` |
| Assertions (i)–(iv), Theorem 4.2, two variables | `iterate_step_eq_zero`, …, `tendsto_iterate_step`, `theorem_4_2` | `Dynamics.lean` |
| Lemma 1.5: critical points | `lemma_1_5` | `Critical.lean` |
| Lemma 5.1, Theorem 5.2, (1.6) for `p ≥ 2` | `lemma_5_1`, `theorem_5_2`, `theorem_5_2_isLeast`, `eq_1_6` | `Khinchin.lean` |
| The limit in Theorem 5.2 | `tendsto_khinchin`, `tendsto_integral_norm_rpow` | `Khinchin.lean`, `SteinhausLimit.lean` |
| Theorem 6.1 | `theorem_6_1` | `FourMonomials.lean` |
| Theorem 6.2, (6.2)–(6.4), finitely many `p` | `theorem_6_2`, `eq_6_2`, `eq_6_3`, `eq_6_4`, `finite_setOf_isHilbertPoint_cubic` | `Example.lean`, `ExampleMoments.lean`, `HalfPlane.lean` |
| (6.6), (6.7), the recursions | `eq_6_6`, `eq_6_7`, `coeff_dualFun_sum_add_two` | `Recursions.lean` |
| Conjecture 3.1 is false (not in the paper) | `not_conjecture31`, `eventually_exists_isHilbertPoint` | `Counterexample.lean` |

**All the theorems of the paper are true.** Some steps of the proofs need an argument, for instance in Theorem 2.2 (a) for `p < 2`; they are in [`NOTEBOOK.md`](NOTEBOOK.md) and in the corrected paper in `fixed/`.

Not formalized: (1.6) for `p < 2` with the best lower constant (Sawa, König–Kwapień), which the paper quotes and does not use; Question 4.1, which is open (it is stated as `Question41`); the numerical evidence, and some remarks. The complete list is in [`blueprint/README.md`](blueprint/README.md).

## Statements

- The definitions are in [`HilbertPoints/Defs.lean`](HilbertPoints/Defs.lean).
- The torus is `ι → Circle` with its Haar measure of mass 1, `ι = Fin d` in the paper. In Section 2 the set `ι` of variables can be countable.
- `H^p` is the space of functions of `L^p` whose Fourier coefficients vanish outside `ℕ₀^d` (`MemHardy`).
- For `p < 2`, "`f` is orthogonal to `φ`" means that `f` is a limit in `H^p` of analytic polynomials orthogonal to `φ` (`IsOrthogonal`), as in the paper.
- The polynomial `∑ c_j z_j` is `lin c`, and the operator `𝒫_p` of Section 4 acts on the coefficients (`step`).

## Repository

| Path | Content |
|---|---|
| `HilbertPoints/` | the formalization; `HilbertPoints/Torus/` is copied from the formalization of MR4386412 |
| `HilbertPointsChallenge.lean`, `HilbertPointsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 67 main theorems. `HilbertPointsChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `HilbertPoints/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `HilbertPoints/` are `propext`, `Classical.choice` and `Quot.sound`.
- `HilbertPoints/` has 28 files and about 12560 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.4.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build HilbertPoints
```
