# Quality pass (Tau Ceti filters)

The pass was made on 2026-12-25 by agents that had not written the proofs, following `GUIDE_quality.md`: one for the duplicates in all the modules, and four for the rest, each on a group of modules. `Defs.lean` was not changed. Of the statements of the tag `scaffold-reviewed` one was changed: `khinchin_le_norm2` lost the hypothesis `1 ≤ p`, which is not needed.

## Mechanical checks on the final tree
* `scripts/lbuild HilbertPoints`: success, no warning (Mathlib standard linter set). The challenge and solution files build too.
* `#lint in HilbertPoints` (14 linters): 737 declarations plus 433 generated ones, no error.
* Axioms of all the constants of `HilbertPoints/` (1173, of which 1065 theorems, private and generated ones included): `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: no statement changed except the one above.
* `scripts/check_constants.sh`: the 178 constants of `HilbertPointsChallenge.lean` (67 main theorems) are equal to those of the project.
* `scripts/check_binders.py HilbertPoints`: one place, (3.8), looked at: correct. `NatBinders`: only indices, dimensions and exponents.
* No `sorry`, `axiom`, `native_decide` or `set_option` in `HilbertPoints/`. No declaration has more than 60 lines, no file more than 1500.

## Q1. Library duplicates
Replaced by library lemmas:
* the integral of `|u|^q` over the disc: `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`;
* the integral over the circle as an average: `AnalysisToolkit.integral_circle_eq_circleAverage`;
* continuity of `|w|^{q-2} w`: `AnalysisToolkit.continuous_norm_rpow_sub_two_mul`;
* monotonicity of the integral means of `|z + c|^q`: `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow`;
* `Integrable.comp_mul_left`, `Pi.sum_norm_apply_le_norm`, `isUnit_one_sub_of_norm_lt_one`, `Real.rpow_add_one'` of Mathlib.

Left, since no library lemma was found: the uniqueness theorem in the half-plane (`eq_zero_of_natCast_eq_zero`), the holomorphy of `s ↦ ∫ F^{2s} G` (`differentiableOn_integral_rpow`), the antiderivative of a polynomial, `abs_rpow_sub_rpow_le`, `measurePreserving_toCircle` for any period. The searches were by name and keyword, and not every small private lemma was searched.

## Q2. Project duplicates
One public declaration instead of the copies:

| Fact | Declaration (module) | Removed |
|---|---|---|
| `haarC` is a probability and a Haar measure | instances (`Torus/Basic`) | copies in `DiscMeans`, `Subharmonic`, `Circles`, `SteinhausLimit`, local `have`s |
| `toCircle` preserves Haar measure, any period | `measurePreserving_toCircle` (`Torus/Basic`) | copy in `Nonvanishing`, inline proof in `DiscMeans` |
| `(z, u) ↦ z δ_j(u)` preserves Haar measure | `measurePreserving_mul_mulSingle` (`Torus/Basic`) | copies in `DiscMeans`, `Nonvanishing` (`measurePreserving_rotate`), inline in `Counterexample` |
| continuity and bound of `lin c`; `linAt` as `lin` | `continuous_lin`, `norm_lin_le`, `linAt_eq_lin` (`Basic`) | copies in `Critical`, `Khinchin`, `SteinhausLimit`, `LinearFormula`, `EvenPowers` |
| `lin c` as a trigonometric polynomial | `linPoly`, `lin_eq_trigPoly` (`LinearFormula`) | copy in `LinearHilbert` |
| `⟨f, g⟩` swapped, constant multiples | `pairing_swap`, `pairing_const_mul_left`, `pairing_const_mul_right` (`Basic`) | `Duality`, inline in `Hyperplane` |
| continuous functions on the torus are integrable and in `L^p` | `integrable_of_continuous_haarT`, `memLp_of_continuous_haarT` (`Torus/Basic`) | `fm_integrable`, `linFormula_integrable`, `memLp_of_continuous`, inline copies |
| average over one variable | `integral_eq_integral_integral_mulSingle` (`Torus/Basic`) | `integral_eq_integral_mulSingle` (`Counterexample`), inline in `DiscMeans` |
| Fourier coefficients of a translate | `coeff_translate` (moved to `Torus/Basic`) | second proof in `Nonvanishing` |
| `(w, z) ↦ (w,…,w) z` preserves Haar measure | `measurePreserving_diagonal_mul` (`Sufficiency`, now public) | inline in `LinearHilbert` |
| `z ↦ z_j / z_i` preserves Haar measure | private `measurePreserving_mul_inv_apply` (`Recursions`) | two inline copies |
| `norm2` as a norm, positivity, homogeneity, square | `norm2_*`, `sq_norm2` (moved from `Critical` to `Basic`, text unchanged) | inline in `LinearHilbert`, `FourMonomials` |
| equal moduli differ by a unimodular factor | `exists_eq_mul_circle_of_norm_eq` (`DiscMeans`) | `exists_eq_norm_mul_circle`, inline in `radialMean_congr`, `khinchin_congr` |
| `rieszCoeff` at a real coefficient | `rieszCoeff_of_eq_ofReal` (`LinearFormula`) | inline in `Khinchin`, `Counterexample` |
| integrability of `\|c_j w + ∑_{i≠j} c_i z_i\|^q` | `integrable_norm_add_rest` (`DiscMeans`, now public) | `integrable_rest_rpow`, `norm_rest_le` (`Counterexample`) |
| `\|φ\|^{p-2}φ` measurable, `φ = lin c` | `measurable_dualFun_lin` (`LinearFormula`) | inline in `Critical` |
| `\|w\| < 1` a.e., `a w + c ≠ 0` a.e. on the disc | `ae_norm_lt_one_areaD`, `ae_mul_add_ne_zero_areaD` (`DiscMeans`) | `Counterexample`, inline in `DiscMeans`, `Subharmonic` |
| rotations of the disc, `\|a w + C x\|^q` integrable | `measurePreserving_rotation_areaD`, `integrable_norm_mul_add_rpow` (`DiscMeans`; the second is private again) | `integral_areaD_rotation`, `integrable_norm_add_rpow` (`Counterexample`) |
| `x ↦ x^r` Lipschitz on `[0, M]` | `abs_rpow_sub_rpow_le` (`Torus/Orthogonality`, now public) | copy in `Critical` |
| equal moduli give equal radial means | `radialMean_eq_of_norm_eq` (`DiscMeans`) | `radialMean_eq_of_coeff_eq` (`Khinchin`) |

`LinearHilbert.sq_eLpNorm_two_lin` now uses `integral_norm_lin_sq`.

Later additions: `norm_pow_two_mul_mul_self` and `dualFun_two_mul_add_one` (`EvenPowers`) for `|f|^{2n} f = f^{n+1} conj(f)^n`; `norm_eq_inv_sqrt_card_of_sameModulus` (`Critical`), shared by `Dynamics` and `Khinchin`; `eLpNorm_two_trigPoly` (`Torus/Average`); `lintegral_pi_fin_three` (`ExampleMoments`). No name is declared twice.

Left: the fact that `α ∈ ℕ₀^d` with `|α| = 1` is a unit vector (`LinearFormula`, `LinearHilbert`); the step from the radial integral to an integral on a product (`DiscMeans`, `LinearFormula`); an argument on open sets of positive area (`Subharmonic`, `Circles`); the private instance for `Measure.haarMeasure ⊤` in `Torus/Nonvanishing`, whose statements are written with this measure.

## Q3. Hypotheses and imports
`khinchin_le_norm2` (above). Imports that are not needed were removed in `Counterexample`, `Circles`, `Subharmonic`, `Example`, `Basic`; imports used only in proofs are not public in `Counterexample`, `Dynamics`, `Example`, `FourMonomials`, `Recursions`. The other imports were not tested one by one.

## Q4. Proofs
The 21 declarations of more than 60 lines were split into private lemmas or shortened. The mathematical arguments are the same. `exists_memHardy_exp` is used in the proof of Theorem 1.1. The inequality for the arcs in Lemma 4.1 (`mul_arg_le_arg`) has the proof of the paper.

## Q5. Names and docstrings
Every declaration has a docstring. Technical prefixes of private lemmas were replaced by names that say what is proved. The provenance lines of `Torus/*` (MR4386412) and of the integral of `cos^a` (MR4198688) stay.

## Q6. Blueprint
The documents A–F describe the final proofs.
