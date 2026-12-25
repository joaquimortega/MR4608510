# Notes of `dedup`: library and project duplicates (Q1, Q2)

`Example.lean` and `HalfPlane.lean` were not touched, nor the section of `mul_arg_le_arg`.

## One public declaration instead of copies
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
| integrability of `|c_j w + ∑_{i≠j} c_i z_i|^q` | `integrable_norm_add_rest` (`DiscMeans`, now public) | `integrable_rest_rpow`, `norm_rest_le` (`Counterexample`) |
| `|φ|^{p-2}φ` measurable, `φ = lin c` | `measurable_dualFun_lin` (`LinearFormula`) | inline in `Critical` |
| `|w| < 1` a.e., `a w + c ≠ 0` a.e. on the disc | `ae_norm_lt_one_areaD`, `ae_mul_add_ne_zero_areaD` (`DiscMeans`) | `Counterexample`, inline in `DiscMeans`, `Subharmonic` |
| rotations of the disc, `|a w + C x|^q` integrable | `measurePreserving_rotation_areaD`, `integrable_norm_mul_add_rpow` (`DiscMeans`; the second is private again) | `integral_areaD_rotation`, `integrable_norm_add_rpow` (`Counterexample`) |
| `x ↦ x^r` Lipschitz on `[0, M]` | `abs_rpow_sub_rpow_le` (`Torus/Orthogonality`, now public) | copy in `Critical` |
| equal moduli give equal radial means | `radialMean_eq_of_norm_eq` (`DiscMeans`) | `radialMean_eq_of_coeff_eq` (`Khinchin`) |

`LinearHilbert.sq_eLpNorm_two_lin` now uses `integral_norm_lin_sq`.
`recursions_integral_norm_add_rpow` is renamed `integral_norm_add_rpow`.

## Replaced by library lemmas
* the finiteness of `∫_𝔻 |u|^q`: `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`.
* `fm_cont_dual`: `AnalysisToolkit.continuous_norm_rpow_sub_two_mul`.
* `integrable_translate`: `Integrable.comp_mul_left`.
* `recursions_integral_haarC` → `AnalysisToolkit.integral_circle_eq_circleAverage` (the Tau Ceti
  import of `Recursions` for it is gone).
* The bound of `lin` by `card ι * ‖x‖` in `Critical` now follows from `norm_lin_le` and
  `Pi.sum_norm_apply_le_norm`.

`check_statements.py statements-2` reports the two public `recursions_` names above as missing, for
these reasons; no other public statement changed.

## Left as they are
* Searched without finding a replacement: `one_le_toReal`, `linFormula_exists_antideriv` (no
  antiderivative of polynomials), `one_norm_exp_sub_one` (Mathlib's bound asks `‖w‖ ≤ 1`),
  `two_le_of_holderConjugate`, `abs_rpow_sub_rpow_le`, `measurePreserving_toCircle`.
  `sum_exp_zpow` was not searched. The other private helpers are specific to their proofs; no
  systematic library search was made for each of them.
* `norm_rieszCoeff`, `radialMean_const_mul` (`Dynamics`): used only there.
* The private instance for `Measure.haarMeasure ⊤` in `Torus/Nonvanishing`: the statements of that
  file are written with this measure and not with `haarC`.
* Thin specializations: `sq_add_sq_of_norm2` (`Dynamics`), `fm_norm2` (`FourMonomials`),
  `one_ae_norm_le` (`OneVariable`).
* Polar coordinates in the disc (`lintegral_areaD`, `integral_areaD`) are statements of `DiscMeans`;
  their proofs were not rewritten with the polar coordinate lemmas of AnalysisToolkit.
