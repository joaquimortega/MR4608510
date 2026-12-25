# Notes on `Subharmonic`, `LinearHilbert`, `Circles`

All statements proved as frozen; none is false or has an unused hypothesis.

## Deviations from the written proof
- `mul_arg_le_arg`: no derivatives. With `β = arg(x + e^{iθ})`, `α = arg(1 + x e^{iθ})` one has
  `α = θ - β` and `sin α = x sin β`; so `β ≤ α`, and concavity of `sin` on `[0, π]` gives
  `x β ≤ α`.
- `lintegral_areaD_le`: no exact arc measures. For fixed `r`, `{t : |re^{it} - x| < 1} ⊆ (-β, β)`
  and `(-α, α) ⊆ {t : |re^{it} - 1| < x}`; an empty left set is the trivial case.
- `lemma_3_3`: `radialMean_eq_integral_discMean` with `c = 0` and `eq_3_8`, no rotation.

## NOTEBOOK
- Lemma 3.1: the paper only quotes subharmonicity; the strict inequality needs the strict mean
  value inequality at the radius `0` (one point `w = -b/a`) and continuity of the means in `R`.

## Lemmas useful for a common library (private here)
- `monotone_means`, `continuous_means`, `norm_rpow_lt_means` (`Subharmonic`): integral means of
  `|z + c|^q`, `q > 0`.
- `lintegral_indicator_radial` (`Circles`): polar coordinates for `1_S Φ(|u|)`.
- `lintegral_comp_one_add_mul` (`Circles`): `∫ H(1 + x w) = x^{-2} ∫ H`.
- `coeff_comp_monoMap`, `coeff_comp_monoMap_of_not_dvd`, `isRieszProj_comp_monoMap`,
  `memHardy_comp_monoMap` (`LinearHilbert`): the substitution `z ↦ z^m` on the torus.
- `lin_eq_trigPoly`, `sq_eLpNorm_two_lin` (`LinearHilbert`).
- `haarC.IsHaarMeasure` is re-proved privately in `Subharmonic` and `Circles` (also private in
  `DiscMeans`); it should be a public instance.
