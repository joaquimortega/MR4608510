# Notes on `DiscMeans`

All statements proved as frozen; none is false or has an unused hypothesis.

## Deviations from the written proof
- `exists_lintegral_areaD_le`, `q < 0`: no Jacobian. `|aw+c|^q = |a|^q |w+c/a|^q`,
  `t^q ≤ 1 + 1_{t<1} t^q`, and translation invariance of the area give the constant
  `|a|^q (1 + ∫_𝔻 |u|^q dA)`.
- `eq_3_8`: no skew product on `𝕋 × 𝔻`; `|(aw+b)z + c| = |aw + (b + c z̄)|` gives integrability.
- `integrable_norm_linAt_rpow`, `radialMean_eq_integral_areaD`: one identity in `∫⁻`
  (`lintegral_torus_disc`) for functions that do not depend on the angle of `z_j`.
- `radialMean_congr`, `radialMean_comp_equiv`, `radialMean_eq_of_norm_eq`: change of variables
  in the inner integral for each `r`, valid for every `q` (no integrability).

## Lemmas useful for a common library (private here)
- `lintegral_exp_Ioo`: `∫⁻ θ ∈ (-π, π), F (e^{iθ}) = 2π ∫⁻ F dm₁`.
- `lintegral_areaD`, `integral_areaD`: polar coordinates in the unit disc.
- `lintegral_areaD_norm_rpow_ne_top`: `|u|^q` integrable on the disc for `q > -2`.
- `integrable_norm_mul_add_rpow`: `|a w + C x|^q` integrable on `X × 𝔻`, `C` bounded.
- `measurePreserving_rotation_areaD`, `exists_eq_norm_mul_circle`.
- `measurePreserving_mul_mulSingle`: `(z, u) ↦ z δ_j(u)` preserves the Haar measure of the torus
  (also private in `Torus/Nonvanishing.lean`; should be public there).
- The `toCircle` push-forward argument inside `lintegral_exp_Ioo` is adapted from the private
  `measurePreserving_toCircle` of `Torus/Nonvanishing.lean` (period `2π` here).
