# Implementation notes of worker `cex` (`Recursions`, `Counterexample`)

Both modules are complete; no statement was changed. `not_conjecture31` still depends on `sorryAx`
only through the other modules (see the list below).

## Theorems of other modules used by `not_conjecture31`
`isHilbertPoint_lin_iff`, `radialMean_eq_integral_areaD`, `radialMean_eq_of_norm_eq`,
`exists_lintegral_areaD_le`, `rieszCoeff_eq`, `continuousAt_rieszCoeff`, `isRieszProj_lin`,
`ae_lin_ne_zero`, `integrable_mul_conj_mono` (proved), the instance `IsProbabilityMeasure areaD`.

## Deviations from the written proof
* `eventually_radialMean_zero_lt`: no Fatou lemma. For `q = p - 2 < 0`, a.e. in `w`,
  `‖b w + z₁ + z₂‖^q ≥ (‖z₁+z₂‖ + b)^q`; the right side tends to `A` by dominated convergence.
* `r₁(0)`: `r₁ + r₂ = ∫ |φ₀|^p` directly from the definition of `rieszCoeff` (`r₃` is not needed).
* `eventually_radialMean_two_lt`: dominated convergence once, on `𝕋³ × 𝔻`, with the dominator
  `4 (x^{-1/2} + x)`, for `q ∈ (-1/4, 0)`. `J₁` and `J₃` are one lemma: average in `z₂`
  (invariance of the Haar measure), Jensen, rotation of the disc.
* (6.6): as in the blueprint (recursion instead of analytic continuation).

## For a common library
* `recursions_integral_haarC`: `∫ w : Circle, h w ∂haarC = Real.circleAverage h 0 1`.
* `recursions_integral_norm_add_rpow`: `∫ |z_i + z_j|^a = Γ(a+1)/Γ(a/2+1)²`, `i ≠ j`, `a > -1`.
* Private in `Counterexample`: rotation invariance of `areaD`; `ae_add_ne_zero`
  (`a w + c ≠ 0` a.e.); `|(x^q-1)/q| ≤ 4(x^{-1/2}+x)` for `-1/4 ≤ q < 0`.
* Private in `Recursions`: `∫₀^{π/2} cos^a` for `a > -1` (from MR4198688, via Tau Ceti Beta).

## Paper (NOTEBOOK)
* Conjecture 3.1 is false for `d = 3` (`not_conjecture31`).
* (6.6): the analytic continuation from even `p` in the paper needs a growth bound that is not
  given; the recursion `(p/2+k) b_{k+1} = (p/2-k) b_k` avoids it.
