# Notes of `khin` (SteinhausLimit, Khinchin)

## Deviations from the written proof (small)
- `integral_abs_rpow_gaussianReal`: the complex Gaussian is the finite, not normalized, measure
  `e^{-|w|²/2} dA(w)` on `ℂ` (no product of Gaussian laws is needed; the factor `2π` cancels).
- CLT: uniform integrability is a general private lemma: weak convergence and bounded moments of
  order `2m` give convergence of the moments of order `p < 2m`. The constant is the maximum of
  `2^m m!` and the Gaussian moment (no Fatou argument).
- Lemma 5.1: continuity of `Φ` on `[0, 1/(d+1)]` follows from the differentiability of `𝒦_p^p` at
  every `c ≠ 0` (no dominated convergence). The symmetry `I_j = I_1` is proved by swapping variables
  (`radialMean_eq_of_coeff_eq`, private).
- Theorem 5.2: the maximum is used through `isCriticalOnSphere_of_isMaxOn` of `Critical`.

## Statement
- `khinchin_le_norm2`: the hypothesis `hp : 1 ≤ p` is not used (monotonicity of the `L^p` norms on a
  probability space holds for all exponents). It is frozen, so it stays, and the unused variable
  linter warns there. Possible fix: delete `(hp : 1 ≤ p)`.

## For a common library
- `tendsto_integral_abs_rpow_of_moment_le` (SteinhausLimit, private): convergence of absolute
  moments from convergence in law and a uniform bound of higher even moments.
- `integral_abs_re_rpow`, `integral_abs_rpow_gaussianReal`: moments of rotation invariant variables
  and of the normal law.
- Coordinates `ω ↦ (ω i)_{i<d}` under `Measure.infinitePi` preserve the measure onto the finite
  torus (`measurePreserving_finCoords`, private).
