# Notes of the implementer `exam` (HalfPlane, Example, ExampleMoments)

All statements of `HalfPlane` and `Example` are proved (they use theorems of `Basic`, `Duality`,
`EvenPowers`, `LinearFormula` that are `sorry` in this branch).

## Deviations from `E_examples.md`
- New module `ExampleMoments` (computations): the estimate for `p = ∞`, the multinomial identities of
  (6.3)/(6.4), the polydisc integrals, the integrability of `|ζ₁+ζ₂+ζ₃|^{-1/2}`. No public statement moved.
- `HalfPlane`: reduction to bounded `f` with `(1+s)^{-k}` (the extra `-2` is not needed).
- `p = ∞`: explicit `ε = 1/1000`, bound `3 - 1/4000`; no compactness.
- `p = 6`: taken from the formula at even integers, since `0^{2s}·0^{-2} ≠ 0^{p-6}` at `s = 1` in Lean;
  the continuation is used for `p ≠ 6` only.
- `eq_6_4` positivity: the integrand is positive on a product of small discs around `1/4`.
- `4 < p` in Theorem 6.2 and nonvanishing at `p = 6` in the finiteness theorem use `eq_6_4`.
- `|ψ|^{-1/2}`: `|z + c| ≥ |Im (z ū)|` with `c = |c| u`, and `|Im z|^{-1/2}` is integrable on the circle
  because `|Im w|^{-1/2}` is integrable on the disc (polar coordinates, `lintegral_areaD`).
- `r₁ = r₂ = r₃ > 0`: `rieszCoeff_eq`, `radialMean_eq_of_norm_eq`, `radialMean_pos`.

## Mistakes of the paper (NOTEBOOK)
None found in the statements of Theorem 6.2, (6.2)–(6.4).

## Lemmas useful for a common library
- `eq_zero_of_natCast_eq_zero` (uniqueness in the right half-plane, positive integers),
  `differentiableOn_integral_rpow` (holomorphy of `∫ G F^{2s}`).
- In `ExampleMoments` (private there): orthogonality of `w^a w̄^b g(|w|)` on the disc; `|y|^{-1/2}` on
  `[-1,1]`; `∫_𝕋 |z+c|^{-1/2}` bounded uniformly in `c`.
- In `Example` (private): Fourier coefficients of `H ∘ monoMap a` at `∑ k_i a_i` are those of `H` at `k`.
