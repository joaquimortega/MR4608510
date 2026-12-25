# C. `1`-homogeneous polynomials (Section 3 and Lemma 4.1)

`φ(z) = ∑ c_j z_j = lin c`, `φ_j(z,r) = linAt c j r z = lin (update c j (r c_j)) z`,
`I_j = radialMean (p-2) c j`. `dA` is the area of the disc `𝔻` with `A(𝔻) = 1`, and `dm₁`, `dm_d`
are the Haar measures of `𝕋`, `𝕋^d`.

## `EvenPowers`

`lin_pow` is the multinomial theorem. `coeff_lin_pow_mul_conj_pow`: multiply the expansions of
`φ^m` and `conj φ^n` and use the orthogonality of the monomials. `integral_norm_lin_pow`:
`m = n` and the coefficient at `0`. `integral_norm_lin_pow_le`: `binom(n;α)² ≤ n! binom(n;α)`,
and the multinomial theorem for `(∑|c_j|²)^n`. `integral_norm_lin_sq`: orthogonality.

**(3.6).** We have `|φ|^{2n}φ = φ^{n+1} conj(φ)^n`, and in the coefficient of `z_j` only the pairs
`(β + e_j, β)` with `|β| = n` contribute. Since
`binom(n+1; β+e_j) = binom(n;β)(n+1)/(β_j+1)`, the coefficient is
`(n+1) c_j ∑_{|β|=n} binom(n;β)² |c^β|²/(β_j+1)`. No reduction to `c_j > 0` is needed. The paper
computes the coefficient with `A` and `B_{j,k}` (NOTEBOOK C1). By `integral_norm_lin_pow` for
`φ_j(·,r)` and `∫₀¹ r^{2β_j} 2r dr = 1/(β_j+1)`, the sum is `I_j` with the exponent `2n`.

## `DiscMeans`

**Polar coordinates** (`lintegral_areaD`, `integral_areaD`): `A = dxdy/π`, `dm₁ = dθ/2π`. So
`(r, z) ↦ r z` maps `2r dr × dm₁(z)` on `(0,1] × 𝕋` to `dA`.

**Convergence** (`exists_lintegral_areaD_le`). Let `q > -2`, `a ≠ 0`, `|c| ≤ R`. If `q ≥ 0`, then
`∫_𝔻|aw+c|^q dA ≤ (|a|+R)^q`. If `q < 0`, write `|aw+c|^q = |a|^q |w+c/a|^q` and use
`t^q ≤ 1 + 1_{t<1} t^q`. The area is invariant under translations, so the integral is at most
`|a|^q (1 + ∫_𝔻 |u|^q dA(u))`, which is finite. `integrable_discMean` follows with Tonelli.

**Rotations** (`discMean_norm`). Rotate `w` and `z` and multiply `aw+bz+c` by a unimodular number.

**(3.8)** (`eq_3_8`, and `ofReal_discMean` for nonnegative integrals). Rotate `w ↦ wz`. The
integrand `|(aw+b)z+c|^q` is integrable on `𝕋 × 𝔻`, since `|(aw+b)z+c| = |aw+(b+c z̄)|`. Apply
Fubini and a rotation of `𝕋` that replaces `aw+b` by `|aw+b|`. The second form is needed in
Lemma 4.1, where `∫_𝕋|Rz+c|^q` can be `∞`.

**The integrals `I_j` as integrals over the disc.** Let `F(w,z) ≥ 0` not depend on `z_j`. Then
`∫₀¹ ∫ F(r z_j, z) dm_d(z) 2r dr = ∫ ∫_𝔻 F(w,z) dA(w) dm_d(z)`: replace `z_j` by `u z_j`, average
in `u ∈ 𝕋`, and use polar coordinates. With `F = |c_j w + ∑_{i≠j} c_i z_i|^q` this gives, for
`q > -2` and `c_j ≠ 0`, the convergence of `I_j` (`integrable_norm_linAt_rpow`) and
`radialMean_eq_integral_areaD`. An average in `z_k ↦ u z_k` then gives
`radialMean_eq_integral_discMean`, for `k ≠ j`; the integrand of that formula is integrable
(`integrable_discMean_sum`).

**Symmetries.** `radialMean_congr`: `z ↦ (e^{iθ_i} z_i)` preserves the Haar measure.
`radialMean_comp_equiv`: permutation of the variables. Both are changes of variables for each `r`,
and hold for every `q`. `radialMean_eq_of_norm_eq`: `c ∘ swap j k` has the moduli of `c`.
`radialMean_pos`: for every `z`, `c_j w + ∑_{i≠j} c_i z_i` vanishes for at most one `w`, so the
inner integral in `radialMean_eq_integral_areaD` is positive.

## `LinearFormula` (Theorem 1.2)

**`isRieszProj_of_homogeneous`.** Let `ψ(uz) = uψ(z)` for `u ∈ 𝕋`. By Example 2.2 with `m = 1`,
the coefficients of `ψ` vanish unless `|α| = 1`. And `α ∈ ℕ₀^d`, `|α| = 1` means `α = e_j`. So
`Pψ = ∑ ψ̂(e_j) z_j`. `ae_lin_ne_zero`: a nonzero function of `H^1` is nonzero a.e.

**(3.7).** Let `C = (∑|c_j|)²` and `D f(x) = (x f(x))'`. By (3.6) and linearity, (3.7) holds for
polynomials `f` (`D x^n = (n+1)x^n`). Let `f ∈ C¹[0,C]` and `ε > 0`. Take a polynomial `q` with
`|f' - q| < ε` on `[0,C]` (Weierstrass), and `Q' = q` with `Q(0) = f(0)`. On `[0,C]` we have
`|f - Q| ≤ εC` and `|Df - DQ| ≤ 2εC`. So the two sides of (3.7) for `f` differ by at most a
constant times `ε`.

**`rieszCoeff_eq_zero`** (every real `p`): if `c_j = 0`, then `|φ|^{p-2}φ` does not depend on
`z_j`; replace `z_j` by `-z_j`.

**`rieszCoeff_eq`.** The case `c_j = 0` is `rieszCoeff_eq_zero`. If `c_j ≠ 0`, use (3.7) for
`f(x) = (δ+x)^s`, `s = p/2-1 ≥ -1/2`, `δ = δ_n = 1/(n+1)`, and let `n → ∞`.
* Left side. With `S = ∑|c_j|` we have `(δ+|φ|²)^s |φ| ≤ max((1+S²)^s S, S^{2s+1})`, since
  `p ≥ 1`. And `φ ≠ 0` a.e.
* Right side. Here `x = |φ_j(z,r)|² > 0` for a.e. `(r,z)`. For `x > 0`,
  `Df(x) = (δ+x)^s (1 + s x/(δ+x))`. It satisfies `|Df(x)| ≤ x^s` if `s < 0`, integrable by
  `integrable_norm_linAt_rpow` (`2s = p-2 > -2`), and `|Df(x)| ≤ (1+s)(1+C)^s` if `s ≥ 0`. Also
  `Df(x) → (1+s) x^s = (p/2) x^{p/2-1}`.

Use dominated convergence on `(0,1] × 𝕋^d`. The paper appeals to Fubini here (NOTEBOOK B21).

**`continuousAt_rieszCoeff`.** `r_j(c) = ∫|φ_c|^{p-2} φ_c z̄_j`. If `c_n → c ≠ 0`, the integrands
converge a.e. and are bounded by `(∑|c_{n,j}|)^{p-1}`.

**Theorem 1.2** is `isRieszProj_lin` with these coefficients. If `c_j = 0` and `p = 1`, the integral
`I_j` may diverge (`c = (1,1,0)`: `∫|z₁+z₂|^{-1} = ∞`); the term `j` is `0` (NOTEBOOK A4).

## `Subharmonic`

**`integral_haarC_mono`**: `|z+c|^q`, `q > 0`, is subharmonic, so its means over the circles of
radius `R` increase with `R`.

**`norm_rpow_lt_integral_haarC`** (strict mean value inequality, NOTEBOOK A2). If `c = 0`, it says
`0 < R^q`. If `0 < R < |c|`, the function `g(z) = (1 + Rz/c)^{q/2}` is holomorphic near the closed
disc, `g(0) = 1`, and `g` is not identically `1` on `𝕋`. Hence
`∫|g|² = 1 + ∫|g-1|² > 1`, that is `|c|^q < ∫|Rz+c|^q`. If `R ≥ |c| > 0`, compare with a smaller
radius by monotonicity.

**(3.9)**: `|a+bw|² - |aw+b|² = (a²-b²)(1-|w|²)`.

**Lemma 3.1.** Let `q = p-2 > 0` and `M(R) = ∫_𝕋|Rz+c|^q`. By (3.8),
`discMean q a b c = ∫_𝔻 M(|aw+b|) dA(w)` and `discMean q b a c = ∫_𝔻 M(|a+bw|) dA(w)`. By (3.9)
and monotonicity, `M(|aw+b|) ≤ M(|a+bw|)`. *Strictness* (the paper only quotes subharmonicity):
`M` is continuous, and at `w = -b/a` the two values are `M(0) = |c|^q < M(a - b²/a)`. So the
inequality is strict in a neighbourhood of `-b/a`.

**`radialMean_lt`.** `radialMean_eq_integral_discMean` for `(j,k)` and `(k,j)`, `discMean_norm`,
Lemma 3.1 for every `z`, and integrate.

**Lemma 3.3.** For two variables, `radialMean_eq_integral_discMean` (with `c = 0` there) and (3.8)
give `I₁ = ∫_𝔻|aw+b|^{p-2} dA` and `I₂ = ∫_𝔻|a+bw|^{p-2} dA`. Now use (3.9), `p-2 < 0`, and
`aw+b ≠ 0` a.e.

## `LinearHilbert`

**(3.10)**: by Theorems 2.2 (a) and 1.2, `φ` is a Hilbert point if and only if there is `l > 0` with
`(p/2) c_j I_j = l c_j` for all `j`. Since `I_j > 0` if `c_j ≠ 0`, this says that these `I_j` are
equal.

**Theorem 1.3**: `radialMean_eq_of_norm_eq`; the case `p = ∞` is the limit
(`isHilbertPoint_top_of_eventually`).

**Lemma 3.2.** If there are no variables, the left side is `0`. Otherwise `{α : |α| = 1}` is a
coset, so the projection onto it is contractive in `L^p` (`IsCoset.isContractiveLp`), and by
uniqueness of the coefficients it is `P₁`. The formula `P₁f(z) = ∫ f(ζz) ζ̄ dm₁(ζ)` of the paper is
`lin_coeff_eq_integral`.

**`eLpNorm_top_lin`**: the value at `z_j = c̄_j/|c_j|` and continuity.
**`dualNorm_top_lin`**: `⟨g,φ⟩ = ∑ ĝ(e_j) c̄_j ≤ max|c_j| ∑|ĝ(e_j)| = max|c_j| ‖P₁g‖_∞
≤ max|c_j| ‖g‖_∞`; take `g = z_j` for the other inequality.

**Theorem 1.4.** For `p < ∞` use (3.10) and `radialMean_lt`. For `p = ∞`, Theorem 2.2 (b) gives
`(∑|c_j|) max|c_j| = ∑|c_j|²`, so `|c_j| (max - |c_j|) = 0` for all `j`.

**Two variables**: for `p > 2` this is Theorem 1.4; for `p < 2` use (3.10), `radialMean_congr`,
Lemma 3.3 and the symmetry of the two variables.

**`sum_norm_le_sqrt_card_mul_norm2`**: Cauchy–Schwarz with equality, from
`∑_{i,j}(|c_i|-|c_j|)² = 2(d ∑|c_j|² - (∑|c_j|)²)`.

**`isHilbertPoint_sum_pow`**: `F(z) = φ(z^m)`. The map `z ↦ z^m` preserves the Haar measure. The
coefficient of `G(z^m)` at `mβ` is `Ĝ(β)`, and it is `0` outside `mℤ^d` (if `m ∤ α_j`, multiply
`z_j` by `e^{2πi/m}`: `G(z^m)` does not change, and the coefficient is multiplied by
`e^{-2πiα_j/m} ≠ 1`). And `mβ ∈ ℕ₀^d ⇔ β ∈ ℕ₀^d`. So `P(|F|^{p-2}F) = lF`. The case `p = ∞` is
again the limit.

## `Circles` (Lemma 4.1)

**`mul_arg_le_arg`.** As in the paper, let `F(x) = arg(1+xe^{iθ}) - x arg(x+e^{iθ})`,
`0 < θ < π`. Then `F(1) = 0`. For `x > 0` let `N = 1 + 2x cos θ + x² > 0`. Then
`d/dx arg(1+xe^{iθ}) = sin θ/N` and `d/dx arg(x+e^{iθ}) = -sin θ/N` (imaginary parts of the
derivatives of the logarithm; both numbers have positive imaginary part). So
`F' = (x+1) sin θ/N - arg(x+e^{iθ})`. For `x ≥ 1`,
`arg(x+e^{iθ}) = arctan(sin θ/(x+cos θ)) ≤ sin θ/(x+cos θ)`, whence
`F' ≥ sin θ (1-cos θ)(x-1)/(N(x+cos θ)) ≥ 0`.
(The law of sines gives a simplification without derivatives, NOTEBOOK C3.)

**`lintegral_areaD_le`**: for `x > 1` and `Φ ≥ 0`,
`∫_𝔻 Φ(|x+w|) dA ≤ x ∫_{|1+xw|>x-1, |w|<1} Φ(|1+xw|) dA`. Put `u = x+w` on the left and
`u = 1+xw` on the right (`dA(w) = x^{-2} dA(u)`). The inequality reads
`∫_{|u-x|<1} Φ(|u|) dA ≤ x^{-1} ∫_{|u-1|<x, |u|>x-1} Φ(|u|) dA`. In polar coordinates
`u = re^{it}`, `|t| < π`, it is enough to compare for each `r` the lengths of the two arcs.
If the left arc is empty, there is nothing to prove. Otherwise `x-1 < r < x+1`, and there is
`θ ∈ (0,π)` such that `w = x+e^{iθ}` and `v = 1+xe^{iθ}` have modulus `r`
(`r² = 1 + 2x cos θ + x²`). Let `β = arg w`, `α = arg v`. Comparing cosines, the left arc is
contained in `(-β, β)`, and `(-α, α)` is contained in the right arc. So it is enough that
`xβ ≤ α`, which is `mul_arg_le_arg`. These arcs are the densities `A₁'`, `A₂'` of the paper, where
the range of `r` and the normalization of the area have slips (NOTEBOOK B10).

**Lemma 4.1.** Let `q = p-2 ≥ -1`. Dividing by `b` (homogeneity), we have `a = x > 1`, `b = 1`.
Let `M(R) = ∫_𝕋|Rz+c|^q ∈ [0,∞]`. By `ofReal_discMean`, `discMean q x 1 c = ∫_𝔻 M(|1+xw|) dA` and
`discMean q 1 x c = ∫_𝔻 M(|x+w|) dA` (the paper interchanges the two, NOTEBOOK B20). By
`lintegral_areaD_le`, `∫M(|x+w|) ≤ x ∫_{|1+xw|>x-1} M(|1+xw|)`. This is smaller than
`x ∫_𝔻 M(|1+xw|)`: the set `{|1+xw| < x-1}` has positive measure in `𝔻`, `M(R) > 0` for `R > 0`
(and `1+xw = 0` only for `w = -1/x`), and the integrals are finite. So the paper's
comparison is made after the integration over `z`, for the radial function `M`.

**`mul_radialMean_lt`**: if `c_k = 0`, the left side is `0` and `I_j > 0`. Otherwise argue as in
`radialMean_lt`.
