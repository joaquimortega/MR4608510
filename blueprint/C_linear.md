# C. `1`-homogeneous polynomials (Section 3 and Lemma 4.1)

`φ(z) = ∑ c_j z_j = lin c`, `φ_j(z,r) = linAt c j r z = lin (update c j (r c_j)) z`, `I_j = radialMean (p-2) c j`.

## `EvenPowers`
`lin_pow`: `Finset.sum_pow_eq_sum_piAntidiag`. `coeff_lin_pow_mul_conj_pow`: multiply the expansions of `φ^m` and `conj φ^n` and use orthogonality. `integral_norm_lin_pow`: `m = n`, `κ = 0`. `integral_norm_lin_pow_le`: `binom(n;α)² ≤ n! binom(n;α)` and the multinomial theorem for `(∑|c_j|²)^n`.
**(3.6).** The paper computes the coefficient of `z_j` with `A` and `B_{j,k}` and `β = α - e_k + e_j`. Shorter, and as in the proof of Theorem 6.2: `|φ|^{2n}φ = φ^{n+1}conj(φ)^n`, and only `α = β + e_j` contributes: `binom(n+1; β+e_j) = binom(n;β)(n+1)/(β_j+1)`, so the coefficient is `(n+1)c_j ∑_{|β|=n} binom(n;β)²|c^β|²/(β_j+1)`. No reduction to `c_j > 0` is needed.
By `integral_norm_lin_pow` for `update c j (r c_j)` and `∫₀¹ r^{2β_j}2r dr = 1/(β_j+1)`, the sum is `radialMean (2n) c j` (`q = 2n` as a real exponent).

## `DiscMeans`
- `lintegral_areaD`, `integral_areaD`: polar coordinates (`Complex.lintegral_comp_polarCoord_symm`, `Complex.integral_comp_polarCoord_symm`), `A = dxdy/π`, `dm₁ = dθ/2π`.
- `exists_lintegral_areaD_le`: `u = aw + c`: `∫_𝔻|aw+c|^q dA ≤ 1 + |a|^{-2}∫_{|u|<1}|u|^q dA(u) = 1 + |a|^{-2}·2/(q+2)` if `q < 0`; `≤ (|a|+R)^q` if `q ≥ 0`.
- `integrable_discMean`: from it, with Tonelli. `discMean_norm`: rotate `w` and `z` and multiply `aw+bz+c` by a unimodular number; all are changes of variables that preserve the measures, so no integrability is needed.
- `integrable_norm_linAt_rpow`: `φ_j(z,r) = c_j r z_j + C(z)`, `C` independent of `z_j`; replace `z_j` by `u z_j`, average in `u ∈ 𝕋`, and use polar coordinates and the uniform bound (work with `∫⁻`).
- `radialMean_eq_integral_areaD`, `…_discMean`: the same change of variables and Fubini; in the second one also `z_k ↦ u z_k`. `integrable_discMean_sum`: bounded by the uniform constant.
- `radialMean_congr`: `z ↦ (e^{iθ_i}z_i)` preserves the Haar measure. `radialMean_comp_equiv`: permutation of the variables. `radialMean_eq_of_norm_eq`: `c ∘ swap j k` has the moduli of `c`. `radialMean_pos`: by `radialMean_eq_integral_areaD`; for every `z`, `c_jw + C(z)` vanishes for at most one `w`, so the inner integral is `> 0` (it converges), and it is an integrable function of `z`.
- **(3.8)** (`eq_3_8`, `ofReal_discMean`): `integrable_discMean`, Fubini (Tonelli), the rotation `w ↦ wz` of the disc, and a rotation of `𝕋` that replaces `aw+b` by `|aw+b|`. The second form is needed in Lemma 4.1, where `∫_𝕋|Rz+c|^q` can be `∞`.

## `LinearFormula` (Theorem 1.2)
`isRieszProj_of_homogeneous`: `ψ̂(α) = u^{1-|α|}ψ̂(α)` for `u ∈ 𝕋`, so `ψ̂(α) = 0` unless `|α| = 1`; and `α ∈ ℕ₀^d`, `|α| = 1` means `α = e_j`. `ae_lin_ne_zero`: `MemHardy.ae_ne_zero`.
**(3.7).** By (3.6) and linearity it holds for polynomials `f`: `D x^n = (n+1)x^n`. If `f ∈ C¹[0,C]`, take polynomials `q_k → f'` uniformly (Weierstrass) and `Q_k(x) = f(0) + ∫₀^x q_k`. `Q_k → f`, `DQ_k → Df` uniformly on `[0,C]`, and `|φ_j(z,r)|² ≤ C`. Both sides converge.
**`rieszCoeff_eq_zero`** (every real `p`): if `c_j = 0`, `|φ|^{p-2}φ` does not depend on `z_j`; rotate `z_j`.
**`rieszCoeff_eq`.** The case `c_j = 0` is `rieszCoeff_eq_zero`. If `c_j ≠ 0`, use (3.7) for `f(x) = (δ+x)^s`, `s = p/2-1 ≥ -1/2`, `Df = (δ+x)^s(1 + s x/(δ+x))`. As `δ → 0`: on the left `|f(|φ|²)φ| ≤ max(1,(1+C)^s)(1+C)` if `s ≥ 0`, and `≤ |φ|^{p-1}` if `s < 0`, bounded since `p ≥ 1`; `φ ≠ 0` a.e.
On the right, `x = |φ_j(z,r)|² > 0` for a.e. `(r,z)` (`ae_lin_ne_zero` for `update c j (r c_j)`, `r > 0`), and for `x > 0`: `0 ≤ Df(x) ≤ x^s` if `s < 0`, integrable by `integrable_norm_linAt_rpow` (`2s = p-2 > -2`), and `≤ (1+s)(1+C)^s` if `s ≥ 0`; `Df(x) → (1+s)x^s = (p/2)x^{p/2-1}` for `x > 0`. Dominated convergence on `(0,1] × 𝕋^d` (Fubini for the iterated integral).
**`continuousAt_rieszCoeff`.** `r_j(c) = ∫|φ_c|^{p-2}φ_c z̄_j`. If `c_n → c ≠ 0`, the integrands converge a.e. (where `φ_c ≠ 0`, `ae_lin_ne_zero`) and are bounded by `(∑|c_{n,j}|)^{p-1}` (`norm_dualFun_lin_le`). Dominated convergence.
**Theorem 1.2** is `isRieszProj_lin` with these coefficients. If `c_j = 0`, `p = 1`, the integral `I_j` may diverge (`c = (1,1,0)`: `∫|z₁+z₂|^{-1} = ∞`); the term is `0` (NOTEBOOK).

## `Subharmonic`
**`norm_rpow_lt_integral_haarC`** (the strictness, NOTEBOOK). `c = 0`: `0 < R^q`. If `0 < R' < |c|`, `g(z) = (1 + R'z/c)^{q/2}` is holomorphic near the closed disc, `g(0) = 1`, `∫|g|² = 1 + ∫|g-1|² > 1`, since `g(ζ) ≠ 1` for some `ζ ∈ 𝕋`. So `|c|^q < ∫|R'z+c|^q`; for `R ≥ |c|` compare with a smaller radius by monotonicity.
**`integral_haarC_mono`**: `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow` for `f(z) = z + c` (subharmonicity of `|z+c|^q`), with `integral_circle_eq_circleAverage`.
**(3.9)**: `|a+bw|² - |aw+b|² = (a²-b²)(1-|w|²)`.
**Lemma 3.1.** `q = p-2 > 0`. By (3.8), `discMean q a b c = ∫_𝔻 M(|aw+b|)dA(w)`, `discMean q b a c = ∫_𝔻 M(|a+bw|)dA(w)`, `M(R) = ∫_𝕋|Rz+c|^q`. By (3.9) and monotonicity `M(|aw+b|) ≤ M(|a+bw|)`. *Strictness* (the paper only quotes subharmonicity): `M` is continuous, and at `w = -b/a` the two values are `M(0) = |c|^q < M(a-b²/a)`; so the inequality is strict in a neighbourhood.
**`radialMean_lt`.** `radialMean_eq_integral_discMean` for `(j,k)` and `(k,j)`, `discMean_norm`, Lemma 3.1 for every `z`, integrate.
**Lemma 3.3.** `I₁ = ∫_𝔻|aw+b|^{p-2}dA`, `I₂ = ∫_𝔻|a+bw|^{p-2}dA` (`radialMean_eq_integral_areaD` and a rotation); (3.9) and `p-2 < 0`; `aw+b ≠ 0` a.e.

## `LinearHilbert`
**(3.10)**: Theorems 2.2 (a) and 1.2: `(p/2)c_jI_j = l c_j` for all `j`; `I_j > 0` if `c_j ≠ 0`, so `l > 0` is automatic. **Theorem 1.3**: `radialMean_eq_of_norm_eq`; `p = ∞`: `isHilbertPoint_top_of_eventually`. **Theorem 1.4**, `p < ∞`: `radialMean_lt`.
**Lemma 3.2.** `P₁f(z) = ∫f(ζz)ζ̄dm₁(ζ)` (`example_2_2` with `m = 1`), Minkowski; or, if `ι` is not empty, `{|α| = 1}` is a coset (`IsCoset.isContractiveLp`), then uniqueness. If `ι` is empty the left side is `0`.
**`eLpNorm_top_lin`**: the value at `z_j = c̄_j/|c_j|` and continuity (`enorm_le_eLpNorm_top`). **`dualNorm_top_lin`**: `⟨g,φ⟩ = ∑ĝ(e_j)c̄_j ≤ max|c_j|∑|ĝ(e_j)| = max|c_j|‖P₁g‖_∞ ≤ max|c_j|‖g‖_∞`; equality for `g = z_j`.
**Theorem 1.4, `p = ∞`.** Theorem 2.2 (b): `(∑|c_j|)max|c_j| = ∑|c_j|²`, so `|c_j|(max - |c_j|) = 0` for all `j`.
**Two variables**: `p > 2` by Theorem 1.4; `p < 2` by (3.10), `radialMean_congr`, Lemma 3.3 and the symmetry. **`sum_norm_le…`**: Cauchy–Schwarz with equality.
**`isHilbertPoint_sum_pow`**: `F(z) = φ(z^m)`, `z ↦ z^m` preserves the Haar measure (`measurePreserving_monoMap`), the coefficient of `G(z^m)` at `mβ` is `Ĝ(β)` and it is `0` outside `mℤ^d` (if `m ∤ α_j`, rotate `z_j` by `e^{2πi/m}`: `G(z^m)` does not change, and the coefficient is multiplied by `e^{-2πiα_j/m} ≠ 1`); `mβ ∈ ℕ₀^d ⇔ β ∈ ℕ₀^d`. So `P(|F|^{p-2}F) = lF`. `p = ∞`: limit.

## `Circles` (Lemma 4.1)
**`mul_arg_le_arg`.** As in the paper, `F(x) = arg(1+xe^{iθ}) - x arg(x+e^{iθ})`; `F(1) = 0` (`arg` of the same number). For `x ≥ 1`: `d/dx arg(1+xe^{iθ}) = sinθ/N`, `d/dx arg(x+e^{iθ}) = -sinθ/N`, `N = 1+2x cosθ+x² > 0`. So `F' = (x+1)sinθ/N - arg(x+e^{iθ})`, and `arg(x+e^{iθ}) = arctan(sinθ/(x+cosθ)) ≤ sinθ/(x+cosθ)`, whence
`F' ≥ sinθ(1-cosθ)(x-1)/(N(x+cosθ)) ≥ 0`. (The derivatives: `Im` of the derivative of `Complex.log`; both numbers have positive imaginary part. Simplification without derivatives: law of sines and `sin t/t` decreasing, NOTEBOOK.)
**`lintegral_areaD_le`.** Put `u = x+w` on the left, `u = 1+xw` on the right (`dA(w) = x^{-2}dA(u)`). It reads `∫_{|u-x|<1}Φ(|u|)dA ≤ x^{-1}∫_{|u-1|<x, |u|>x-1}Φ(|u|)dA`. In polar coordinates `u = re^{it}`, `|t| < π`: both sides concern `x-1 < r < x+1`. The circle `|u| = r` meets `|u-x| = 1` at `re^{±iβ} = x+e^{±iθ}` for a unique `θ ∈ (0,π)`, and `|u-1| = x` at `re^{±iα} = 1+xe^{±iθ}` (same `r² = 1+2x cosθ+x²`).
`|re^{it}-x| < 1 ⇔ cos t > cos β ⇔ |t| < β`, `|re^{it}-1| < x ⇔ |t| < α`. So the inequality is `2β ≤ 2α/x` for each `r`, that is `mul_arg_le_arg`. (The densities `A₁'`, `A₂'` of the paper are these arcs.)
**Lemma 4.1.** `q = p-2 ≥ -1`. Dividing by `b` (homogeneity), `a = x > 1`, `b = 1`. By `ofReal_discMean`, `discMean q x 1 c = ∫_𝔻M(|xw+1|)dA`, `discMean q 1 x c = ∫_𝔻M(|x+w|)dA`, `M(R) = ∫_𝕋|Rz+c|^q ∈ [0,∞]`. By `lintegral_areaD_le`, `∫M(|x+w|) ≤ x∫_{|1+xw|>x-1}M(|1+xw|)`, and this is `< x∫_𝔻M(|1+xw|)`, since `{|1+xw| < x-1}` has positive measure in `𝔻`, `M(R) > 0` for `R > 0` (and `1+xw = 0` only for `w = -1/x`), and the integrals are finite.
**`mul_radialMean_lt`**: if `c_k = 0` the left side is `0` and `I_j > 0`; otherwise as `radialMean_lt`.
