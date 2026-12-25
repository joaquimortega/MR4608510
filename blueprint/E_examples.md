# E. Examples (Section 6)

Notation: `dA` is the normalized area measure of the disc `𝔻` (`areaD`), `dA₃` its product on `𝔻³`,
`ψ(ζ) = ζ₁ + ζ₂ + ζ₃`.

## `FourMonomials` (Theorem 6.1)

`m₁ = z₁³`, `m₂ = z₂³`, `m₃ = z₃³`, `m₄ = z₁z₂z₃`, with frequencies `v₁, …, v₄`, `|v_i| = 3`.
Let `a_k = c_k m_k`, so that `φ = ∑ a_k` and `∑ a_k conj(a_k) = ‖c‖₂²`.

**`isRieszProj_fourMonomials`.** `P(|φ|²φ) = χ`, `χ = ∑_k (2‖c‖₂² - |c_k|²) a_k`.
*Proof.* Expanding the square gives the pointwise identity
`|φ|²φ - χ = ∑_k (φ - a_k)² conj(a_k)`.
The right side is a sum of the terms `a_i a_j conj(a_k)` with `i, j ≠ k`, of frequency
`v_i + v_j - v_k`. Each of these vectors has a negative component (a finite check). So the right side
has no Fourier coefficient in the cone, and `χ` is analytic.

**Theorem 6.1.** `φ ≠ 0` since the `v_k` are distinct. By Theorem 2.2 (a), `φ` is a Hilbert point iff
`c_k (2‖c‖₂² - |c_k|²) = λ c_k` for all `k`, with `λ > 0`. If this holds, `|c_k|² = 2‖c‖₂² - λ` for
all `c_k ≠ 0`. Conversely, if the nonzero moduli are `m`, take `λ = 2‖c‖₂² - m² ≥ m² > 0`.

## `HalfPlane`

**`eq_zero_of_natCast_eq_zero`.** Let `f` be holomorphic in `Re s > 0`, with
`|f(s)| ≤ C e^{A Re s} (1 + |s|)^k` and `f(n) = 0` for the integers `n ≥ n₀`. Then `f = 0`.
*Proof.* Let `g(s) = f(s) e^{-As} (1+s)^{-k}`. Since `1 + |s| ≤ 2|1+s|` in `Re s > 0`, `g` is bounded,
say `|g| ≤ M` with `M ≥ 1`. Suppose `g ≠ 0`. By the identity theorem there is a real `a > 0` with
`g(a) ≠ 0`. The function `F(w) = g(a(1+w)/(1-w))` is holomorphic in `𝔻`, `|F| ≤ M`, `F(0) ≠ 0`.
Let `n₁ = max(n₀, ⌊a⌋ + 1)`. Then `F(w_n) = 0` for `n ≥ n₁`, where `w_n = (n-a)/(n+a)` are distinct
points of `(0,1)`.
Jensen's inequality on the circle of radius `R ∈ (w_N, 1)` gives
`∑_{n=n₁}^N log(R/w_n) + log|F(0)| ≤ log M`.
Now `log(R/w_n) ≥ 1 - w_n + log R`. Let `R → 1`:
`∑_{n=n₁}^N (1 - w_n) ≤ log M - log|F(0)|`.
But `1 - w_n = 2a/(n+a) ≥ a/n`, and the harmonic series diverges.

**`differentiableOn_integral_rpow`.** Let `0 ≤ F ≤ B`, and let `F^{2ε} G` be integrable for every
`ε > 0`. Then `s ↦ ∫ F^{2s} G` is holomorphic in `Re s > 0`.
*Proof.* Differentiate under the integral. Fix `s₀`, `σ = Re s₀`, and take `|s - s₀| < σ/2`. The
derivative in `s` of the integrand is `2 log F · F^{2s} G`. There is `K` with
`|log F| F^{2 Re s} ≤ K F^{σ/2}`, since `|log t| t^δ` is bounded on `(0, B]` for `δ` in a compact
subset of `(0, ∞)`. So `2K F^{σ/2} |G|` is a dominating function. Where `F = 0`, `0^{2s} = 0`.

## `ExampleMoments` (the computations for Theorem 6.2)

**One disc.** `∫_𝔻 w^a conj(w)^b g(|w|) dA = 0` if `a ≠ b`: rotate by `u ∈ 𝕋` with `u^a ū^b = -1`.
For `a = b` use polar coordinates. In particular `∫_𝔻 |w|^{2a} dA = 1/(a+1)` and
`∫_𝔻 |w|^{2a} 3(1-|w|²)² dA = 6/((a+1)(a+2)(a+3))`.

**`integral_areaD_norm_sum_pow`.** Expand `(w₁+w₂+w₃)^k` and its conjugate by the multinomial
theorem and use the orthogonality in each disc:
`∫_{𝔻³} |w₁+w₂+w₃|^{2k} 3(1-|w₃|²)² dA₃`
`= ∑_{|γ|=k} binom(k;γ)² · 6/((γ₁+1)(γ₂+1)(γ₃+1)(γ₃+2)(γ₃+3))`.

**`integrable_norm_add_three_rpow_neg_half`.** `|ψ|^{-1/2}` is integrable on `𝕋³`.
*Proof.* `|Im w|^{-1/2}` is integrable on `𝔻`, because `𝔻` lies in the square `[-1,1]²`. In polar
coordinates, and since `|Im(rz)|^{-1/2} ≥ |Im z|^{-1/2}` for `r ≤ 1`, this shows that
`|Im z|^{-1/2}` is integrable on `𝕋`. Write `c = |c|u` with `u ∈ 𝕋`. Then
`|z + c| ≥ |Im(z ū)|`, so `∫_𝕋 |z+c|^{-1/2} dm₁(z) ≤ ∫_𝕋 |Im z|^{-1/2} dm₁` for every `c`. Integrate
first in `ζ₁`.

**`norm_cubic_sub_le` (the estimate for `p = ∞`).** `|φ(z) - z₃³/1000| ≤ 3 - 1/4000` on `𝕋³`.
*Proof.* Divide by `z₁³`, with `a = z̄₁³ z₂³` and `b = z̄₁² z₂ z₃`: then `φ/z₁³ = 1 + a + b` and
`z₃³/z₁³ = ā b³`. Put `u = ā b³`.
If `|1+a| ≤ 2 - 2/1000`, then `|1 + a + b - u/1000| ≤ 3 - 1/1000`. The same holds if
`|1+b| ≤ 2 - 2/1000`. Otherwise the parallelogram law gives `|a-1|, |b-1| ≤ 9/100`, hence
`|u - 1| ≤ 36/100` and, for `S = 1+a+b`, `|S - 3| ≤ 18/100`. So `Re(S ū) ≥ 1`, and
`|S - u/1000|² = |S|² - 2 Re(S ū)/1000 + 10⁻⁶ ≤ 9 - 2/1000 + 10⁻⁶ ≤ (3 - 1/4000)²`.

**Multinomial identities.** For `|β| = n`, with a zero term if `β₁β₂ = 0`,
`binom(n+1; β₁-1, β₂-1, β₃+3) = (n+1) binom(n;β) β₁β₂ / ((β₃+1)(β₃+2)(β₃+3))`.
For `|γ| = k`, `binom(k+2; γ+(1,1,0)) (γ₁+1)(γ₂+1) = (k+2)(k+1) binom(k;γ)`. Hence
`∑_{|β|=k+2} binom(k+2;β)² β₁β₂ / ((β₃+1)(β₃+2)(β₃+3))`
is `(k+2)²(k+1)²/6` times the integral of `integral_areaD_norm_sum_pow`.

## `Example` (Theorem 6.2)

`φ(z) = z₁³ + z₂³ + z₁z₂z₃`, and `Φ(p)` (`cubicCoeff p`) is the coefficient of `|φ|^{p-2}φ` at `z₃³`.

**(6.2).** The substitution `ζ₁ = z₁³`, `ζ₂ = z₂³`, `ζ₃ = z₁z₂z₃` preserves the Haar measure, since
the three frequencies are linearly independent. Also `φ(z) = ψ(ζ)` and `z₃³ = ζ₃³/(ζ₁ζ₂)`. So the
coefficient of `|φ|^{p-2}φ` at the image of a frequency `κ` is the coefficient of `|ψ|^{p-2}ψ` at
`κ`, and `Φ(p)` is the latter at `κ = (-1,-1,3)`.

**`isHilbertPoint_cubic_iff`.** For `1 ≤ p < ∞`, `φ` is a Hilbert point in `H^p` iff `Φ(p) = 0`.
*Proof.* Let `ω` be a primitive cube root of unity. The function `φ` does not change under
`(ωz₁, ω̄z₂, z₃)` and `(ωz₁, z₂, ω̄z₃)`, and it is homogeneous of degree `3`. So a nonzero
coefficient of `|φ|^{p-2}φ` at `α` needs `α₁ ≡ α₂ ≡ α₃ (mod 3)` and `α₁+α₂+α₃ = 3`. In the cone
only `(3,0,0)`, `(0,3,0)`, `(1,1,1)` and `(0,0,3)` remain. So
`P(|φ|^{p-2}φ) = r₁z₁³ + r₂z₂³ + r₃z₁z₂z₃ + Φ(p)z₃³`.
Here `r₁, r₂, r₃` are the coefficients of `|ψ|^{p-2}ψ` at `ζ₁, ζ₂, ζ₃`. By Theorem 1.2 they are equal
and positive. Apply Theorem 2.2 (a).

**(6.3).** `|ψ|^{2n}ψ = ψ^{n+1} conj(ψ)^n`. Its coefficient at `(-1,-1,3)` is
`∑_{|β|=n} binom(n;β) binom(n+1; β+(-1,-1,3))`, and the first multinomial identity gives
`Φ(2(n+1)) = (n+1) ∑_{|β|=n} binom(n;β)² β₁β₂ / ((β₃+1)(β₃+2)(β₃+3))`.

**(6.4).** For `p > 4`,
`Φ(p) = binom(p/2, 3) ((p-2)(p-4)/4) ∫_{𝔻³} |w₁+w₂+w₃|^{p-6} 3(1-|w₃|²)² dA₃`.
The integral converges (`integrable_norm_sum_rpow`): for `q > -2`,
`∫_𝔻 |w₁+w₂+w₃|^q dA(w₁)` is bounded uniformly in `w₂, w₃`.

*At `p = 2(k+3)`, `k ≥ 0`.* This is (6.3) with `n = k+2`, the second multinomial identity and
`integral_areaD_norm_sum_pow`: `Φ = (k+3)(k+2)²(k+1)²/6 · ∫`, which is the right side.

*Other `p`.* Let `p = 2s+4`. Put
`L(s) = ∫_{𝕋³} |ψ|^{2s} (|ψ|²ψ ζ₁ζ₂ ζ̄₃³)`,
`R(s) = ∫_{𝔻³} |w₁+w₂+w₃|^{2s} (|w₁+w₂+w₃|^{-2} 3(1-|w₃|²)²) dA₃`,
`D(s) = L(s) - ((s+2)(s+1)s/6) (s+1)s R(s)`.
`L` and `R` are holomorphic in `Re s > 0` (`differentiableOn_integral_rpow`, with `F ≤ 3`). For real
`s ≠ 1`, `D(s)` is the difference of the two sides of (6.4). (At `s = 1` the two integrands differ
where `w₁+w₂+w₃ = 0`, with the convention `0⁰ = 1`; the case `p = 6` is the even case `k = 0`.)
For `Re s > 0`,
`|D(s+1)| ≤ 400 · 9^{Re s} (1+|s|)^5`.
The shift by `1` is needed: near `Re s = 0` the integral `R(s)` is not uniformly bounded. Moreover
`D(n+1) = 0` for the integers `n ≥ 1` (the even case). By `eq_zero_of_natCast_eq_zero`, `D(s) = 0` for
`Re s > 1`, and by the identity theorem for `Re s > 0`.

**Theorem 6.2.** `p = 2`: every nonzero function of `H²` is a Hilbert point. `p = 4`: in (6.3) with
`n = 1` every term has `β₁β₂ = 0`, so `Φ(4) = 0`.
`4 < p < ∞`: in (6.4) all factors are positive; the integrand is positive on the product of three
discs of radius `1/8` about `1/4`. So `Φ(p) ≠ 0`.
`p = ∞`: `‖φ‖_∞ = 3` (take `z = (1,1,1)`). By `norm_cubic_sub_le`,
`‖φ - z₃³/1000‖_∞ < 3`, while `z₃³` is orthogonal to `φ`. This contradicts (1.1).

**`finite_setOf_isHilbertPoint_cubic`.** Let `p = 2s + 1/2`, `F = |ψ|` and
`G = |ψ|^{-3/2} ψ ζ₁ζ₂ ζ̄₃³`. Then `|G| ≤ |ψ|^{-1/2}`, which is integrable. By
`differentiableOn_integral_rpow`, `Φ` is holomorphic in `Re s > 0`. It is not zero, since
`Φ(6) ≠ 0` by (6.4). So it has finitely many zeros with `1 ≤ p ≤ 4`. For `p > 4` there are none, by
Theorem 6.2.

## `Recursions`

Here `ψ(ζ) = ζ₁ + ⋯ + ζ_d`, and `c_p(α)` is the coefficient of `|ψ|^{p-2}ψ` at `α` (6.5).

**`coeff_dualFun_sum_eq_zero`.** `c_p(α) = 0` unless `∑α_j = 1`: rotate all variables by the same
`w ∈ 𝕋` with `w^{1-∑α_j} = -1`.

**`coeff_dualFun_sum_add_two`.** `|ψ|^pψ = |ψ|² · |ψ|^{p-2}ψ` and `|ψ|² = ∑ζ_i ζ̄_j`. So
`c_{p+2}(α) = ∑_{i,j} c_p(α - e_i + e_j)`. For `d = 2` this is (6.8), and for `d = 3` it is the
recursion of the paper.

**`integral_norm_add_rpow`.** For `a > -1` and `i ≠ j`,
`∫ |ζ_i + ζ_j|^a = Γ(a+1)/Γ(a/2+1)²`. Reduce to `∫_𝕋 |1+w|^a` with `w = ζ_j/ζ_i`. Then
`|1 + e^{iθ}| = 2|cos(θ/2)|`, the integral `∫₀^{π/2} cos^a`, `a > -1`, is a value of the Beta
function (a private lemma, copied from the project MR4198688), and the duplication formula gives the
result. The case `d = 2` is `integral_norm_sum_two_rpow`.

**(6.6).** `α = (1-k, k)`. With `ζ₂ = ζ₁e^{iθ}` and `1 + e^{iθ} = 2cos(θ/2) e^{iθ/2}`, the
coefficient is
`b_k = (1/2π) ∫_{-π}^{π} (2cos(θ/2))^{p-1} cos((k-1/2)θ) dθ`
(the imaginary part is odd in `θ`). Let `t_k = Γ(p)/(Γ(p/2+1-k) Γ(p/2+k))`. To prove `b_k = t_k`,
note that both are invariant under `k ↦ 1-k`, so `k ≥ 1` is enough.
For `k = 1`, `b_1 = (1/2)∫_𝕋 |1+w|^p = Γ(p+1)/(2Γ(p/2+1)²) = t_1`.
Integration by parts with the function `(2cos(θ/2))^p sin(kθ)`, which vanishes at `±π`, gives
`(p/2+k) b_{k+1} = (p/2-k) b_k`. The sequence `t_k` satisfies the same recursion (if `p/2 = k` both
sides vanish, since `1/Γ(0) = 0`). Induction on `k` ends the proof.

The paper continues (6.6) analytically from the even integers `p`. That needs a growth bound for the
right side in a half-plane, which the recursion in `k` avoids.

**(6.7).** For `p = 2n+2`, `|ψ|^{2n}ψ = (ζ₁+ζ₂)^{2n+1} (ζ₁ζ₂)^{-n}`, and the binomial theorem shows
that the coefficient at `(n+1-j, j-n)` is `binom(2n+1, j)`.
