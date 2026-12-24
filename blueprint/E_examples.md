# E. Examples (Section 6)

## `FourMonomials` (Theorem 6.1)
`m₁ = z₁³, m₂ = z₂³, m₃ = z₃³, m₄ = z₁z₂z₃`, frequencies `v₁,…,v₄ ∈ ℕ₀³`, `|v_i| = 3`. `|φ|²φ = ∑ c_i c_j c̄_k z^{v_i+v_j-v_k}`.
**Claim.** If `v_i + v_j - v_k ∈ ℕ₀³`, then it is one of the `v_l` and `{i,j} = {k,l}`. (Finite check of 64 triples: `decide`. Examples: `2v₄ - v₁ = (-1,2,2)`, `v₁+v₂-v₄ = (2,2,-1)`, `v₁ + v₄ - v₂ = (4,-2,1)`.)
So the coefficient of `P(|φ|²φ)` at `v_l` is `c_l(2∑|c_k|² - |c_l|²)`, and the other coefficients in the cone vanish. This is `isRieszProj_fourMonomials` (misprints of the paper's formula in NOTEBOOK).
**Theorem 6.1.** `φ ≠ 0` in `L⁴` since the `v_l` are different. By Theorem 2.2 (a): `c_l(2‖c‖² - |c_l|²) = λc_l`, `λ > 0`. If it holds, `|c_l|² = 2‖c‖² - λ` for all `c_l ≠ 0`. Conversely, if the nonzero moduli are `m`, `λ = 2‖c‖² - m² ≥ m² > 0`.

## `HalfPlane`
**`eq_zero_of_natCast_eq_zero`.** Let `g(s) = f(s)e^{-As}(1+s)^{-k-2}`; `|g(s)| ≤ C'` in `Re s > 0`, as `1+|s| ≤ √2|1+s|`. So it is enough to treat bounded `f`. If `f ≠ 0`, some `f(a) ≠ 0`; use the Cayley map `w = (s-a')/(s+a')` with `a' > 0` real, `f(a') ≠ 0` (zeros are isolated). `F(w) = f(a'(1+w)/(1-w))` is bounded in `𝔻`, `F(0) ≠ 0`, with zeros `w_n = (n-a')/(n+a')`, `1 - w_n ≥ a'/n` for `n ≥ a'`.
Jensen's formula (`AnalysisToolkit … sum_log_div_norm_add_le_circleAverage`): `∑_{n_0≤n≤N}log(R/|w_n|) + log|F(0)| ≤ log C'` for `R < 1`; `R → 1`: `∑_{n≤N}log(1/|w_n|) ≤ log(C'/|F(0)|)`, but `∑(1-w_n) = ∞`.
**`differentiableOn_integral_rpow`.** Differentiation under the integral, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`: near `s₀`, `σ = Re s₀`, `|∂_s| = 2|log F|F^{2Re s}|G| ≤ K F^{2ε}|G|` with `0 < ε < σ/2`, since `|log F|F^{δ}` is bounded for `0 < F ≤ B`. Where `F = 0`, `0^{2s} = 0` (`Re s > 0`), constant.

## `Example` (Theorem 6.2)
`φ(z) = z₁³ + z₂³ + z₁z₂z₃`. `Φ(p) = cubicCoeff p` is (6.1). `ψ(ζ) = ζ₁+ζ₂+ζ₃ = lin 1`.
**`p = 2, 4`.** `isHilbertPoint_two_iff`; (6.3) with `n = 1` gives `Φ(4) = 0`, and `isHilbertPoint_cubic_iff`.
**(6.2).** The substitution `ζ₁ = z₁³, ζ₂ = z₂³, ζ₃ = z₁z₂z₃` preserves the Haar measure (`measurePreserving_monoMap`: the three frequencies are linearly independent), `φ(z) = ψ(ζ)`, and `z₃³ = ζ₃³/(ζ₁ζ₂)`.
**`isHilbertPoint_cubic_iff`.** `φ` does not change under `(ωz₁, ω̄z₂, z₃)` and `(ωz₁, z₂, ω̄z₃)`, `ω = e^{2πi/3}`, so the coefficient of `|φ|^{p-2}φ` at `α` is `0` unless `α₁ ≡ α₂ ≡ α₃ (mod 3)`; `φ` is `3`-homogeneous, so it is `0` unless `|α| = 3`. In `ℕ₀³` only `(3,0,0)`, `(0,3,0)`, `(0,0,3)`, `(1,1,1)` remain. So
`P(|φ|^{p-2}φ) = r₁z₁³ + r₂z₂³ + r₃z₁z₂z₃ + Φ(p)z₃³`, where `r₁ = r₂ = r₃ = (p/2)I_1(1,1,1) > 0` are the coefficients of `|ψ|^{p-2}ψ` at `ζ_j` (the change of variables of (6.2), Theorem 1.2). Theorem 2.2 (a).
**(6.3).** `|ψ|^{2n}ψ = ψ^{n+1}conj(ψ)^n`; `coeff_lin_pow_mul_conj_pow` at `(-1,-1,3)`: `∑_{|β|=n}binom(n;β)binom(n+1;β+(-1,-1,3))`, and `binom(n+1;β₁-1,β₂-1,β₃+3) = (n+1)binom(n;β)β₁β₂/((β₃+1)(β₃+2)(β₃+3))`, also for `β₁β₂ = 0`.
**(6.4), `p` even.** `p = 2(n+1)`, `n ≥ 2`. Only `β₁,β₂ ≥ 1` count. `β = γ+(1,1,0)`, `|γ| = n-2`: `binom(n;β)β₁β₂ = n(n-1)binom(n-2;γ)`, so `binom(n;β)²β₁β₂ = n²(n-1)²binom(n-2;γ)²/((γ₁+1)(γ₂+1))`. And `∫_𝔻|w|^{2k}dA = 1/(k+1)`, `∫_𝔻|w|^{2k}3(1-|w|²)²dA = 6/((k+1)(k+2)(k+3))`. By orthogonality in each disc
`∫_{𝔻³}|w₁+w₂+w₃|^{2(n-2)}3(1-|w₃|²)² = ∑_γ binom(n-2;γ)²·6/((γ₁+1)(γ₂+1)(γ₃+1)(γ₃+2)(γ₃+3))`. So `Φ = (n+1)n²(n-1)²/6 · ∫ = binom(n+1,3) n(n-1) · ∫`, and `(p-2)(p-4)/4 = n(n-1)`.
**(6.4), `p > 4`.** `p = 2s+4`, `Re s > 0`. Left side: `∫|ψ|^{2s}(|ψ|²ψζ₁ζ₂ζ̄₃³)`, holomorphic (`differentiableOn_integral_rpow`; `|ψ| ≤ 3`). Right side: polynomial in `s` times `∫|w₁+w₂+w₃|^{2s}·|w₁+w₂+w₃|^{-2}3(1-|w₃|²)²`, integrable by `integrable_norm_sum_rpow` with `q = 2ε-2 > -2`. Bounds `C·9^{Re s}(1+|s|)^k` for `Re s ≥ 1`; near `Re s = 0` the integral on the right is not uniformly bounded, so apply `eq_zero_of_natCast_eq_zero` to `s ↦ D(s+1)`,
where `D` is the difference: it vanishes at the positive integers (`p = 2(n+1)`, `s = n-1`). So `D = 0` for `Re s > 1`, and by the identity theorem for `Re s > 0`.
**`integrable_norm_sum_rpow`.** `exists_lintegral_areaD_le` in `w₁` for fixed `w₂,w₃`.
**`4 < p < ∞`.** In (6.4) all factors are positive, so `Φ(p) ≠ 0`.
**`p = ∞`.** `‖φ‖_∞ = 3` (`z = (1,1,1)`, continuity). If `|φ(z)-εz₃³| < 3` on `𝕋³` for some `ε > 0`, then by compactness `‖φ-εz₃³‖_∞ < 3`, and `z₃³` is orthogonal to `φ`, against (1.1). As in the paper divide by `z₁³`: `|1+ζ₁+ζ₂-εζ̄₁ζ₂³|`, `ζ₁ = z̄₁³z₂³`, `ζ₂ = z̄₁²z₂z₃`.
If `|1+ζ₁| ≤ 2-2ε` or `|1+ζ₂| ≤ 2-2ε`, it is `≤ 3-ε`. Otherwise `ζ₁, ζ₂` are close to `1`, and then `Re((1+ζ₁+ζ₂)·conj(ζ̄₁ζ₂³)) ≥ 1`, so that `|1+ζ₁+ζ₂-εζ̄₁ζ₂³|² ≤ 9-2ε+ε² < 9`.
**`finite_setOf_isHilbertPoint_cubic`.** `p = 2s+1/2`, `F = |ψ|`, `G = |ψ|^{-3/2}ψζ₁ζ₂ζ̄₃³`, `|G| = |ψ|^{-1/2}`, integrable because `∫_𝕋|z+c|^{-1/2}dm₁ ≤ ∫_𝕋|Im z|^{-1/2}dm₁ < ∞` (distance to the line `ℝc`). By `differentiableOn_integral_rpow`, `Φ` is holomorphic for `Re p > 1/2`, and it is not zero (`Φ(6) = 2`). So it has finitely many zeros in `[1,4]`; for `p > 4` there are none by Theorem 6.2.

## `Recursions`
**`coeff_dualFun_sum_eq_zero`**: homogeneity. **`coeff_dualFun_sum_add_two`**: `|φ|^pφ = |φ|²·|φ|^{p-2}φ`, `|φ|² = ∑ζ_iζ̄_j`; for `d = 2` it is (6.8), and for `d = 3` the recursion of the paper.
**(6.6).** `α = (1-k, k)`. `|ζ₁+ζ₂|^{p-2}(ζ₁+ζ₂)`, `ζ₂ = ζ₁e^{iθ}`: `1+e^{iθ} = 2cos(θ/2)e^{iθ/2}`, `|θ| < π`. The coefficient is `(1/2π)∫_{-π}^{π}(2cos(θ/2))^{p-1}cos((k-1/2)θ)dθ`, Cauchy's beta integral: `(1/2π)∫_{-π}^π(2cos(θ/2))^{a}e^{ibθ}… = Γ(a+1)/(Γ(1+a/2+b)Γ(1+a/2-b))`, `a = p-1`, `b = k-1/2`: `Γ(p)/(Γ(p/2+k)Γ(p/2+1-k))`.
*Proof.* Let `b_k` be the integral. The primitive `(2cos(θ/2))^p sin(kθ)`, zero at `±π` also for `p = 1`, gives `(p/2+k)b_{k+1} = (p/2-k)b_k`, and the right side of (6.6) satisfies the same recursion. So it is enough to have `k = 1` (`k = 0` is equal by symmetry; if `p/2-k = 0` the next ones vanish, and `1/Γ` too).
For `k = 1`, `b_1 = (1/2)∫|ζ₁+ζ₂|^p`, and `integral_norm_sum_two_rpow` (the integral of `cos^a`: lemma `integral_cos_rpow`, private in MR4198688 `Binomial.lean`, `a > -1`; copy it with attribution): `Γ(p+1)/(2Γ(p/2+1)²) = Γ(p)/(Γ(p/2)Γ(p/2+1))`.
*The paper continues analytically from even `p`; that needs a bound for `Γ(p)/(Γ(p/2+α₁)Γ(p/2+α₂))` in a half-plane (Stirling), so the recursion is used instead (NOTEBOOK).*
**(6.7).** `|ψ|^{2n}ψ = ψ^{n+1}conj(ψ)^n = (ζ₁+ζ₂)^{2n+1}(ζ₁ζ₂)^{-n}`, and the binomial theorem.
