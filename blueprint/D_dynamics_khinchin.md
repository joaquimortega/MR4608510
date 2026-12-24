# D. Dynamics and Khinchin's inequality (Sections 4 and 5)

`r_j(c) = rieszCoeff p c j = (p/2) c_j I_j(c)` for `c_j ≠ 0`, and `0` for `c_j = 0` (`rieszCoeff_eq`). `step p c = r(c)/norm2 (r(c))`.

## `Dynamics`
**`norm2_step`, `exists_step_eq`.** `c ≠ 0`: some `r_j(c) ≠ 0`, because `I_j > 0` (`radialMean_pos`, `p-2 ≥ -1 > -2`). `N = (p/2)/norm2 (r(c))`.
**`step_eq_self_iff`.** `step p c = c` means `r(c) = norm2 (r(c)) c`, a positive multiple: Theorem 2.2 (a). Conversely `r(c) = lc`, `l > 0`, `norm2 c = 1` give `norm2 (r(c)) = l`.
**`continuousAt_step`.** `r_j(c) = ∫|φ_c|^{p-2}φ_c z̄_j`. If `c_n → c`, the integrands tend to the integrand a.e. (where `φ_c ≠ 0`, `ae_lin_ne_zero`; for `p > 1` everywhere) and are bounded by `(∑|c_{n,j}|)^{p-1}` (`norm_dualFun_lin_le`). Dominated convergence; `norm2 (r(c)) ≠ 0`.
**(i)–(iv).** Induction on `n`; `c ≠ 0` is kept by `norm2_step`. One step: (i), (ii) `rieszCoeff_eq`, `radialMean_pos`. (iii) `radialMean_eq_of_norm_eq`. (iv) the inequality `|c_k|I_k < |c_j|I_j`: for `p < 2` it follows from Lemma 4.1 (`mul_radialMean_lt`, stated for `p ≥ 1`). (As in the paper: Lemma 4.1 for all `1 ≤ p < ∞`.)

**Theorem 4.2.** `c^{(n)} = 𝒫_p^n φ₀`, all `c_j^{(n)} ≠ 0`, `norm2 c^{(n)} = 1`. Let `|c_1|` be the largest modulus. For `p > 2`, if `|c_j| < |c_k|`, then `I_j > I_k` (`radialMean_lt`), so the ratio `ρ_j = |c_j|/|c_1|` does not decrease in a step and stays `≤ 1` ((iii), (iv)).
So `ρ_j^{(n)}` converges, to `ρ_j ∈ (0,1]`. As the norm is one and the arguments are constant (ii), `c^{(n)}` converges to `c*`, `c*_j = |c*_j| c_j/|c_j|`, all `c*_j ≠ 0`. By continuity `step p c* = c*`, so `lin c*` is a Hilbert point, and by Theorem 1.4 all `|c*_j|` are equal; `norm2 c* = 1` gives `d^{-1/2}`.
*The paper takes convergent subsequences; with monotone ratios this is not needed (NOTEBOOK).*

**Two variables, `1 ≤ p < 2`.** `|a| = |b|`: Theorem 1.3 and `step_eq_self_iff`. `|b| < |a|`: if `b = 0`, (i) and the norm. If `b ≠ 0`, Lemma 3.3 gives `I_1 > I_2` (use `radialMean_congr` to pass to positive coefficients), so `ρ = |b|/|a|` decreases, `ρ^{(n)} → ρ* ∈ [0,1)`, `c^{(n)} → c*`, a fixed point, `|c*_2| < |c*_1|`. By `sameModulus_of_isHilbertPoint_two_variables` its nonzero coefficients have the same modulus, so `c*_2 = 0`, `|c*_1| = 1`. The other case: exchange the variables.

**Question 4.1.** `eq_zero_of_question41`: by `radialMean_congr`, `(|c_j|)` also gives a Hilbert point; normalize it: a fixed point, so the constant sequence tends to `e_{j₀}`. `conjecture31_of_strongQuestion41`: the same; the limit has equal nonzero coefficients. The paper says that Question 4.1 gives Conjecture 3.1; when the largest coefficient is attained more than once, this needs the stronger question (NOTEBOOK).

## `Critical` (Lemma 1.5)
**The derivative.** For fixed `z`, `x ↦ |φ_x(z)|^p` is differentiable where `φ_c(z) ≠ 0`, with derivative `v ↦ p Re(|φ_c|^{p-2} conj(φ_c) φ_v)`; its norm is `≤ p(∑|x_j|)^{p-1}·d` (sup norm of `v`) in a neighbourhood. `hasFDerivAt_integral_of_dominated_loc_of_lip`: it only needs the derivative at the point `c` for a.e. `z` and a Lipschitz bound near `c`: `||u|^p - |w|^p| ≤ p max(|u|,|w|)^{p-1}|u-w|`, valid for `p ≥ 1`. (So `p ≥ 1` is enough, not only `p > 2`.)
`∫|φ_c|^{p-2}conj(φ_c) z_j = conj(r_j(c))`. For `𝒦_p` compose with `x^{1/p}` (`khinchin_pos`).
**Lemma 1.5.** `L v = κ Re∑conj(r_j)v_j`, `κ > 0`. Critical: `L v = 0` for all `v` with `Re∑conj(c_j)v_j = 0` (tangent space of the sphere). With `ℝ`-linear algebra this is `r = λc`, `λ` real. `∑ conj(r_j) c_j = ‖φ_c‖_p^p > 0` gives `λ > 0`: Theorem 2.2 (a).
**Maxima.** `v` tangent, `γ(t) = (c+tv)/norm2 (c+tv)`, `γ'(0) = v`; `t ↦ 𝒦_p(γ(t))` has a maximum at `0`. (Mathlib: `IsLocalExtrOn`, Lagrange multipliers, is an alternative.)

## `SteinhausLimit`
**`integral_abs_re_rpow`.** `E|Re X|^p = E|Re(uX)|^p` for each `u`; integrate in `u` (Fubini). For fixed `w ≠ 0`, `∫|Re(uw)|^p dm₁(u) = |w|^p κ_p` (`u ↦ uw/|w|`).
**`integral_abs_rpow_gaussianReal`.** Apply the previous lemma to the complex Gaussian `X = N₁ + iN₂`, rotation invariant: `E|N₁|^p = κ_p E|X|^p`, `E|X|^p = (1/2π)∫_ℂ|w|^p e^{-|w|²/2} = 2^{p/2}Γ(1+p/2)` (polar coordinates or `Complex.integral_rpow_mul_exp_neg_rpow`).
**`tendsto_integral_abs_re_rpow`.** `X_j = √2 Re z_j` are independent, bounded, mean `0`, variance `1`; `S_d = d^{-1/2}∑X_j → N(0,1)` in law (`tendstoInDistribution_inv_sqrt_mul_sum` on `𝕋^ℕ`; the law of the first `d` coordinates is `haarT (Fin d)`). Moments: `E|S_d|^{2m} ≤ 2^m E|d^{-1/2}∑z_j|^{2m} ≤ 2^m m!` (`integral_norm_lin_pow_le`), for a natural `m > p/2`, so `|S_d|^p` is uniformly integrable:
truncation, `|E min(|S_d|,K)^p - E|S_d|^p| ≤ K^{p-2m}2^m m!`, and `min(|x|,K)^p` is bounded and continuous.
**`tendsto_integral_norm_rpow`.** `z ↦ (uz_j)` shows that `d^{-1/2}∑z_j` is rotation invariant. Divide the previous limit by `2^{p/2}κ_p`, `κ_p > 0`.

## `Khinchin`
**`hasDerivAt_khinchin_sqrt`.** Chain rule: `c_j = √s_j`, `c_j' = s_j'/(2√s_j)`, `L c' = p∑r_j c_j' = p∑(p/2)√s_j I_j s_j'/(2√s_j) = (p²/4)∑s_j'I_j` (`r_j` is real).
**Lemma 5.1.** From `d` to `d+1`, on `𝕋^{d+1}`: `s_j(t) = (1-t)/d` (`j ≤ d`), `s_{d+1}(t) = t`, `0 ≤ t ≤ 1/(d+1)`. `Φ(0)` and `Φ(1/(d+1))` are the two norms to the power `p`. `Φ` is continuous on the closed interval (dominated convergence; `c` depends continuously on `t`). In the interior `Φ'(t) = (p²/4)(I_{d+1} - (1/d)∑_{j≤d}I_j) = (p²/4)(I_{d+1} - I_1)`, by Theorem 1.3's symmetry, and
`t < (1-t)/d` for `t < 1/(d+1)`, so `I_{d+1} > I_1` by Lemma 3.1 (`radialMean_lt`). `strictMonoOn_of_deriv_pos`.
**Theorem 5.2.** Induction on nothing: fix `d`. `𝒦_p` has a maximum on the (compact) unit sphere, at `c`. It is a critical point, so a Hilbert point (Lemma 1.5), so its `m ≥ 1` nonzero coefficients have the same modulus `m^{-1/2}` (Theorem 1.4). `radialMean_congr`-type invariance under rotations and permutations and `khinchin_snoc_zero` give `𝒦_p(c) = ‖m^{-1/2}∑_{j≤m}z_j‖_p ≤ lim = Γ(1+p/2)^{1/p}` (Lemma 5.1, `tendsto_khinchin`). Homogeneity (`khinchin_smul`).
**Optimality.** If `C` works for all `d`, take `c = d^{-1/2}(1,…,1)` and `d → ∞`.
**(1.6).** `p ≥ 2`: lower bound `‖·‖₂ ≤ ‖·‖_p`; upper bound Theorem 5.2 (`p = 2`: equality of the norms). `p ≤ 2`: `‖·‖_p ≤ ‖·‖₂`.
