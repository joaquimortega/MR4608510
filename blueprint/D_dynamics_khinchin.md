# D. Dynamics and Khinchin's inequality (Sections 4 and 5)

`r_j(c) = rieszCoeff p c j = (p/2) c_j I_j(c)` for `c_j ≠ 0`, and `0` for `c_j = 0` (`rieszCoeff_eq`). `step p c = r(c)/norm2 (r(c))`.

## `Dynamics`
**`norm2_step`, `exists_step_eq`.** `c ≠ 0`: some `r_j(c) ≠ 0`, because `I_j > 0` (`radialMean_pos`, `p-2 ≥ -1 > -2`). `N = (p/2)/norm2 (r(c))`.
**`step_eq_self_iff`.** `step p c = c` means `r(c) = norm2 (r(c)) c`, a positive multiple: Theorem 2.2 (a). Conversely `r(c) = lc`, `l > 0`, `norm2 c = 1` give `norm2 (r(c)) = l`.
**`continuousAt_step`.** `continuousAt_rieszCoeff`, and `norm2 (r(c)) ≠ 0`.
**(i)–(iv).** Induction on `n`; `c ≠ 0` is kept by `norm2_step`. One step: (i) `rieszCoeff_eq_zero` (every `p`). (ii) `rieszCoeff_eq`, `radialMean_pos`. (iii) `radialMean_eq_of_norm_eq`. (iv) the inequality `|c_k|I_k < |c_j|I_j` for `|c_k| < |c_j|` is Lemma 4.1 (`mul_radialMean_lt`, for all `1 ≤ p < ∞`, as in the paper).

**The ratio lemma** (`norm_step_mul_lt`, `p ≥ 1`). If `c_j, c_k ≠ 0` and `I_j(c) < I_k(c)`, then `|(𝒫c)_j| |c_k| < |c_j| |(𝒫c)_k|`: a step increases `|c_k|/|c_j|`.

**Convergence from the ratios** (`tendsto_of_ratio`, `p ≥ 1`). Let `c_{j₀} ≠ 0` and suppose that `|c_j^{(n)}|/|c_{j₀}^{(n)}| → L_j` for all `j`. After one step the norm is `1` (`norm2_step`) and the arguments are constant (ii). Hence `c^{(n)} → y`, `y_j = (L_j/(∑L_i²)^{1/2}) c_j/|c_j|`, and `norm2 y = 1`. By continuity `step p y = y` (`isFixedPt_of_tendsto_iterate`), so `lin y` is a Hilbert point. This serves both `p > 2` and two variables.

**`tendsto_iterate_step`, Theorem 4.2.** (`theorem_4_2` is the case where all `c_j ≠ 0`.) Let `|c_{j₀}|` be the largest modulus. For `p > 2`, if `0 < |c_j| < |c_{j₀}|`, then `I_j > I_{j₀}` (`radialMean_lt`), so the ratio `|c_j|/|c_{j₀}|` does not decrease in a step (ratio lemma), and it stays `≤ 1` ((iii), (iv)). So it converges (`monotone_ratio`), to a positive limit if `c_j ≠ 0`. The limit `y` of the iterates is a Hilbert point with `y_j ≠ 0` exactly where `c_j ≠ 0`; by Theorem 1.4 these `|y_j|` are equal, and `norm2 y = 1` gives `(#supp c)^{-1/2}` (`norm_eq_inv_sqrt_card_of_sameModulus`, module `Critical`).
*The paper takes convergent subsequences; with monotone ratios this is not needed (NOTEBOOK).*

**Two variables, `1 ≤ p < 2`.** `|a| = |b|`: Theorem 1.3 and `step_eq_self_iff`. `|b| < |a|` (`tendsto_iterate_step_fin_two`): Lemma 3.3 gives `I_1 > I_2` when `b ≠ 0` (`radialMean_congr` passes to positive coefficients), so the ratio `ρ = |b|/|a|` does not increase (`antitone_ratio_two_variables`), and `ρ^{(n)} → ρ* ∈ [0,1)`. The limit `y` of the iterates is a Hilbert point with `|y_2| < |y_1|`. By `sameModulus_of_isHilbertPoint_two_variables` its nonzero coefficients have the same modulus, so `y_2 = 0`, `|y_1| = 1`. The case `b = 0` needs no separate argument. The case `|a| < |b|` is the same lemma with the two indices exchanged.

**Question 4.1.** `eq_zero_of_question41`: by `radialMean_congr`, `(|c_j|)` also gives a Hilbert point; normalize it (`I_j(tc) = t^q I_j(c)`, `radialMean_const_mul`): a fixed point, so the constant sequence tends to `e_{j₀}`. The paper says that Question 4.1 gives Conjecture 3.1; it only gives this case, and the conjecture is false (`F_counterexample.md`, NOTEBOOK 3).
**`norm_step_lt_two_variables`, `lt_norm_step_two_variables`.** The ratio `|b|/|a|` increases (`p > 2`, `radialMean_lt`) or decreases (`p < 2`, Lemma 3.3) in a step, and the norm is one.

## `Critical` (Lemma 1.5)
**The derivative.** For fixed `z`, `x ↦ |φ_x(z)|^p` is differentiable where `φ_c(z) ≠ 0`, with derivative `v ↦ p Re(|φ_c|^{p-2} conj(φ_c) φ_v)`; `hasFDerivAt_integral_of_dominated_loc_of_lip`: it only needs the derivative at the point `c` for a.e. `z` and a Lipschitz bound near `c`: `||u|^p - |w|^p| ≤ p max(|u|,|w|)^{p-1}|u-w|`, valid for `p ≥ 1`; on the ball of radius `1` around `c` it gives the constant `pM^{p-1}d`, `M = d(‖c‖+1)` (sup norm on `ℂ^d`). (So `p ≥ 1` is enough, not only `p > 2`.)
`∫|φ_c|^{p-2}conj(φ_c) z_j = conj(r_j(c))`. For `𝒦_p` compose with `x^{1/p}` (`khinchin_pos`).
**Lemma 1.5.** `L v = κ Re∑conj(r_j)v_j`, `κ > 0`. Critical: `L v = 0` for all `v` with `Re∑conj(c_j)v_j = 0` (tangent space of the sphere). With `ℝ`-linear algebra this is `r = λc`, `λ` real. `∑ conj(r_j) c_j = ‖φ_c‖_p^p > 0` gives `λ > 0`: Theorem 2.2 (a).
**Maxima.** `t ↦ 𝒦_p(c+tv) - 𝒦_p(c)norm2 (c+tv)` is `≤ 0` (homogeneity) and `0` at `t = 0`; its derivative there is `L v` if `v` is tangent. So `L v = 0`.
*The paper uses Lagrange multipliers and Lemma 3.2 for `p > 2`; the derivative and Theorem 2.2 (a) give also `1 ≤ p ≤ 2` (NOTEBOOK).*

## `SteinhausLimit`
**`integral_abs_re_rpow`.** `E|Re X|^p = E|Re(uX)|^p` for each `u`; integrate in `u` (Fubini). For fixed `w ≠ 0`, `∫|Re(uw)|^p dm₁(u) = |w|^p κ_p` (`u ↦ uw/|w|`).
**`integral_abs_rpow_gaussianReal`.** Apply the previous lemma to the finite (not normalized) measure `e^{-|w|²/2}dA(w)` on `ℂ` with `X(w) = w`; it is rotation invariant, and no product of Gaussian laws is needed (the factor `2π` cancels). One has `∫|Re w|^p e^{-|w|²/2} = 2π E|N|^p` and `∫|w|^p e^{-|w|²/2} = 2π·2^{p/2}Γ(1+p/2)` (`Complex.integral_rpow_mul_exp_neg_mul_rpow`).
**`tendsto_integral_abs_re_rpow`.** `X_j = √2 Re z_j` are independent, bounded, mean `0`, variance `1`; `S_d = d^{-1/2}∑X_j → N(0,1)` in law (`tendstoInDistribution_inv_sqrt_mul_sum` on `Ω = ℕ → Circle` with `Measure.infinitePi fun _ ↦ haarC`: independence is `iIndepFun_infinitePi`; the first `d` coordinates have the law `haarT (Fin d)`: `measurePreserving_finCoords`, by `Measure.map_infinitePi_infinitePi_of_inj`, `Measure.infinitePi_eq_pi` and `haarT_eq_pi`). Moments: `E|S_d|^{2m} ≤ 2^m E|d^{-1/2}∑z_j|^{2m} ≤ 2^m m!` (`integral_norm_lin_pow_le`), for a natural `m > p/2`. General lemma (`tendsto_integral_abs_rpow_of_moment_le`): convergence in law and a bound `C` of the moments of order `2m` give convergence of the moments of order `p < 2m`, since `|E min(|S|,K)^p - E|S|^p| ≤ K^{p-2m}C` and `min(|x|,K)^p` is bounded and continuous. Here `C` is the maximum of `2^m m!` and the moment of `N(0,1)` (no Fatou argument).
**`tendsto_integral_norm_rpow`.** `z ↦ (uz_j)` shows that `d^{-1/2}∑z_j` is rotation invariant. Divide the previous limit by `2^{p/2}κ_p`, `κ_p > 0`.

## `Khinchin`
**`hasDerivAt_khinchin_sqrt`.** Chain rule: `c_j = √s_j`, `c_j' = s_j'/(2√s_j)`, `L c' = p∑r_j c_j' = p∑(p/2)√s_j I_j s_j'/(2√s_j) = (p²/4)∑s_j'I_j` (`r_j` is real).
**Lemma 5.1.** From `d` to `d+1`, on `𝕋^{d+1}`: `s_j(t) = (1-t)/d` (`j ≤ d`), `s_{d+1}(t) = t`, `0 ≤ t ≤ 1/(d+1)`. `Φ(0)` and `Φ(1/(d+1))` are the two norms to the power `p`. `Φ` is continuous on the closed interval, because `𝒦_p^p` is differentiable at every `c ≠ 0` and `c` depends continuously on `t`. In the interior `Φ'(t) = (p²/4)(I_{d+1} - (1/d)∑_{j≤d}I_j) = (p²/4)(I_{d+1} - I_1)`, by symmetry (`radialMean_eq_of_norm_eq`), and
`t < (1-t)/d` for `t < 1/(d+1)`, so `I_{d+1} > I_1` by Lemma 3.1 (`radialMean_lt`). `strictMonoOn_of_deriv_pos`.
**Theorem 5.2.** Fix `d`. `𝒦_p` has a maximum on the (compact) unit sphere, at `c`. It is a critical point, so a Hilbert point (Lemma 1.5), so its `m ≥ 1` nonzero coefficients have the same modulus `m^{-1/2}` (Theorem 1.4). `khinchin_congr` (rotations of the variables) and `khinchin_comp_injective` (marginals and permutations; `khinchin_snoc_zero` is a case) give `𝒦_p(c) = ‖m^{-1/2}∑_{j≤m}z_j‖_p ≤ lim = Γ(1+p/2)^{1/p}` (Lemma 5.1, `tendsto_khinchin`). Homogeneity (`khinchin_smul`).
**Optimality.** If `C` works for all `d`, take `c = d^{-1/2}(1,…,1)` and `d → ∞`.
**(1.6).** `p ≥ 2`: lower bound `‖·‖₂ ≤ ‖·‖_p`; upper bound Theorem 5.2 (`p = 2`: equality of the norms). `p ≤ 2`: `‖·‖_p ≤ ‖·‖₂`.
