# F. Conjecture 3.1 is false (module `Counterexample`; not in the paper)

## Statement and scope

Conjecture 3.1 says that Theorem 1.4 holds also for `1 ≤ p < 2`: if `∑c_jz_j` is a Hilbert point in `H^p(𝕋^d)`, then its nonzero coefficients have the same modulus. In Lean it is `Conjecture31`, a statement for all `d` and all `p ∈ [1,2)`.

**Theorem.** There is `ε > 0` such that for every `p ∈ (2-ε, 2)` there is `b ∈ (0,1)` for which `φ_b(z) = z₁+z₂+bz₃` is a Hilbert point in `H^p(𝕋³)` (`eventually_exists_isHilbertPoint`). Hence Conjecture 3.1 is false (`not_conjecture31`).

The proof is for `d = 3`. The number `ε` is not explicit, and nothing is proved for a given value of `p` (for instance `p = 1`). The case `d = 2` of the conjecture is true, and Theorem 1.4 (`p > 2`) is not affected. (A Hilbert point for `d > 3` should be obtained by adding coefficients equal to `0`; this is not formalized.)

## Notation

`I_j = I_j(b,p) = radialMean (p-2) ![1,1,b] j`, the integrals of Theorem 1.2, and `r_j = rieszCoeff p ![1,1,b] j`, the coefficient of `z_j` in `P(|φ_b|^{p-2}φ_b)`. The indices `j = 1,2,3` here are `0,1,2` in Lean, and `z_1,z_2,z_3` are `z 0, z 1, z 2`. By `rieszCoeff_eq`, `r_1 = (p/2)I_1` and `r_3 = (p/2)bI_3`; by symmetry `I_1 = I_2`. By Theorem 1.2 and (3.10) (`isHilbertPoint_lin_iff`), `φ_b` with `b > 0` is a Hilbert point if and only if `I_1 = I_3`.

So we need `b` with `I_3(b,p) = I_1(b,p)`. Step 1 gives `I_3 > I_1` for small `b`, Step 3 gives `I_3 < I_1` for `b = 1/2`, and Step 4 applies the intermediate value theorem.

## Step 1. `I_3 > I_1` for `1 < p < 2` and small `b > 0` (`eventually_radialMean_zero_lt`)

* **Lower bound of `I_3`.** `I_3 = ∫_{𝕋³}∫_𝔻 |bw+z_1+z_2|^{p-2} dA(w) dm_3(z)` (`radialMean_eq_integral_areaD`). As `p-2 < 0` and `|w| < 1`, the integrand is at least `(|z_1+z_2|+b)^{p-2}`. So `I_3 ≥ ∫(|z_1+z_2|+b)^{p-2} dm_3` (`integral_le_radialMean_two`).
* **Its limit.** `z_1+z_2 ≠ 0` a.e., and `(|z_1+z_2|+b)^{p-2} ≤ |z_1+z_2|^{p-2}`, which is integrable since `p-2 > -1`. By dominated convergence the lower bound tends, as `b → 0⁺`, to `A = ∫|z_1+z_2|^{p-2} = Γ(p-1)/Γ(p/2)²` (`tendsto_integral_add_rpow`; the integral is `integral_norm_add_rpow`).
* **The value of `r_1` at `b = 0`.** Put `ψ = z_1+z_2`. By the definition of the coefficients, `r_1+r_2 = ∫|ψ|^{p-2}ψ·conj(ψ) = ∫|ψ|^p`, and `r_1 = r_2`. So `r_1 = Γ(p+1)/(2Γ(p/2+1)²)` (`rieszCoeff_coeffs_zero`).
* **The limit of `I_1`.** `r_1` is continuous in `b` (`continuousAt_rieszCoeff`) and `I_1 = (2/p)r_1`. So `I_1 → B = Γ(p)/Γ(p/2+1)²` as `b → 0⁺` (`tendsto_radialMean_zero`).
* **Comparison.** `Γ(p) = (p-1)Γ(p-1)` and `Γ(p/2+1) = (p/2)Γ(p/2)`, so `A/B = p²/(4(p-1))`. This is `> 1`, because `p²-4(p-1) = (p-2)² > 0`.

## Step 2. An inequality for `log⁺` (`integral_posLog_lt`)

For `0 < b < 1`: `∫_𝔻 log⁺|w+b| dA < ∫_𝔻 log⁺|1+bw| dA`.

For `|w| < 1` one has `|1+bw|²-|w+b|² = (1-b²)(1-|w|²) ≥ 0`, which is (3.9) (`norm_add_le_norm_one_add`). `log⁺` is increasing, so the integrands are ordered. Near `w = 1/2` one has `log⁺|w+b| < log⁺|1+bw|`: the right side is positive, and `|w+b| < |1+bw|`. Both integrands are continuous and bounded on `𝔻`, so the inequality of the integrals is strict.

## Step 3. `I_3 < I_1` for `0 < b < 1` and `p` close to `2` (`eventually_radialMean_two_lt`)

Let `X_j(z,w) = |c_jw+∑_{i≠j}c_iz_i|` on `𝕋³×𝔻`, where `c = (1,1,b)`. Then `I_j = ∫X_j^{p-2}`. Put `J_j = ∫log X_j` and `q = p-2 → 0⁻`.

* **`(I_j-1)/q → J_j`** (`tendsto_radialMean_sub_one`). `X_j > 0` a.e. For `x > 0`, `(x^q-1)/q → log x`, and for `-1/4 ≤ q < 0`, `|(x^q-1)/q| ≤ 4(x^{-1/2}+x)` (`abs_rpow_sub_one_div_le`). The function `4(X_j^{-1/2}+X_j)` is integrable (`integrable_norm_add_rest`). Dominated convergence.
* **`J_3 = ∫_𝔻 log⁺|1+bw|` and `J_1 = ∫_𝔻 log⁺|w+b|`** (`integral_log_two`, `integral_log_zero`). Both have the form `∫log|aw+z_2+dz_k|` where `z_k` is another variable than `z_2`, that is `k ≠ 2` (`k ≠ 1` in Lean; `integral_log_eq_integral_posLog`): `(a,d,k) = (b,1,1)` for `J_3` and `(1,b,3)` for `J_1`. Integrate first in `z_2`, by the invariance of the Haar measure. Jensen's formula on the circle, `∫_𝕋 log|u+e| dm_1(u) = log⁺|e|` (`integral_log_norm_coe_mul_add`), gives `∫log⁺|aw+dz_k|`. The rotation `w ↦ z_kw` of the disc turns this into `∫_𝔻 log⁺|aw+d| dA(w)`.
* **Conclusion.** `(I_3-I_1)/q → J_3-J_1`, which is `> 0` by Step 2. As `q < 0`, `I_3 < I_1` for `p` close to `2`. How close depends on `b`.

## Step 4. The counterexample (`eventually_exists_isHilbertPoint`)

Take `p ∈ (1,2)` so close to `2` that Step 3 holds for `b = 1/2`. By Step 1 there is `b_0 ∈ (0,1/2)` with `I_3 > I_1`. The function `h(b) = r_3(b)/((p/2)b) - r_1(b)/(p/2)`, which is `I_3-I_1`, is continuous on `[b_0,1/2]`, with `h(b_0) > 0 > h(1/2)`. So `h(b) = 0` for some `b ∈ [b_0,1/2]`. Then `I_1 = I_2 = I_3`, and `φ_b` is a Hilbert point.

## Step 5. (`not_conjecture31`)

The coefficients of `φ_b` are `1, 1, b` with `0 < b < 1`: they do not have the same modulus.

## Numerical values (not formalized)

Solving `I_1 = I_3` numerically gives `b ≈ 0.7877, 0.6521, 0.4355, 0.1028` for `p = 1, 1.2, 1.5, 1.9`. These values are not covered by the proof.
