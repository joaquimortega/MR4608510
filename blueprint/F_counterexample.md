# F. Conjecture 3.1 is false (`Counterexample`; not in the paper)

`φ_b(z) = z₁ + z₂ + bz₃`, `0 < b < 1`, `I_j(b,p) = radialMean (p-2) ![1,1,b] j`, `r_j = rieszCoeff p ![1,1,b] j`, so that `r_1 = (p/2)I_1`, `r_3 = (p/2)bI_3` (`rieszCoeff_eq`), and `I_1 = I_2` (`radialMean_eq_of_norm_eq`). By (3.10) `φ_b` is a Hilbert point in `H^p(𝕋³)` if and only if `I_1 = I_3`.

**1. `eventually_radialMean_zero_lt`** (`1 < p < 2`, `b → 0⁺`).
* `I_3(b) = ∫₀¹∫|z₁+z₂+brz₃|^{p-2}dm₃ 2rdr`. By Fatou's lemma (`z₁+z₂ ≠ 0` a.e.) `liminf I_3(b) ≥ A := ∫|z₁+z₂|^{p-2} = Γ(p-1)/Γ(p/2)²` (`integral_norm_sum_two_rpow`, `p-2 > -1`).
* `I_1(b) = (2/p)r_1(b) → (2/p)r_1(0)` (`continuousAt_rieszCoeff` at `(1,1,0)`). For `c = (1,1,0)`, `r_1 = r_2`, `r_3 = 0` and `r_1+r_2+r_3 = ‖φ_0‖_p^p` (`pairing_dualFun`), so `r_1(0) = Γ(p+1)/(2Γ(p/2+1)²)` and the limit is `B := Γ(p)/Γ(p/2+1)²`.
* `A/B = p²/(4(p-1)) > 1`, because `p²-4(p-1) = (p-2)² > 0`.

**2. `integral_posLog_lt`.** By (3.9) with `a = 1`, `|w+b| < |1+bw|` for `|w| < 1`; `log⁺` is monotone, and strictly monotone where `|1+bw| > 1`, for instance in a neighbourhood of `w = 1/2`. The functions are bounded.

**3. `eventually_radialMean_two_lt`** (`b` fixed, `q = p-2 → 0⁻`). By `radialMean_eq_integral_areaD`, `I_j = ∫_{𝕋³}∫_𝔻|c_jw+C_j(z)|^q`, `C_j(z) = ∑_{i≠j}c_iz_i`. Let `J_j` be the same integral with `log|·|`.
* `(I_j-1)/q → J_j`: `(x^q-1)/q → log x` for `x > 0`, and for `-1/4 ≤ q < 0`, `|(x^q-1)/q| ≤ |log x|max(1,x^q) ≤ K(x^{-1/2}+x)`, integrable by `exists_lintegral_areaD_le`. Dominated convergence.
* `J_3 = ∫_𝔻 log⁺|1+bw|`: integrate `log|bw+z₁+z₂|` first in `z₂`: Jensen's formula `∫_𝕋 log|z+a|dm₁ = log⁺|a|` (`circleAverage_log_norm_add_const_eq_posLog`, `integral_circle_eq_circleAverage`); then `w ↦ wz₁`. In the same way `J_1 = ∫_𝔻 log⁺|w+b|` (`log|w+z₂+bz₃|`, first `z₂`, then rotate `w`).
* `(I_3-I_1)/q → J_3-J_1 > 0`, so `I_3 < I_1` for `q < 0` near `0`.

**4. `eventually_exists_isHilbertPoint`.** Let `p` be as in 3 for `b = 1/2`, `1 < p < 2`. `h(b) = r_3(b)/b - r_1(b) = (p/2)(I_3-I_1)` is continuous on `(0,1/2]`, positive at some `b₀ < 1/2` by 1, negative at `1/2` by 3. So `h(b) = 0` for some `b ∈ (b₀,1/2)`: `I_1 = I_2 = I_3`, and `isHilbertPoint_lin_iff` applies.

**5. `not_conjecture31`.** The moduli of the coefficients are `1, 1, b`, `0 < b < 1`.

*Numerical values* (not formalized): `b ≈ 0.7877, 0.6521, 0.4355, 0.1028` for `p = 1, 1.2, 1.5, 1.9`.
