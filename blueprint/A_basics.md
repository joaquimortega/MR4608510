# A. Definitions, Fourier analysis on the torus, Riesz projection

## `Defs`
`IsOrthogonal p f φ` is the paper's convention for `⟨f, φ⟩ = 0`: the integral if `p ≥ 2`; if `p < 2`, `f` is in the closure in `H^p` of the analytic polynomials `g` with `⟨g, φ⟩ = 0`. `dualNorm` is a supremum over analytic polynomials, because for `p < 2` and `φ ∉ L^q` the integral `⟨g, φ⟩` need not converge for `g ∈ H^p`; `dualNorm_eq_iSup_memHardy` gives (2.1).
`IsRieszProj ψ χ` describes `χ = Pψ` by the Fourier coefficients, so `P` makes sense on `L^q`, `1 ≤ q ≤ ∞` (the paper needs `q = p/(p-1) ∈ (1,2)` in Theorem 2.2 for `p > 2`).

## `Torus/*`
Copied from MR4386412: monomials, uniqueness (`ae_eq_of_coeff_eq`), images of the Haar measure (`measurePreserving_monoMap`), averages and Fejér means (`exists_fejer`, `exists_trigPoly_tendsto`), Parseval's formula for polynomials (`eLpNorm_two_trigPoly`), cosets (`IsCoset.isContractiveLp`, `example_2_2`), `isContractiveLp_two`, nonvanishing (`MemHardy.ae_ne_zero`), Shapiro's theorem (`shapiro`).
General facts used by several later modules are also here: `measurePreserving_toCircle`, `measurePreserving_mul_mulSingle`, `measurePreserving_diagonal_mul`, the average over one variable (`integral_eq_integral_integral_mulSingle`), the coefficients of a translate (`coeff_translate`), integrability of continuous functions (`memLp_of_continuous_haarT`, `integrable_of_continuous_haarT`) and the Lipschitz bound `abs_rpow_sub_rpow_le`.
**One theorem was added in `Torus/Average`**: `exists_average_tendsto`, a version of `exists_trigPoly_tendsto` that also gives the probability measures `ν N` with `average (ν N) f =ᵐ trigPoly (c N)` and hence `‖c N α‖ ≤ ‖coeff f α‖` (as `|∫ z^α dν| ≤ 1`). It is the first part of the proof there. Used in `memHardy_two_of_dualNorm_lt_top` and `exists_memHardy_exp`.

## `Basic`
Also here: the symmetry and homogeneity of the pairing (`pairing_swap`, `pairing_const_mul_left`, `pairing_const_mul_right`), elementary facts on `lin c` (`continuous_lin`, `norm_lin_le`, `linAt_eq_lin`) and on `norm2` (`norm2_eq_norm`, `norm2_pos`, `norm2_const_mul`, `sq_norm2`).
- `memHardy_trigPoly`: `coeff_trigPoly`; continuous, so in `L^p`. `mono_exponent`: probability space. `add`, `const_mul`, `congr_ae`: linearity of `coeff` (`p ≥ 1` gives integrability; for `const_mul` none is needed).
- `mul_trigPoly`: `coeff (f z^β) α = coeff f (α - β)`, and `α ∉ ℕ₀^d`, `β ∈ ℕ₀^d` imply `α - β ∉ ℕ₀^d`; sum over the support. Boundedness of the polynomial gives `L^p`.
- `pairing_trigPoly`: finite sum of integrals. `IsRieszProj.pairing_trigPoly`: both sides are `∑ c_α conj(ψ̂(α))`, since `χ̂ = ψ̂` on `ℕ₀^d`. `ae_eq`: uniqueness.
- `exists_isRieszProj`: `isContractiveLp_two (cone ι)` gives `g ∈ L²` with `ĝ = 1_{cone} ψ̂`.
- `exists_tendsto`: `exists_trigPoly_tendsto`; the frequencies of `c N` are in the spectrum of `f`, so in the cone.
- `integrable_mul_conj`, `tendsto_pairing`: Hölder, `|⟨F_N - f, g⟩| ≤ ‖F_N - f‖_p ‖g‖_q`.
- `IsRieszProj.pairing_eq`: take the polynomials `f_N → f` of `exists_tendsto`, the same in `L^p` and `L²`. `⟨f_N, ψ⟩ = ⟨f_N, χ⟩`; the left side tends to `⟨f, ψ⟩` (`L^p`, `L^q`), the right one to `⟨f, χ⟩` (`L²`).
- `memLp_dualFun`: `||φ|^{p-2}φ| = |φ|^{p-1}` where `φ ≠ 0`. If `p > 1`, `|φ|^{(p-1)q} = |φ|^p`. If `p = 1`, `q = ∞` and the modulus is `≤ 1`.
- `pairing_dualFun`: pointwise `φ conj(|φ|^{p-2}φ) = |φ|^p`, also where `φ = 0`.
- `tendsto_eLpNorm_atTop`: `‖f‖_n ≤ ‖f‖_∞` (mass one). If `a < ‖f‖_∞`, then `m = μ{|f| > a} > 0` and `‖f‖_n ≥ a m^{1/n} → a`.
