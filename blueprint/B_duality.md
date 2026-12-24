# B. Duality (Section 2)

## `Duality`
Write `ψ = |φ|^{p-2} φ` (`dualFun p.toReal φ`), `q` the conjugate exponent; `ψ ∈ L^q`.

**Lemma 2.1.** `shapiro` for the subspace of functions `{h | h ∈ L^p, [h] ∈ Y}`. For `p = 1` it needs `φ ≠ 0` a.e.: `MemHardy.ae_ne_zero`.

**`isHilbertPoint_of_lt_two`.** `f_k → f` in `L^p`, `‖φ‖_p ≤ ‖φ+f_k‖_p`; take limits. It is used in Theorem 2.2 (b), Corollaries 2.3 and 2.4. **`IsHilbertPoint.congr_ae`**: used in Theorem 1.1.

**Theorem 2.2 (a), ⇐.** (`⟨f,ψ⟩` is the conjugate of the integral in Lemma 2.1.) Let `Pψ = lφ`, `l > 0`, and `f ∈ H^p` with `⟨f, φ⟩ = 0`. Then `⟨f, ψ⟩ = 0`:
* `p ≥ 2`: `f, φ ∈ H²`, and `IsRieszProj.pairing_eq` gives `⟨f, ψ⟩ = l⟨f, φ⟩ = 0`;
* `p < 2`: polynomials `g_k → f` in `L^p` with `⟨g_k, φ⟩ = 0`, so `⟨g_k, ψ⟩ = l⟨g_k, φ⟩ = 0`; take limits (`tendsto_pairing`).
By `shapiro` with `Y` = the multiples of `f`, `‖φ‖_p ≤ ‖φ + f‖_p`.

**Theorem 2.2 (a), ⇒.** Let `Y` be the space of the analytic polynomials `g` with `⟨g, φ⟩ = 0`. They satisfy `IsOrthogonal p g φ` for all `p`, so (1.1) and Lemma 2.1 give `⟨g, ψ⟩ = 0` for `g ∈ Y`. *For `p < 2` the paper then decomposes `f = ⟨f,Pψ⟩/‖Pψ‖² Pψ + h` and says that `h ∈ Y`; this is not justified, since the last step only shows `Y ⊆ ker⟨·,ψ⟩` (NOTEBOOK 1). For `p > 2` the roles are reversed and the step is correct.* Instead, for all `p`:
the functionals `g ↦ ⟨g, φ⟩`, `g ↦ ⟨g, ψ⟩` on the analytic polynomials satisfy `ker ⟨·,φ⟩ ⊆ ker ⟨·,ψ⟩`. As `φ ≠ 0`, there is `g₁` with `⟨g₁, φ⟩ = 1` (some `φ̂(α) ≠ 0`, `α ∈ ℕ₀^d`; uniqueness). With `a = ⟨g₁, ψ⟩`, `g - ⟨g,φ⟩g₁ ∈ Y` gives `⟨g,ψ⟩ = a⟨g,φ⟩` for every `g`; with `g = z^α`, `ψ̂(α) = ā φ̂(α)` on `ℕ₀^d`, that is `Pψ = āφ`.
It remains `a > 0`. First `a ≠ 0`: otherwise `⟨φ_N, ψ⟩ = 0` for the polynomials `φ_N → φ`, and in the limit `‖φ‖_p^p = ⟨φ,ψ⟩ = 0`. Then `φ ∈ L²`: clear if `p ≥ 2`; if `p < 2`, `ψ ∈ L^q ⊆ L²` has a projection `χ ∈ H²` (`exists_isRieszProj`) and `χ = āφ` a.e. By `pairing_eq` with `f = φ`: `‖φ‖_p^p = ⟨φ,ψ⟩ = a‖φ‖₂²`, so `a > 0`.

**`memHardy_two`, `dualNorm_lt_top`.** The first is in the previous proof (`p ≥ 2`: inclusion). For `p < ∞`, `|⟨g,φ⟩| = l^{-1}|⟨g,ψ⟩| ≤ l^{-1}‖g‖_p‖ψ‖_q` for polynomials; for `p = ∞`, `|⟨g,φ⟩| ≤ ‖g‖_∞‖φ‖₁`.

**`dualNorm_eq_top`**: from `memHardy_two_of_dualNorm_lt_top`.

**`memHardy_two_of_dualNorm_lt_top`.** `p ≥ 2`: inclusion. `p < 2`: for `S ⊆ ℕ₀^d` finite and `g = ∑_S φ̂(α)z^α`, `∑_S|φ̂|² = ⟨g,φ⟩ ≤ ‖φ‖_*‖g‖_p ≤ ‖φ‖_*‖g‖₂ = ‖φ‖_*(∑_S|φ̂|²)^{1/2}`, so `∑_S|φ̂|² ≤ ‖φ‖_*²`. The Fejér polynomials have `|c_N(α)| ≤ |φ̂(α)|` (`exists_average_tendsto`), so `‖φ_N‖₂ ≤ ‖φ‖_*`; `φ_N → φ` in `L¹`, a.e. for a subsequence, and Fatou's lemma gives `‖φ‖₂ ≤ ‖φ‖_*`.

**`isOrthogonal_iff`.** `Pψ = lφ`. `p ≥ 2`: `⟨f,ψ⟩ = l⟨f,φ⟩`. `p < 2`: ⇒ as in (a). ⇐: `f_N → f` polynomials, `⟨f_N,ψ⟩ → 0`. Fix a polynomial `g₀` with `⟨g₀,ψ⟩ ≠ 0` (one of the `φ_N`). Then `f_N - (⟨f_N,ψ⟩/⟨g₀,ψ⟩)g₀ → f` and it is orthogonal to `ψ`, so to `φ`. **`isOrthogonal_iff_pairing`:** for `p < ∞`, with `pairing_eq`; for `p = ∞` it is the definition.

**`dualNorm_eq_iSup_memHardy`.** `≤`: polynomials are in `H^p`. `≥`: let `g ∈ H^p`, `g_N` its polynomials, `‖g_N‖_p ≤ ‖g‖_p`. If `p < ∞`, `⟨g_N,φ⟩ → ⟨g,φ⟩` by Hölder. If `p = ∞`, `φ ∈ L¹`: given `ε`, take a trigonometric polynomial `Q` with `‖φ-Q‖₁ < ε`; `|⟨g_N-g,φ⟩| ≤ 2‖g‖_∞ε + ‖g_N-g‖₁‖Q‖_∞`.

**Theorem 2.2 (b).** The product is `≥ ‖φ‖₂²` always (use polynomials `φ_N`: `⟨φ_N,φ⟩ → ‖φ‖₂²` as `φ ∈ L²`, `‖φ_N‖_p ≤ ‖φ‖_p`). All norms are finite and `≠ 0` except perhaps `‖φ‖_*`.
*Necessity of (2.2).* Let `g` be a polynomial with `t = ⟨g,φ⟩ ≠ 0`, `g = sφ + h`, `s = t/‖φ‖₂²`, `h = g - sφ ∈ H^p ∩ H²`, `⟨h,φ⟩ = 0`. By `isOrthogonal_iff_pairing`, `h/s` is admissible in (1.1): `‖g‖_p = |s|‖φ + h/s‖_p ≥ |s|‖φ‖_p`. That is `|⟨g,φ⟩|/‖g‖_p ≤ ‖φ‖₂²/‖φ‖_p`.
*Sufficiency.* Now `|⟨g,φ⟩| ≤ ‖φ‖₂²/‖φ‖_p ‖g‖_p` for polynomials, hence for `g ∈ H^p ∩ H²` (approximation in `L²`, and `‖g_N‖_p ≤ ‖g‖_p`). If `p ≥ 2` and `⟨f,φ⟩ = 0`, take `g = φ + f`: `‖φ‖₂² ≤ ‖φ‖₂²‖φ+f‖_p/‖φ‖_p`. If `p < 2`, do this for the polynomials `f_k → f` with `⟨f_k,φ⟩ = 0` and take limits.

**Corollary 2.3.** ⇒ `memHardy_two`, `dualNorm_lt_top`, and `‖P_φf‖_p = |⟨f,φ⟩|‖φ‖_p/‖φ‖₂² ≤ ‖f‖_p` by (b). ⇐ if `⟨f,φ⟩ = 0`, `f ∈ H^p ∩ H²`, then `P_φ(φ+f) = φ`; for `p < 2` limits as before.

**`isHilbertPoint_two_iff`:** Pythagoras (or (a): `|φ|^0 φ = φ`). **`isHilbertPoint_top_of_eventually`:** `f ∈ H^∞`, `⟨f,φ⟩ = 0`; `‖φ‖_n ≤ ‖φ+f‖_n` for large `n`; `tendsto_eLpNorm_atTop`. **Corollary 2.5.** `p < ∞`: `|φ|^{p-2}φ = |C|^{p-2}φ` a.e., use (a). `p = ∞`: the limit.

## `Hyperplane`
`T` = directions of the hyperplane. Let `L(f) = ⟨f,ψ⟩`, continuous on `hardySubmodule ι p`, `L(φ) = ‖φ‖_p^p ≠ 0`. `ker L` is closed, a coatom, and supporting by Lemma 2.1. If `T` is supporting, Lemma 2.1 with `Y = T` gives `T ≤ ker L ≠ ⊤`, so `T = ker L`.
**Corollary 2.4.** `f ∈ T_p ⇔ ⟨f,ψ⟩ = 0`, `f ∈ T_2 ⇔ ⟨f,φ⟩ = 0`. ⇒: `isOrthogonal_iff` and `isOrthogonal_iff_pairing`. ⇐: if `f ∈ H^p ∩ H²`, `⟨f,φ⟩ = 0`, then `f ∈ T_2`, so `f ∈ T_p` and `‖φ‖_p ≤ ‖φ+f‖_p`; for `p < 2` apply it to polynomials and take limits.

## `OneVariable` (Theorem 1.1)
Every `α : Fin 1 →₀ ℤ` is in `cone` or `-α` is. Sufficiency is Corollary 2.5 (Hilbert points are stable under equality a.e.).

**Necessity, `p < ∞`.** `Pψ = lφ`, `φ ∈ H²`. For `f = z^n`, `n ≥ 0`, `φf ∈ H^p ∩ H²`, and `pairing_eq` gives `l∫|φ|²f = l⟨φf,φ⟩ = ⟨φf,ψ⟩ = ∫|φ|^pf`. Taking conjugates, the same for `f̄`. So `l|φ|²` and `|φ|^p` have the same Fourier coefficients, `l|φ|² = |φ|^p` a.e., and `|φ| = l^{1/(p-2)}` a.e. as `φ ≠ 0` a.e.

**Necessity, `p = ∞`.** The paper perturbs the outer factor of `φ = IE`: `f_η = IE^{1+η} = φE^η`. Here `φ` is multiplied by `exp(ηh)` with `Re h` bounded, a truncation of `-log|E|`, so that no factorization is needed (NOTEBOOK).
*`exists_memHardy_exp`.* `v` real, bounded by `K`. Let `χ = Pv ∈ H²` and `h = 2χ - v̂(0)`. `h + h̄` has coefficients `2v̂` (`v̂(-n) = conj v̂(n)`), so `Re h = v` a.e. Replace `h` by `v + i Im h`, which is equal to it a.e.: now `Re h = v` everywhere, so that `|Re∫h(ζz)dν(ζ)| ≤ K` for every `z` and every probability `ν` (also if the integral diverges). Let `ν_N`, `h_N = ν_N * h` as in `exists_average_tendsto`: analytic polynomials, `|Re h_N| = |ν_N * v| ≤ K`, `h_N → h` in `L²` and a.e. for a subsequence. `exp(ηh_N) = ∑(ηh_N)^k/k!` converges uniformly, and the terms are analytic polynomials, so its coefficients vanish outside `ℕ₀`. `|exp(ηh_N)| ≤ e^{|η|K}`; dominated convergence gives the same for `exp(ηh)`.
*Products:* `f, g ∈ H^∞ ⇒ fg ∈ H^∞`: `f g_N → fg` in `L¹`, `mul_trigPoly`.
*The argument.* `M = ‖φ‖_∞ > 0`. Let `v = min(1, log(M/|φ|))` where `0 < |φ| ≤ M`, and `v = 0` elsewhere (a null set). `0 ≤ v ≤ 1`. For `0 < η ≤ 1`, `f_η = φ exp(ηh) ∈ H^∞` and `|f_η| = |φ|e^{ηv} ≤ M`. Theorem 2.2 (b) and `dualNorm_eq_iSup_memHardy` give `Re⟨f_η,φ⟩ ≤ M‖φ‖_* = ‖φ‖₂²`, that is `Re∫|φ|²(e^{ηh}-1)/η ≤ 0`. As `η → 0`, by dominated convergence (`|e^w-1| ≤ |w|e^{|Re w|}`), `∫|φ|²v ≤ 0`. So `v = 0` a.e. and `|φ| = M` a.e.
