# B. Duality (Section 2)

## `Duality`
Write `ψ = |φ|^{p-2} φ` (`dualFun p.toReal φ`), `q` for the conjugate exponent; `ψ ∈ L^q`.

**Lemma 2.1 and Theorem 2.2 (a)** use `shapiro` for the multiples of a single function `h ∈ L^p`: `‖φ‖_p ≤ ‖φ + a h‖_p` for all `a ∈ ℂ` if and only if `⟨h, ψ⟩ = 0`. For `p = 1` this needs `φ ≠ 0` a.e. (`MemHardy.ae_ne_zero`). Lemma 2.1 for a subspace `Y` follows function by function (`⟨ψ, h⟩` is the conjugate of `⟨h, ψ⟩`).

**Theorem 2.2 (a), ⇐.** Let `Pψ = lφ`, `l > 0`, and let `f ∈ H^p` satisfy `⟨f, φ⟩ = 0`. Then `⟨f, ψ⟩ = 0`:
* `p ≥ 2`: `f, φ ∈ H²`, and `IsRieszProj.pairing_eq` gives `⟨f, ψ⟩ = l⟨f, φ⟩ = 0`;
* `p < 2`: there are polynomials `g_k → f` in `L^p` with `⟨g_k, φ⟩ = 0`, so `⟨g_k, ψ⟩ = l⟨g_k, φ⟩ = 0`; take limits (`tendsto_pairing`).

Hence `‖φ‖_p ≤ ‖φ + f‖_p`.

**Theorem 2.2 (a), ⇒.** *First step.* If `g` is an analytic polynomial with `⟨g, φ⟩ = 0`, then `⟨g, ψ⟩ = 0`. Indeed all multiples `ag` are admissible in (1.1), for every `p`.
*For `p < 2` the paper then decomposes `f = ⟨f,Pψ⟩/‖Pψ‖² Pψ + h` and says that `h` is orthogonal to `φ`; this is not justified, since the first step only shows `ker⟨·,φ⟩ ⊆ ker⟨·,ψ⟩` (NOTEBOOK 1). For `p > 2` the roles are reversed and the step is correct.* Instead, for all `p`:
*Second step: `Pψ = aφ` for some `a ∈ ℂ`.* As `φ ≠ 0`, there is a polynomial `d` with `⟨d, φ⟩ = 1` (some `φ̂(α) ≠ 0`, `α ∈ ℕ₀^d`, by uniqueness). Put `b = ⟨d, ψ⟩`. Applying the first step to `g - ⟨g,φ⟩d` gives `⟨g,ψ⟩ = b⟨g,φ⟩` for every polynomial `g`. With `g = z^α` this is `ψ̂(α) = b̄ φ̂(α)` on `ℕ₀^d`, so `a = b̄`.
*Third step: `a ≠ 0`.* Otherwise `⟨φ_N, ψ⟩ = 0` for the polynomials `φ_N → φ`, and in the limit `‖φ‖_p^p = ⟨φ,ψ⟩ = 0`.
*Fourth step: `φ ∈ H²`.* This is clear if `p ≥ 2`. If `p < 2`, `ψ ∈ L^q ⊆ L²` has a projection `χ ∈ H²` (`exists_isRieszProj`), and `χ = aφ` a.e.
*Conclusion.* `IsRieszProj.pairing_eq` with `f = φ` gives `‖φ‖_p^p = ⟨φ,ψ⟩ = ā‖φ‖₂²`, so `a > 0`.

**`isHilbertPoint_of_lt_two`.** For `p < 2` it is enough to have (1.1) for polynomials: take `f_k → f` in `L^p` with `⟨f_k, φ⟩ = 0` and pass to the limit. **`isHilbertPoint_of_forall_memHardy_two`.** For every `p`, it is enough to have (1.1) for `f ∈ H^p ∩ H²`: if `p ≥ 2` this is all of `H^p`, and if `p < 2` polynomials are in `H²`. The sufficiency in Theorem 2.2 (b) and in Corollaries 2.3 and 2.4 goes through it. **`IsHilbertPoint.congr_ae`** is used in Theorem 1.1.

**`memHardy_two`, `dualNorm_lt_top`.** The first follows from (a) and the fourth step. For `p < ∞`, `|⟨g,φ⟩| = l^{-1}|⟨g,ψ⟩| ≤ l^{-1}‖g‖_p‖ψ‖_q` for polynomials; for `p = ∞`, `|⟨g,φ⟩| ≤ ‖g‖_∞‖φ‖₁`.

**`memHardy_two_of_dualNorm_lt_top`.** `p ≥ 2`: inclusion. `p < 2`: let `S ⊆ ℕ₀^d` be finite with `φ̂ ≠ 0` on `S`, and `g = ∑_S φ̂(α)z^α`. Then `∑_S|φ̂|² = ⟨g,φ⟩ ≤ ‖φ‖_*‖g‖_p ≤ ‖φ‖_*‖g‖₂ = ‖φ‖_*(∑_S|φ̂|²)^{1/2}`, so `∑_S|φ̂|² ≤ ‖φ‖_*²`. The Fejér polynomials `φ_N` have coefficients with `|c_N(α)| ≤ |φ̂(α)|` (`exists_average_tendsto`), so `‖φ_N‖₂ ≤ ‖φ‖_*`. Now `φ_N → φ` in `L¹`, hence a.e. for a subsequence, and Fatou's lemma gives `‖φ‖₂ ≤ ‖φ‖_*`. **`dualNorm_eq_top`** follows.

**`isOrthogonal_iff`.** `Pψ = lφ`. `p ≥ 2`: `⟨f,ψ⟩ = l⟨f,φ⟩`. `p < 2`: ⇒ as in (a). ⇐: take polynomials `f_N → f` in `L^p`; then `⟨f_N,φ⟩ = l^{-1}⟨f_N,ψ⟩ → 0`. With `d` as in the second step, `f_N - ⟨f_N,φ⟩d → f`, and these are orthogonal to `φ`. **`isOrthogonal_iff_pairing`:** for `p < ∞`, with `pairing_eq`; for `p = ∞` it is the definition.

**`dualNorm_eq_iSup_memHardy`.** `≤`: polynomials are in `H^p`. `≥`: let `g ∈ H^p` and `g_N` its polynomials, with `‖g_N‖_p ≤ ‖g‖_p`. If `p < ∞`, `⟨g_N,φ⟩ → ⟨g,φ⟩` by Hölder. If `p = ∞`, then `φ ∈ L¹`, `g_N → g` a.e. along a subsequence and `|g_N| ≤ ‖g‖_∞`; use dominated convergence.

**Theorem 2.2 (b).** The product is always `≥ ‖φ‖₂²` (polynomials `φ_N`: `⟨φ_N,φ⟩ → ‖φ‖₂²` as `φ ∈ L²`, and `‖φ_N‖_p ≤ ‖φ‖_p`). All norms are finite and `≠ 0`, except that `‖φ‖_*` may be infinite.
*Necessity of (2.2).* Let `g` be a polynomial with `t = ⟨g,φ⟩ ≠ 0`, `s = t/‖φ‖₂²` and `h = g - sφ ∈ H^p ∩ H²`, so `⟨h,φ⟩ = 0`. By `isOrthogonal_iff_pairing`, `h/s` is admissible in (1.1): `‖g‖_p = |s|‖φ + h/s‖_p ≥ |s|‖φ‖_p`. That is, `|⟨g,φ⟩|/‖g‖_p ≤ ‖φ‖₂²/‖φ‖_p`.
*Sufficiency.* Now `|⟨g,φ⟩| ≤ (‖φ‖₂²/‖φ‖_p) ‖g‖_p` for polynomials, hence for `g ∈ H^p ∩ H²` (approximation in `L²` with `‖g_N‖_p ≤ ‖g‖_p`). If `f ∈ H^p ∩ H²` and `⟨f,φ⟩ = 0`, take `g = φ + f`: `‖φ‖₂² ≤ ‖φ‖₂²‖φ+f‖_p/‖φ‖_p`.

**Corollary 2.3.** ⇒: `memHardy_two`, `dualNorm_lt_top`, and `‖P_φf‖_p = |⟨f,φ⟩|‖φ‖_p/‖φ‖₂² ≤ ‖f‖_p` by (b). ⇐: if `⟨f,φ⟩ = 0`, `f ∈ H^p ∩ H²`, then `P_φ(φ+f) = φ`.

**`isHilbertPoint_two_iff`:** by (a), since `|φ|^0 φ = φ`. **`isHilbertPoint_top_of_eventually`:** let `f ∈ H^∞`, `⟨f,φ⟩ = 0`; then `‖φ‖_n ≤ ‖φ+f‖_n` for large `n`; use `tendsto_eLpNorm_atTop`. **Corollary 2.5.** `p < ∞`: `|φ|^{p-2}φ = |C|^{p-2}φ` a.e., use (a). `p = ∞`: the limit.

## `Hyperplane`
`T` is the direction of the hyperplane. Let `L(f) = ⟨f,ψ⟩`, a linear functional on `hardySubmodule ι p`. `L(φ) = ‖φ‖_p^p ≠ 0`, so `ker L` is a coatom; it is closed by Hölder, and supporting by Lemma 2.1. If `T` is supporting, Lemma 2.1 with `Y = T` gives `T ≤ ker L ≠ ⊤`, so `T = ker L`.
**Corollary 2.4.** `f ∈ T_p ⇔ ⟨f,ψ⟩ = 0`, `f ∈ T_2 ⇔ ⟨f,φ⟩ = 0`. ⇒: `isOrthogonal_iff` and `isOrthogonal_iff_pairing`. ⇐: if `f ∈ H^p ∩ H²` and `⟨f,φ⟩ = 0`, then `f ∈ T_2`, so `f ∈ T_p` and `‖φ‖_p ≤ ‖φ+f‖_p`.

## `OneVariable` (Theorem 1.1)
Every `α : Fin 1 →₀ ℤ` is in `cone` or `-α` is. Sufficiency is Corollary 2.5 (being a Hilbert point is stable under equality a.e.). For necessity one shows that `|φ|` is constant a.e.

**Necessity, `p < ∞`.** `Pψ = lφ`, `φ ∈ H²`. For `α ∈ ℕ₀`, `φz^α ∈ H^p ∩ H²`, and `pairing_eq` gives `⟨φz^α,ψ⟩ = l⟨φz^α,φ⟩`, that is, `|φ|^p` and `l|φ|²` have the same Fourier coefficient at `-α`. Both functions are real, so they have the same coefficients everywhere. Hence `|φ|^p = l|φ|²` a.e., and `|φ| = l^{1/(p-2)}` a.e. as `φ ≠ 0` a.e.

**Necessity, `p = ∞`.** The paper perturbs the outer factor of `φ = IE`: `f_η = IE^{1+η} = φE^η`. Here `φ` is multiplied by `exp(ηh)` with `Re h` bounded, a truncation of `-log|E|`, so that no factorization is needed (NOTEBOOK).

*`H^∞` is closed under bounded a.e. limits* (dominated convergence on the coefficients). Hence it is closed under products (`g_N → g` a.e. along a subsequence, `mul_trigPoly`) and contains the exponentials of analytic polynomials (partial sums of the series).

*`exists_memHardy_exp`.* Let `v` be real, `|v| ≤ K`, and `V = v`. Let `χ = PV ∈ H²` and `h₀ = 2χ - V̂(0)`. Then `h₀ + conj h₀` has coefficients `2V̂` (`V̂(-α) = conj V̂(α)`), so `Re h₀ = v` a.e. The function `h = v + i Im h₀` equals `h₀` a.e. and `Re h = v` everywhere. So `|Re∫h(ζz)dν(ζ)| ≤ K` for every `z` and every probability `ν` (also if the integral diverges). Let `ν_N` and `h_N = ν_N * h` be as in `exists_average_tendsto`: analytic polynomials with `|Re h_N| ≤ K`, and `h_N → h` in `L²`, hence a.e. for a subsequence. So `exp(ηh)` is a bounded a.e. limit of the functions `exp(ηh_N) ∈ H^∞`.

*The argument.* `M = ‖φ‖_∞ > 0`. Let `v = max 0 (min 1 (log(M/|φ|)))`, and let `h` be as above. For `0 < η ≤ 1`, `f_η = φ exp(ηh) ∈ H^∞` and `|f_η| = |φ|e^{ηv} ≤ M`. The contraction of Corollary 2.3 gives `|⟨f_η,φ⟩|/‖φ‖₂² · M = ‖P_φ f_η‖_∞ ≤ ‖f_η‖_∞ ≤ M`, so `Re⟨f_η,φ⟩ ≤ ‖φ‖₂²`, that is, `Re∫|φ|²(e^{ηh}-1)/η ≤ 0`. Let `η = 1/(n+1) → 0`. By dominated convergence (`|e^w-1| ≤ e|w|` if `Re w ≤ 1`), `∫|φ|²v ≤ 0`. So `v = 0` a.e., and `|φ| = M` a.e.
