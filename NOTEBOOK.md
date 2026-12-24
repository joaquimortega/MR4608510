# Notebook: corrections, clarifications and simplifications (MR4608510)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, *Hilbert points in Hardy spaces*, Algebra i Analiz 34:3 (2022), 131–158; St. Petersburg Math. J. 34 (2023), 405–425. Page numbers are those of Algebra i Analiz (the offprint). **All the theorems of the paper are true. Conjecture 3.1 is false** (item 3). Three steps need an additional argument (part A); the rest are misprints and clarifications.

## A. The conjecture, and steps that need an argument
1. **p. 137, Theorem 2.2 (a), necessity, `1 ≤ p < 2`.** After `⟨g,ψ⟩ = 0` for all `g ∈ Y`, `ψ = P(|φ|^{p-2}φ)`, the paper decomposes `f = ⟨f,ψ⟩ψ/‖ψ‖² + h` and uses that `⟨h,ψ⟩ = 0` gives `h ∈ Y`. What has been shown is only `Y ⊆ ker⟨·,ψ⟩`, not the converse. (For `p > 2` the roles of `φ` and `ψ` are reversed and the step is correct.)
 *Repair, the same for all `p`:* on the analytic polynomials, `ker⟨·,φ⟩ ⊆ ker⟨·,ψ⟩` implies that `⟨·,ψ⟩ = a⟨·,φ⟩` for a constant `a`, that is `ψ = āφ`; then `φ ∈ H²` and `‖φ‖_p^p = ⟨φ,ψ⟩ = a‖φ‖₂²` give `a > 0`.
2. **p. 143, Lemma 3.1, strict inequality.** The subharmonicity of `|z+c|^{p-2}` and (3.9) alone only give `≤` for the integrals over the circles. The strict inequality is true, but it needs the strict mean value inequality for `|z+c|^{p-2}`. In Lean it is used only for `w` near `-b/a`, where the left side is `|c|^{p-2}`; by continuity this is enough after the integration over the disc.
3. **p. 145, Conjecture 3.1 (repeated on p. 134) is false.** For `p < 2` close to `2` there is `0 < b < 1` such that `z_1+z_2+bz_3` is a Hilbert point in `H^p(𝕋³)` (`not_conjecture31`, module `Counterexample`; proof in `blueprint/F_counterexample.md`). *Idea:* let `I_j` be the integrals of Theorem 1.2; `I_1 = I_2`. As `b → 0`, `I_3/I_1 → p²/(4(p-1)) > 1`. For fixed `b` and `p → 2`, Jensen's formula and (3.9) give `I_3 < I_1`. So `I_1 = I_2 = I_3` for some `b`.
 Numerically (not proved) the same happens for `p = 1, 1.2, 1.5, 1.9`, with `b ≈ 0.7877, 0.6521, 0.4355, 0.1028`. The conjecture is true for `d = 2`. No theorem of the paper uses it. *Consequences:* "a positive answer to Question 4.1 would lead to a proof of Conjecture 3.1" (p. 150) must be deleted; the question remains open, and a positive answer gives the conclusion for Hilbert points with only one largest coefficient (`eq_zero_of_question41`). The iterates from `(z_1+z_2+bz_3)/norm` with small `b > 0` do not converge to `(z_1+z_2)/√2`.
4. **p. 133, Theorem 1.2 with `p = 1` and a coefficient `c_j = 0`.** The integral of the term `j` can be infinite: `c = (1,1,0)`, `∫|z_1+z_2|^{-1} = ∞`. The term must be read as `0`, because `|φ|^{p-2}φ` does not depend on `z_j`. For `c_j ≠ 0` the integral converges for every `p > 0`.

## B. Misprints and clarifications
5. p. 137–138, proof of Theorem 2.2 (b): `H²(𝕋²)` → `H²(𝕋^d)` in (2.2) and after it; after "By (2.1) we then get" the norm of `φ` in `H²` must be squared; in Corollary 2.3 the projection `P_φ f = ⟨f,φ⟩φ/‖φ‖²` needs the square of the norm; `H^p(𝕋)` → `H^p(𝕋^d)`.
6. p. 136–138: for `p < 2` the pairing `⟨f,φ⟩` of `f, φ ∈ H^p` is not defined by an integral. "`⟨f,φ⟩ = 0`" must be read as in (1.1): `f` is a limit in `H^p` of analytic polynomials orthogonal to `φ`. (2.1) is a supremum over the polynomials; when the pairing exists on `H^p` it is the same (`dualNorm_eq_iSup_memHardy`). For `p > 2` the Riesz projection in (1.3) is applied to a function of `L^q`, `q < 2`; it is defined by the Fourier coefficients.
7. p. 142, end of the proof of Theorem 1.2: "`n = p-2`" → `n = p/2-1`.
8. p. 144, Theorem 1.4 for `p < ∞`: in `c = ∑_{j=2}^d c_jz_j` the sum is from `j = 3`.
9. p. 145, Lemma 3.3: the measure is `m_2`, not `m_d`.
10. p. 147, Lemma 4.1: the radii are `x-1 < r < x+1`, not `r ≤ 1`; the area is normalized (`A(𝔻) = 1`) in the statement and not in the formulas for `A_1`, `A_2`. This does not change the comparison.
11. Theorems 1.3 and 6.1 (p. 133, 152): `φ` must not be identically `0`, because `0` is not a Hilbert point.
12. p. 151, proof of Lemma 1.5: "Fix `2 < p < ∞`"; the lemma is stated, true and proved in Lean for `1 ≤ p < ∞`. For `p < 2` one needs that `|φ|^p` is differentiable in the coefficients where `φ ≠ 0`, that is a.e., and a Lipschitz bound.
13. p. 152, Lemma 5.1: `Φ` is the norm on `𝕋^{d+1}`. In the display for Khinchin's inequality "`c_1z_1+⋯+z_dz_d`" → `c_dz_d`.
14. p. 153–154, Theorem 6.1: in the last line of `|φ|²` the coefficient is `c_4`, not `c_1c_2c_3`; in the formula for `P(|φ|²φ)`, `c_jz_j` → `c_jz_j³`.
15. p. 154–155, Theorem 6.2 for `p = ∞`: the substitution must be `ζ_1 := z̄_1³z_2³`, not `z̄_1z_2` (`φ/z_1³ = 1+ζ_1+ζ_2` and `z_3³/z_1³ = ζ̄_1ζ_2³`). In the second case "or" → "and". The norm of the function in the variables `ζ` is that of `L^∞`: that function is not analytic.
16. p. 134, on the iterates for `p < 2`: "converge to a unimodular multiple of `z_j`" is not true for all `φ_0`: there are fixed points with several nonzero coefficients (Theorem 1.3 and item 3). It is Question 4.1, for one largest coefficient.
17. p. 150, before Question 4.1: "to extend Theorem 1.2 to the range `1 ≤ p < 2`" → Theorem 1.4 (Theorem 1.2 holds for all `1 ≤ p < ∞`).
18. p. 157, (6.7): the exponent of `\overline{ζ_1ζ_2}` is `n-1`, not `n`, and the monomials are `ζ_1^{n-j}ζ_2^{j-n+1}` (as printed, their degree is `-1`; the letters are `ζ`, not `z`). After it, "we obtain (6.8) for `1 ≤ p < ∞`" → (6.6).
19. p. 139, proof of Theorem 1.1: "`H^p(𝕋^d)`" → `H^p(𝕋)`. p. 139, proof of Corollary 2.4: in the second inclusion `f` is in `T_p ∩ H²(𝕋^d)`.
20. p. 147, proof of Lemma 4.1, first two displays: the right-hand sides are interchanged. The rotation `w ↦ wz` changes `|xz+w+c|` into `|(x+w)z+c|`, so the first integral is that of `Φ(|x+w|,z,c)` and the second that of `Φ(|1+xw|,z,c)`. What is proved after it is the right comparison.
21. p. 142: "By Fubini's theorem, we may let `δ → 0⁺`" is dominated convergence, with the convergence of the integrals `I_j` for `p < 2`. (3.3) is used only for even `p`: for `p = 1`, `c = (1,1)`, `A = ∞`.
22. p. 138, before Corollary 2.4: `T_p` is well defined because the norm is smooth (`H^p`, `1 < p < ∞`, is uniformly smooth), not because of the uniform convexity. In Corollary 2.4 `φ` must be nontrivial; the corollary is also true for `p = 1`, and it is proved in Lean for `1 ≤ p < ∞`.
23. p. 138, after Corollary 2.3: "the projection from `H^p` to `span{φ}`": for `p = ∞` a contractive projection on a line is not unique (`f ↦ f(0)` and `f ↦ f(1/2)` for `φ = 1`). Read "a contractive projection … coincides with".
24. p. 149, proof of Theorem 4.2: "the largest coefficient of the iterates will again be a strictly decreasing sequence" needs `c_j^{(∞)} ≠ 0` for all `j` (`(1,1,0)/√2` is a fixed point with largest coefficient `> 3^{-1/2}`). It holds because the ratios `c_1^{(n)}/c_j^{(n)}` do not increase.
25. p. 149, remark: Theorem 4.2 gives Theorems 1.3 and 1.4 only for `2 < p < ∞`.
26. p. 153, the limit in Theorem 5.2: the central limit theorem gives convergence in law; for the norms one also needs that the moments are bounded (`E|S|^{2m} ≤ m!`).
27. p. 154: `H^p(𝕋^d)` → `H^p(𝕋³)` after Theorem 6.1 and after Theorem 6.2. p. 156: "for any noninteger `p > 4`" → for every real `p > 4`.

## C. Simplifications
1. **(3.6).** `|φ|^{2n}φ = φ^{n+1} conj(φ)^n` and the multinomial theorem give the coefficient of `z_j` directly, without `A`, `B_{j,k}` and the reduction to `c_j > 0`. (The same computation is used in the paper for (6.3).)
2. **Theorem 1.1, `p = ∞`.** The paper factors `φ = IE` and perturbs the outer factor. It is enough to multiply `φ` by `exp(ηh)`, `h` analytic with `Re h = min(1, log(‖φ‖_∞/|φ|))`; the factorization theorem is not needed. There is a second reason: the derivative at `η = 0` under the integral sign (p. 140) needs an argument, because `|E|² arg E` need not be integrable (`arg E` is only in weak `L¹`). With the bounded function `Re h`, `h ∈ L²` and dominated convergence is enough. This is the proof in Lean.
3. **Lemma 4.1.** With `α`, `β` the half angles of the two arcs, the inequality is `xβ ≤ α`, `1 < x`. It also follows from the law of sines, `sin α = x sin β`, and the monotonicity of `sin t/t` (`β ≤ α`, because `α+β = θ` and `tan β = sin θ/(x+cos θ) ≤ tan(θ/2)`), without derivatives in `x`.
4. **Theorem 4.2.** The quotients `|c_j|/max|c_k|` increase in each step, so the sequence converges; it is not necessary to take subsequences.
5. **Theorem 5.2, the limit.** Rotation invariance gives `E|Re S|^p = κ_pE|S|^p`, so the real central limit theorem is enough.
6. **Lemma 1.5.** The derivative of `𝒦_p^p` and Theorem 2.2 (a) give the lemma directly for all `1 ≤ p < ∞`, without Lemma 3.2.
7. **(6.6).** Integration by parts gives `(p/2+k)b_{k+1} = (p/2-k)b_k` for the coefficients. The analytic continuation of the paper would need Stirling's formula in a half-plane.
