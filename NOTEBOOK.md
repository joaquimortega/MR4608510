# Notebook: corrections, clarifications and simplifications (MR4608510)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, *Hilbert points in Hardy spaces*, Algebra i Analiz 34:3 (2022), 131–158; St. Petersburg Math. J. 34 (2023), 405–425. Page numbers are those of Algebra i Analiz (the offprint). **All the theorems of the paper are true.** Four steps need an additional argument (part A); the rest are misprints and clarifications.

## A. Steps that need an argument
1. **p. 137, Theorem 2.2 (a), necessity.** After `⟨g, |φ|^{p-2}φ⟩ = 0` for all `g ∈ Y`, the paper decomposes `f = ⟨f,ψ⟩ψ/‖ψ‖² + h`, `ψ = |φ|^{p-2}φ`, and uses that `⟨h,ψ⟩ = 0` gives `h ∈ Y`. What has been shown is only `Y ⊆ ker⟨·,ψ⟩`, not the converse.
 *Repair:* on the analytic polynomials, `ker⟨·,φ⟩ ⊆ ker⟨·,ψ⟩` implies that `⟨·,ψ⟩ = a⟨·,φ⟩` for a constant `a`, that is `Pψ = āφ`; then `φ ∈ H²` and `‖φ‖_p^p = ⟨φ,ψ⟩ = a‖φ‖₂²` give `a > 0`.
2. **p. 143, Lemma 3.1, strict inequality.** The subharmonicity of `|z+c|^{p-2}` and (3.9) only give `≤` for the integrals over the circles. It is strict for `w` near `-b/a`, where the left side is `|c|^{p-2}` and the strict mean value inequality holds; by continuity the integrals over the disc are different.
3. **p. 150, Question 4.1 and Conjecture 3.1.** "A positive answer to Question 4.1 would yield" the conjecture: the question is only about points with one largest coefficient (`c_1 > c_j`). For a Hilbert point such as `a(z_1+z_2)+bz_3`, `a > b > 0`, it gives nothing. A stronger question, where the limit is `m^{-1/2}∑_{j∈M}z_j` and `M` is the set of the `m` largest coefficients, does imply the conjecture (`conjecture31_of_strongQuestion41`; for the original question, `eq_zero_of_question41`).
4. **p. 133, Theorem 1.2 with `p = 1` and a coefficient `c_j = 0`.** The integral of the term `j` can be infinite: `c = (1,1,0)`, `∫|z_1+z_2|^{-1} = ∞`. The term must be read as `0`, because `|φ|^{p-2}φ` does not depend on `z_j`. For `c_j ≠ 0` the integral converges for every `p > 0`.

## B. Misprints and clarifications
5. p. 137–138, proof of Theorem 2.2 (b): `H²(𝕋²)` → `H²(𝕋^d)` in (2.2) and after it; after "By (2.1) we then get" the norm of `φ` in `H²` must be squared; in Corollary 2.3 the projection `P_φ f = ⟨f,φ⟩φ/‖φ‖²` needs the square of the norm; `H^p(𝕋)` → `H^p(𝕋^d)`.
6. p. 136–138: for `p < 2` the pairing `⟨f,φ⟩` of `f, φ ∈ H^p` is not defined by an integral. "`⟨f,φ⟩ = 0`" must be read as in (1.1): `f` is a limit in `H^p` of analytic polynomials orthogonal to `φ`. (2.1) is a supremum over the polynomials; when the pairing exists on `H^p` it is the same (`dualNorm_eq_iSup_memHardy`).
7. p. 142, end of the proof of Theorem 1.2: "`n = p-2`" → `n = p/2-1`.
8. p. 144, Theorem 1.4 for `p < ∞`: in `c = ∑_{j=2}^d c_jz_j` the sum is from `j = 3`.
9. p. 145, Lemma 3.3: the measure is `m_2`, not `m_d`.
10. p. 147, Lemma 4.1: the radii are `x-1 < r < x+1`, not `r ≤ 1`; the area is normalized (`A(𝔻) = 1`) in the statement and not in the formulas for `A_1`, `A_2`. This does not change the comparison.
11. Theorems 1.3 and 6.1 (p. 133, 152): `φ` must not be identically `0`, because `0` is not a Hilbert point.
12. p. 151, proof of Lemma 1.5: "Fix `2 < p < ∞`"; the lemma is stated, true and proved in Lean for `1 ≤ p < ∞`. For `p < 2` one needs that `|φ|^p` is differentiable in the coefficients where `φ ≠ 0`, that is a.e., and a Lipschitz bound.
13. p. 152, Lemma 5.1: `Φ` is the norm on `𝕋^{d+1}`. In the display for Khinchin's inequality "`c_1z_1+⋯+z_dz_d`" → `c_dz_d`.
14. p. 153–154, Theorem 6.1: in the last line of `|φ|²` the coefficient is `c_4`, not `c_1c_2c_3`; in the formula for `P(|φ|²φ)`, `c_jz_j` → `c_jz_j³`.
15. p. 154–155, Theorem 6.2 for `p = ∞`: the substitution must be `ζ_1 := z̄_1³z_2³`, not `z̄_1z_2` (`φ/z_1³ = 1+ζ_1+ζ_2` and `z_3³/z_1³ = ζ̄_1ζ_2³`). In the second case "or" → "and". The norm of the function in the variables `ζ` is that of `L^∞`: that function is not analytic.
16. p. 134, on the iterates: "converge to a unimodular multiple of `z_j`" fails when the largest coefficient is attained more than once (Theorem 1.3 gives fixed points). See 3.
17. p. 150, before Question 4.1: "to extend Theorem 1.2 to the range `1 ≤ p < 2`" → Theorem 1.4 (Theorem 1.2 holds for all `1 ≤ p < ∞`).
18. p. 157, (6.7): the exponent of `\overline{ζ_1ζ_2}` is `n-1`, not `n`, and the monomials are `ζ_1^{n-j}ζ_2^{j-n+1}` (as printed, their degree is `-1`; the letters are `ζ`, not `z`). After it, "we obtain (6.8) for `1 ≤ p < ∞`" → (6.6).
19. p. 139, proof of Theorem 1.1: "`H^p(𝕋^d)`" → `H^p(𝕋)`. p. 139, proof of Corollary 2.4: in the second inclusion `f` is in `T_p ∩ H²(𝕋^d)`.

## C. Simplifications
1. **(3.6).** `|φ|^{2n}φ = φ^{n+1} conj(φ)^n` and the multinomial theorem give the coefficient of `z_j` directly, without `A`, `B_{j,k}` and the reduction to `c_j > 0`. (The same computation is used in the paper for (6.3).)
2. **Theorem 1.1, `p = ∞`.** The paper factors `φ = IE` and perturbs the outer factor. It is enough to multiply `φ` by `exp(ηh)`, `h` analytic with `Re h = min(1, log(‖φ‖_∞/|φ|))`; the factorization theorem is not needed. This is the one proved in Lean.
3. **Lemma 4.1.** With `α`, `β` the half angles of the two arcs, the inequality is `xβ ≤ α`, `1 < x`. It also follows from the law of sines, `sin α = x sin β`, and the monotonicity of `sin t/t`, without derivatives in `x`.
4. **Theorem 4.2.** The quotients `|c_j|/max|c_k|` increase in each step, so the sequence converges; it is not necessary to take subsequences.
5. **Theorem 5.2, the limit.** Rotation invariance gives `E|Re S|^p = κ_pE|S|^p`, so the real central limit theorem is enough.
