# Blueprint: Hilbert points in Hardy spaces (MR4608510)

Source: `literature/2022AlgiAnal.pdf` (offprint of Algebra i Analiz 34:3 (2022), 131–158, authoritative; the MR entry is its English translation). The TeX is the source of the journal: same text, same numbering.

| Document | Lean modules (`HilbertPoints/`) | Part of the paper |
|---|---|---|
| `A_basics.md` | `Defs`, `Torus/*` (copied from MR4386412), `Basic` | notation, Riesz projection |
| `B_duality.md` | `Duality`, `Hyperplane`, `OneVariable` | Section 2: Lemma 2.1, Theorem 2.2, Corollaries 2.3–2.5, Theorem 1.1 |
| `C_linear.md` | `EvenPowers`, `DiscMeans`, `LinearFormula`, `Subharmonic`, `LinearHilbert`, `Circles` | Section 3: Theorems 1.2–1.4, Lemmas 3.1–3.3; Lemma 4.1 |
| `D_dynamics_khinchin.md` | `Dynamics`, `Critical`, `SteinhausLimit`, `Khinchin` | Sections 4 and 5: Theorem 4.2, Question 4.1, Lemmas 1.5, 5.1, Theorem 5.2 |
| `F_counterexample.md` | `Counterexample` | not in the paper: Conjecture 3.1 is false for `d = 3` |
| `E_examples.md` | `FourMonomials`, `HalfPlane`, `ExampleMoments`, `Example`, `Recursions` | Section 6: Theorems 6.1, 6.2, formulas (6.2)–(6.8) |

```
Defs → Torus/* → Basic → Duality → Hyperplane, OneVariable, FourMonomials
Basic → EvenPowers, DiscMeans → LinearFormula;  DiscMeans → Subharmonic, Circles, ExampleMoments
LinearFormula, Subharmonic, Duality → LinearHilbert → Critical;  LinearHilbert, Circles, Critical → Dynamics
EvenPowers, LinearFormula → SteinhausLimit;  Critical, SteinhausLimit → Khinchin
LinearFormula, Duality, HalfPlane, ExampleMoments → Example;  LinearFormula → Recursions;  LinearHilbert, Recursions → Counterexample
```

**Conventions.** The torus is `ι → Circle` (`ι = Fin d` in the paper; countable in Section 2, finite after it), frequencies are `ι →₀ ℤ`, functions are honest functions and equalities of classes are a.e. In Section 2 the exponent is `p : ℝ≥0∞`; from Section 3 on it is a real `p`,
and the space is `H^p` with `ENNReal.ofReal p`. `1`-homogeneous polynomials are given by their coefficients `c : ι → ℂ` (`lin c`), and the operator `𝒫_p` acts on the coefficients (`step`); `isRieszProj_lin` says that this is the operator of the paper.

**Quoted results proved here:** Lemma 2.1 (Shapiro), `f ≠ 0` a.e. for `f ∈ H^1` (instead of Rudin's `log|f| ∈ L^1`), (6.6) (Brevig), the limit in Theorem 5.2 (from the real central limit theorem of Mathlib), the uniqueness theorem in the half-plane. No result of the literature is a hypothesis.

**Not formalized** (mentioned and not used): (1.6) for `1 ≤ p < 2`, lower bound (Sawa; König–Kwapień), and `0 < p < 1` (König); Question 4.1 is open and only stated (Conjecture 3.1 is false, see `F_counterexample.md`: this is proved for `p < 2` close to `2`; for other `p`, for instance `p = 1`, there is only numerical evidence); the numerical evidence (Table 4.1, Figure 6.1); the remark on a computer assisted proof for `1 ≤ p < 4`; the last remarks of Section 6 on `𝕋⁴` and on the slices of Pascal's hexagonal pyramid;
the reformulation of Corollary 2.3 with projections of `H^p` on `span{φ}`; the remark that Theorem 1.3 also follows from [4, Lemma 5]; the formula (3.1) with the Szegő kernel and the remark on analytic continuation after the proof of Theorem 1.2; the remarks at the end of Section 4 (`𝒫_p` is not defined on the unit sphere of `H²(𝕋^d)` for `p > 2`; attracting and repelling fixed points); that (6.4) fails for `p = 4`; the lower bound in (1.6) for `p = ∞`; the last paragraph of the paper (unbounded Hilbert points, operator theory).
