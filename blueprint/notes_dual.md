# Implementation notes: `Basic`, `Duality`, `Hyperplane` (worktree dual)

All declarations of the three files are proved; no statement changed, none found false.

## Deviations from the written proof (technical)
- Lemma 2.1 and Theorem 2.2 (a): `shapiro` is applied once, to the multiples of one function
  (`forall_le_add_smul_iff`). Lemma 2.1 for `Y` follows function by function, and in (a)⇒ the
  space of polynomials orthogonal to `φ` need not be built.
- `dualNorm_eq_iSup_memHardy`, `p = ∞`: instead of approximating `φ` by a trigonometric
  polynomial `Q`, the polynomials `g_N → g` converge a.e. along a subsequence, and one uses
  dominated convergence with the bound `‖g‖_∞ |φ|`.
- Theorem 2.2 (b) and Corollary 2.3: both sufficiency proofs go through
  `isHilbertPoint_of_forall_memHardy_two` (public, in `Duality`: it is enough to have (1.1) for
  `f ∈ H^p ∩ H²`), which treats `p ≥ 2` and `p < 2` together.
- `isOrthogonal_iff`, `p < 2`: the fixed polynomial `g₀` is the `d` with `⟨d, φ⟩ = 1`.
- `Hyperplane`: one private lemma `exists_hyperplane` (kernel of `f ↦ ⟨f, |φ|^{p-2}φ⟩`) gives
  both the existence/uniqueness theorem and Corollary 2.4.

## Mistakes of the paper
None beyond NOTEBOOK 1 (proof of Theorem 2.2 (a) for `p < 2`), already recorded in
`B_duality.md`; the proof here is the one of that document.

## Lemmas useful for a common library
- `tendsto_eLpNorm_atTop`: `‖f‖_n → ‖f‖_∞` on a probability space, with no measurability hypothesis.
- `tendsto_pairing`: continuity of `∫ f conj g` in `f ∈ L^p`, `g ∈ L^q`.
