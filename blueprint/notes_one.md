# Notes of implementer "one": `OneVariable`, `FourMonomials`

## Deviations from the written proof
* `theorem_6_1` / `isRieszProj_fourMonomials`: the 64 triples are not expanded. With `a_k = c_k m_k`
  one has the pointwise identity `|φ|²φ − χ = ∑_k (φ − a_k)² conj a_k` (`χ` the claimed projection),
  so only the triples with `i, j ≠ k` occur, and their frequencies are all outside the cone.
* `p = ∞` in Theorem 1.1: the inequality `Re⟨f_η, φ⟩ ≤ ‖φ‖₂²` comes from the contraction of
  Corollary 2.3 (equivalent to 2.2 (b), without the division in `ℝ≥0∞`). `v` is
  `max 0 (min 1 (log (M / ‖φ‖)))`, defined everywhere. The limit is along `η = 1/(n+1)`.

## Lemmas useful for a common library (all private in `OneVariable` now)
* `one_ae_norm_le`: `f ∈ L^∞ ⇒ ‖f z‖ ≤ (eLpNorm f ∞ μ).toReal` a.e.
* `one_memHardy_top_of_tendsto`: a uniformly bounded a.e. limit of `H^∞` functions is in `H^∞`.
* `one_memHardy_top_mul`: `H^∞` is closed under products.
* `one_memHardy_exp_trigPoly`: `exp (a P) ∈ H^∞` for an analytic polynomial `P`.
* `one_coeff_conj`: `coeff (conj f) α = conj (coeff f (-α))`.
* `one_norm_exp_sub_one`: `‖e^w − 1‖ ≤ e ‖w‖` if `Re w ≤ 1`.
* `one_memHardy_exp`: `h ∈ H²` with `|Re h| ≤ K` implies `exp (η h) ∈ H^∞` for real `η`.
All of these except `one_norm_exp_sub_one` (a fact on `ℂ`) are stated for `Fin 1`, but their proofs
use nothing about the dimension, so they hold on every torus.
