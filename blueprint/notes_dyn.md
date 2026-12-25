# Implementation notes: `Dynamics`

All statements of `HilbertPoints/Dynamics.lean` are proved. `Critical` is imported (non-public).

## Deviations from the written proof
* One private lemma `tendsto_of_ratio` (the ratios `‖c_j^{(n)}‖ / ‖c_{j₀}^{(n)}‖` converge ⇒ the
  iterates converge to a normalized Hilbert point) serves both `tendsto_iterate_step` (`p > 2`) and
  the two-variable theorems (`1 ≤ p < 2`).
* The two variables are exchanged at the level of `radialMean` (`radialMean_comp_equiv`), so the
  left and right limit theorems are two instances of one lemma. The case `b = 0` needs no separate
  argument.
* `eq_zero_of_question41`: "normalize it" needs the homogeneity
  `radialMean q (t • c) j = t ^ q * radialMean q c j` for `t ≥ 0`; `radialMean_congr` only covers
  equal moduli (private `radialMean_const_mul`).
* (i)–(iv) are one-step lemmas followed by induction; (iii), (iv) do not need the nonvanishing of
  the iterates.

## NOTEBOOK
No new mistake of the paper (those of the section document stand).

## General lemmas for a common library
* `radialMean q (t • c) j = t ^ q * radialMean q c j` (`t ≥ 0`); belongs to `DiscMeans`.
* `‖rieszCoeff p c j‖ = p / 2 * ‖c j‖ * radialMean (p - 2) c j` (`p ≥ 1`); to `LinearFormula`.
* `c ≠ 0 → 0 < norm2 (rieszCoeff p c)` (`p ≥ 1`).

## Import graph
* New (non-public) edge `Critical → Dynamics`; the graph in the README should be updated.
