# Implementation notes: `EvenPowers`, `LinearFormula`

All statements of both modules are proved as written. No mistake of the paper was found beyond the
one already in `C_linear.md` (the integral `I_j` of a zero coefficient may diverge for `p = 1`).

Small deviations from the written proof:

* `isRieszProj_of_homogeneous` uses `example_2_2` with `m = 1` (projection on `∑ α_i = 1`); no
  rotation has to be chosen.
* `eq_3_7`: instead of a sequence `Q_k`, an `ε`-bound with one polynomial for each `ε`
  (`exists_polynomial_near_of_continuousOn` and the mean value inequality). `f`, `f'` are first
  replaced by `f ∘ projIcc`, `f' ∘ projIcc`, continuous on `ℝ`.
* `rieszCoeff_eq_zero`: rotation of `z_j` by `-1`.
* `integral_norm_lin_sq`: direct orthogonality, not the case `n = 1` of the multinomial formula.
* `rieszCoeff_eq`: `δ_n = 1/(n+1)`. The bound `D f(x) ≤ x^s` (`s < 0`) is used for `x > 0` only
  (`0 ^ s = 0` in Lean); `linAt c j r z ≠ 0` a.e. on `(0,1] × 𝕋^d` comes first.

Lemmas useful for a common library (private here):

* `(β j + 1) * multinomial (β + e_j) = (n + 1) * multinomial β` for `∑ β = n`
  (`multinomial_add_single`).
* Orthogonality of monomials gives the Fourier coefficients of `φ^m conj(φ)^n`.
* `multinomial s α ≤ (∑ α)!`.
