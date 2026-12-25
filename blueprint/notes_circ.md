# Notes of the implementer "circ" (`Circles`)

## `mul_arg_le_arg`
Now the argument of the paper, as written in `C_linear.md`: `F(1) = 0`, `F' ≥ 0` on `(1, ∞)`,
`arg(x+e^{iθ}) = arctan(sin θ/(x+cos θ)) ≤ sin θ/(x+cos θ)`. It replaces the earlier proof by the
law of sines and concavity of the sine. The sentence in `C_linear.md` about a simplification
without derivatives no longer describes the Lean proof.

## Rest of Lemma 4.1: differences with the paper (not changed)
- The paper fixes `z`; Lean first integrates over `z` (`M(R)`) and compares for this radial function.
- No `A₁`, `A₂`, `ℓ₁`, `ℓ₂` or derivatives of areas: after `u = x+w` and `u = 1+xw`, polar
  coordinates give an integral in `r` of arc measures, compared for each `r`.
- Arcs: only the two inclusions (by cosines) in `(-arg, arg)`, not the exact arc lengths.
- Strictness: from `{|1+xw| < x-1}` (positive area, `M > 0`, finite integrals). The paper does not
  discuss strictness.

## NOTEBOOK (slips of the paper, proof of Lemma 4.1)
- The left sides of the two first displays are interchanged: `∫∫|xz+w+c|^{p-2}` equals
  `∫∫Φ(|x+w|)`, and `∫∫|z+xw+c|^{p-2}` equals `∫∫Φ(|1+xw|)`.
- "`A₂'(r) ≤ x A₁'(r)` for `x-1 ≤ r ≤ 1`" should read `x-1 < r < x+1`.
- `A` is normalized by `A(𝔻) = 1`, but the formulas for `A₁`, `A₂`, `A₁'`, `A₂'` are those of the
  unnormalized measure (all miss the factor `1/π`; harmless).
