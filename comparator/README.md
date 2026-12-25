# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `HilbertPointsSolution` exactly as in `HilbertPointsChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and
`Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../HilbertPointsChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from `HilbertPoints/Defs.lean`) and the 67 statements with `sorry`. Generated. |
| `../HilbertPointsSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build HilbertPointsChallenge HilbertPointsSolution
scripts/check_constants.sh
scripts/run_comparator.sh
```

The third command is a quick comparison of the constants of the two files. The last one runs all the theorems together (12 GB of memory, 4 to 8 minutes). `scripts/KernelProfile.lean` finds the proofs that are expensive for the kernel.
`lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has symbolic links to directories outside the project.

**What is not in the list.** The lemmas that prepare these theorems: Fourier analysis on the torus (`Torus/`), pairings and the Riesz projection, integrals over the disc, derivatives of the norm, the central limit theorem for Steinhaus variables. They are checked by Lean with the rest of the project.
