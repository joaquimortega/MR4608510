# Guide for the quality pass
You did not write these proofs. Work only on your files, in your worktree and branch. `Defs.lean` and the statements of the tag `scaffold-reviewed` are frozen (`python3 scripts/check_statements.py scaffold-reviewed .`). The rules of `GUIDE_impl.md` hold (no `sorry`, no suppression, memory-capped builds; check warnings with the module build, not with `--file`).

* **Q1 Library duplicates.** For every helper search Mathlib, `.lake/packages/TauCeti` (compiled modules only) and AnalysisToolkit (`/data/lean/papers-lean/toolkit-releases/v0.4.0/INDEX.md`); replace the helper by the library lemma.
* **Q2 Project duplicates.** One public lemma, with a docstring, in the lowest module that makes sense; delete the copies. No name declared twice in the project. Every declaration that is not in the tag is used.
* **Q3 Hypotheses and imports.** Remove unused hypotheses of helpers and imports that are not needed.
* **Q4 Proofs.** Split or shorten declarations of more than 60 lines; remove detours. The mathematical argument stays that of the document.
* **Q5 Names and docstrings.** Mathlib naming (`eNorm`, not `enorm`, in new names; `lemma` or `theorem` uniformly in a file); a docstring for every declaration, private ones included, that says what it states. No reference to agents, tasks or the state of the work. Provenance lines for copied code stay.
* **Q6 Blueprint.** The proof documents agree with the final proofs; integrate the "Implementation notes" in the text.

At the end: module builds without warnings, `#lint in HilbertPoints` without errors, everything committed. Final report: a list for each of Q1–Q6 of what changed and what was left and why; it goes to `QUALITY_PASS.md`.
