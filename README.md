# PairLab

Lean 4 formalization of **32 ≤ K<sub>one</sub> ≤ 105** for single-phase inverse crystallization in three dimensions.

[Human and AI contributions](#human-and-ai-contributions) · [Verification](#reproduce-the-checks) · [Apache-2.0](LICENSE)

`K_one` is the least uniform bound on the number of distinct particles in any one interaction term. Each target crystal may use its own potentials. The target must minimize energy per particle among **all** nonempty, locally finite, full-rank periodic point sets, with equality exactly for its congruent copies. Reflections are allowed.

## Human and AI contributions

**Human research direction.** The human initiator chose the crystallography problem and asked whether a single target crystal can always be selected with an interaction order independent of its primitive cell size. They directed the investigation, requested adversarial reviews and literature checks, and called for a Lean formalization. They also chose the project name and license.

**AI discovery and proof development.** AI systems, including OpenAI Codex and its GPT subagents, found the numerical bounds of 32 and 105, constructed the lower-bound example, and developed the upper-bound argument. They explored alternatives, challenged intermediate claims and compared the results with prior work. The [references](REFERENCES.md) identify related ideas and constructions.

**Implementation and verification.** Codex and its subagents wrote the Lean proofs and verification scripts, resolved build errors and ran the checks. Lean checked the formal statements and proofs. Mathematical interpretation, priority and independent peer review are separate questions.

## Check the statements

| Declaration | What it establishes |
| --- | --- |
| [`PairLab.OrderInterval.bounds`](PairLab/OrderInterval.lean) | Both bounds for the same definition of `K_one`. |
| [`PairLab.One.least`](PairLab/One.lean) | Minimality and the quantifiers over targets, potentials and competitors. |
| [`PairLab.Direct.single_phase_105`](PairLab/Direct.lean) | The expanded upper bound. Its statement uses only Lean and Mathlib objects. |
| [`PairLab.OrderInterval.obstruction`](PairLab/OrderInterval.lean) | A fixed target that cannot be selected uniquely by interactions of order at most 31. |
| [`PairLab.UpperBound.single_phase_105`](PairLab/UpperBound.lean) | The constructed family, including invariance under a change of cell. |

The kernels are smooth, bounded, finite-range, invariant under particle permutations and Euclidean motions, and stable with a linear lower bound on total energy. Each nonzero unordered cluster is counted once per translation orbit. Distinct periodic images are distinct particles. The interaction range can depend on the target.

The reductions in [Result](PairLab/Result.lean) and [Verified](PairLab/Verified.lean) take intermediate hypotheses. [Ground.construct](PairLab/Ground.lean) and [UpperBound.single_phase_105](PairLab/UpperBound.lean) supply the required data starting from a crystal.

The exact value of `K_one` remains open in this formalization. The result is an existence theorem. It makes no claim about assembly dynamics or the cost of evaluating a potential.

## Reproduce the checks

Use Git, [Elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run the commands at the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1. Keep [the Lake manifest](lake-manifest.json) in place to use the recorded dependency revisions.

```sh
lean --version
lake exe cache get PairLab
python3 scripts/verify.py
```

The first setup needs network access for missing tools and dependencies. The cache step is optional. Without it, Lake can build missing libraries locally. The Python script uses the standard library. It checks the source inventory, runs the build, prints the main results, checks the axiom reports and replays the project modules with `leanchecker`.

Expected totals for this version are **171 proof modules**, **1,938 public declarations** listed in [the audit](verification/Audit.lean) and **172 replayed modules** including the library root. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay covers this project. Lean and the pinned external dependencies are part of the trusted environment.

For direct inspection without Python, run these commands separately.

```sh
lake build PairLab
lake env lean verification/Results.lean
lake env lean verification/Audit.lean
lake env leanchecker -v PairLab
```

To check only the inventory without invoking Lean, run `python3 scripts/verify.py --source-only`. This is a text check. It does not establish the theorems.

## License

The PairLab Lean sources, verification tools and repository documentation are licensed under the [Apache License, Version 2.0](LICENSE) (SPDX identifier `Apache-2.0`). Third-party dependencies and referenced works retain their own licenses.
