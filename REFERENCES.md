# Selected mathematical references

These references identify background and related constructions. The Lean build uses the dependencies recorded in [lake-manifest.json](lake-manifest.json).

## Five-Spots

Plasma Lemon (project direction), [*Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups*](https://github.com/plasma-lemon/Five-Spots/blob/55e49aa2b44462f4c683631c03c79a4356e644e8/main.tex), v1.0, 29 December 2026. The [project credits](https://github.com/plasma-lemon/Five-Spots/blob/55e49aa2b44462f4c683631c03c79a4356e644e8/README.md#credit) attribute the proof, tests and text to ChatGPT.

- **Finite groups.** Five-Spots gives the sharp worst-case binary reconstruction order `2r + 2` over finite abelian groups of rank `r ≥ 1`, with orientation fixed. At `r = 3`, its [binary upper bound](https://github.com/plasma-lemon/Five-Spots/blob/55e49aa2b44462f4c683631c03c79a4356e644e8/FiveSpotsComplete.lean#L7745-L7750) implies the recovery direction of [`Directed.generated_by_three`](PairLab/Directed.lean#L158). Translating the first offset to zero leaves at most seven further offsets. Repetitions do not affect binary occupancy counts.
- **Real torus.** Combining that upper bound with PairLab's [finite compression](PairLab/Compression.lean#L199) and [transport of counts](PairLab/Directed.lean#L170) recovers [`Directed.torus_distinct`](PairLab/Directed.lean#L275). A separate local Lean check verified both implications against the linked revision. PairLab builds without Five-Spots.
- **Lower-bound constructions.** Both projects use parity constraints and average over an auxiliary coordinate to hide the signal from a single observation. PairLab's [binary subsystem](PairLab/Binary.lean#L86) combines with three further subsystems and axis reflections to give the [order-31 energy tie](PairLab/OrderInterval.lean#L56).
- **Scope.** The translation result alone does not supply PairLab's [degree-eight splitting on translation classes](PairLab/Classes.lean#L153) or the [single-phase interaction theorem](PairLab/Direct.lean#L15). The latter requires smooth, bounded, finite-range kernels and a unique minimum of energy per particle up to congruence.

A local PairLab snapshot dated 27 December 2026 contains the order-eight reconstruction proof. We compared the two projects on 30 December 2026, the date of the [aiXiv deposit](https://aixiv.online/abs/2612.12749). We make no claim of publication priority.

## Reconstruction and indistinguishability

- U. Grimm and M. Baake, [Homometric Point Sets and Inverse Problems](https://arxiv.org/abs/0808.0094). Autocorrelation and diffraction.
- W. R. Casper and B. Orozco, [Reconstructing Rational Functions on Finite Abelian Groups with Higher Autocorrelations](https://arxiv.org/abs/2503.21022). Reconstruction up to translation and the dependence on group rank.
- O. Babanskyy, [Binary Reconstruction from the Fourth Deck](https://hexagonmath.org/2610.00616v1). A proposed cyclic-group argument using torsion phases and sign elimination. See [CyclicPhase](PairLab/CyclicPhase.lean) and [OddProjection](PairLab/OddProjection.lean) for the corresponding parts of this project.
- M. Domina and M. Ceriotti, [Using large language models to probe the limits of atom-centered structural descriptors](https://arxiv.org/pdf/2607.26984#page=16), supplementary equation S10. A precedent for combining independent orientation-sensitive contributions under reflection.
- O. Anosova and V. Kurlin, [Introduction to Periodic Geometry and Topology](https://arxiv.org/pdf/2103.02749#page=26), Theorem 20. Classification using local clusters at a common stable radius.

## Ground states and algebraic background

- H. Cohn and A. Kumar, [Algorithmic design of self-assembling structures](https://arxiv.org/pdf/0906.3550#page=4), Theorem 1. Sufficient conditions for a finite configuration to be a unique ground state.
- G. Zhang, F. H. Stillinger and S. Torquato, [Inverse Statistical Mechanics](https://arxiv.org/abs/1403.1159). Limitations of isotropic pair potentials.
- K. Ardakov and K. A. Brown, [Ring-theoretic properties of Iwasawa algebras](https://people.maths.ox.ac.uk/ardakov/IwasawaSurvey.pdf#page=11), sections 4.1 and 4.3. Related algebraic background. The embedding used here is constructed in [Operators](PairLab/Operators.lean) and [Fractions](PairLab/Fractions.lean).
