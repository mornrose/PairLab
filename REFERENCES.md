# Selected mathematical references

These references identify background and related constructions. The Lean build uses the dependencies recorded in [lake-manifest.json](lake-manifest.json).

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
