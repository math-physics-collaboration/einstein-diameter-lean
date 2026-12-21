<p align="center">
  <img src="assets/egaps-logo.png" alt="EGAPS, the Eigenvalue Gaps Collaboration" width="480">
</p>

# Lean 4 formalization of closed Einstein seven-manifolds with arbitrarily small diameter

This repository contains the Lean 4 sources of the formal proof announced in

> Eigenvalue Gaps Collaboration, *Collapsing Einstein spaces, spectral gaps and scale separation*
> (2026), arXiv:2612.27348.

For the mathematical and physical context, for the authors, and for how the proof was produced
(including the role of AI assistance), see that Letter.

## Contents

- [`g2-small-diameter/`](g2-small-diameter/): a Lake project (Lean `v4.37.0-rc1`, with Mathlib and
  Tau Ceti as pinned dependencies) proving the theorem

  ```lean
  theorem EinsteinSmallDiameter.G2Export.targetG2 : TargetG2
  ```

  For every ε > 0 there is a closed connected Riemannian 7-manifold of diameter < ε with a nearly
  parallel G₂-structure dφ = 4⋆φ for its metric, and hence Ric = 6g. The theorem has no
  hypothesis and depends only on Lean's three standard axioms. The folder holds the statement
  files, the proof (1,897 files, about 344,000 lines) and two files that print the axioms of the
  final theorems. Its [`README`](g2-small-diameter/README.md) gives the precise statement, what a
  reader has to check to verify the result independently, and how to build it.
- [`assets/`](assets/): the logo of the Eigenvalue Gaps Collaboration (EGAPS).
- [`LICENSE`](LICENSE): Apache License 2.0. Copyright 2026 the authors of the Letter cited above.
