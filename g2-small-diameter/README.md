# Small diameter with a nearly parallel G₂-structure

A Lake project with the Lean 4 formal proof of the theorem of

> Eigenvalue Gaps Collaboration, *Collapsing Einstein spaces, spectral gaps and scale separation*
> (2026), arXiv:XXXX.XXXXX.

Toolchain: Lean `v4.37.0-rc1`. Dependencies, pinned in `lakefile.toml` and `lake-manifest.json`:
[Mathlib](https://github.com/leanprover-community/mathlib4) at commit `31ce06ea` and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), a Lean library built on Mathlib, at commit
`0be42945`.

## The statement

Statement ([`MainStatementG2.lean`](EinsteinSmallDiameter/MainStatementG2.lean), which extends
[`MainStatement.lean`](EinsteinSmallDiameter/MainStatement.lean)):

```lean
def TargetG2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ClosedNearlyParallelG2Manifold, Metric.diam (Set.univ : Set X.M) < ε
```

Theorem ([`G2Export/Final.lean`](EinsteinSmallDiameter/G2Export/Final.lean)):

```lean
theorem EinsteinSmallDiameter.G2Export.targetG2 : TargetG2
```

A `ClosedNearlyParallelG2Manifold` consists of

- a type `M` with a metric space structure, a smooth manifold structure modelled on ℝ⁷, and a
  smooth Riemannian metric whose distance is the distance of the metric space; `M` is compact and
  connected;
- the equation Ric = 6g for the Levi-Civita connection;
- a nearly parallel G₂-structure ([`NearlyParallel/Defs.lean`](EinsteinSmallDiameter/NearlyParallel/Defs.lean)):
  an orientation, a smooth 3-form φ that has, at every point, the standard form φ₀ in some
  orthonormal basis of the given metric, and the equation dφ = τ₀ ⋆φ with τ₀ = 4.

Three further theorems in `G2Export/Final.lean` relate the statement to simpler ones:
`target_of_targetG2` (forgetting the G₂-structure gives the plain statement `Target`: closed
Einstein 7-manifolds with Ric = 6g of arbitrarily small diameter), `ricci_eq_of_g2` (Ric = 6g
follows from the G₂ fields, so that field is redundant), and `inner_eq_formInner_g2` (the metric is
the metric determined by φ).

Not part of the formal statement: the asymptotic formulas for the diameter and the first Laplace
eigenvalue, and the identification of the constructed manifolds with the M-theory lift of specific
type IIA vacua. See the Letter.

## What Lean checks, and what a reader has to check

Lean's kernel checks that the theorem follows from the three standard axioms `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`, no additional `axiom` and no
`native_decide` in the sources. Two files in [`audit/`](audit/) print the axioms: `G2Axioms.lean`
for `G2Export.targetG2` and the three theorems named above, and `BuildAxioms.lean` for the plain
statement `AHBuild.target : Target` and the construction of the Atiyah–Hitchin geometry that it
uses.

Lean does not check that a formal statement means what the informal sentence says. Someone who
wants to verify the result independently therefore does not need to read the proof, but does need
to:

1. **Build the project** and run the audit files (below), to confirm that the theorem compiles
   and depends only on the three axioms.
2. **Read the statement**: the two statement files and `NearlyParallel/Defs.lean`, linked above.
   They are short.
3. **Read the definitions the statement uses.** From Mathlib: manifolds, the Riemannian metric
   and its distance, the Levi-Civita connection, and the diameter. From Tau Ceti: the curvature
   and Ricci tensors of a connection, differential forms with their exterior derivative,
   orientations and the Hodge star. The standard 3-form φ₀ is defined in
   [`G2/StandardCoeff.lean`](EinsteinSmallDiameter/G2/StandardCoeff.lean).

Comments in the proof files are working notes on the mathematics and are not checked by Lean.
They label parts of the proof with short codes (such as `L7`, `block B`, `M1`); these codes are
local to this repository. Intermediate theorems with hypotheses (`target_of_namedHypotheses`,
`target_of_classical`, `target_of_geometry`) are steps of the proof; the final theorems have no
hypothesis.

## Building

Requirements: [elan](https://github.com/leanprover/elan) (it installs the Lean version named in
`lean-toolchain`), git, about 16 GB of memory and about 60 GB of free disk space.

```sh
lake exe cache get              # downloads compiled Mathlib
lake build                      # compiles Tau Ceti and this project
lake env lean audit/G2Axioms.lean
lake env lean audit/BuildAxioms.lean
```

The last two commands should print, for each theorem,
`depends on axioms: [propext, Classical.choice, Quot.sound]`. Compiling the project takes several
hours. Tau Ceti can also be downloaded in compiled form:

```sh
LAKE_CONFIG=tauceti-cache.toml lake cache get --package=TauCeti \
  --service tauceti-public --repo TauCetiProject/TauCeti
```

## Layout

```
EinsteinSmallDiameter/MainStatement.lean      statement without the G₂-structure
EinsteinSmallDiameter/MainStatementG2.lean    statement with the G₂-structure
EinsteinSmallDiameter/NearlyParallel/         nearly parallel G₂-structures; dφ = τ₀⋆φ with τ₀ ≠ 0 implies Ric = (3/8)τ₀² g
EinsteinSmallDiameter/G2/                     algebra of the standard 3-form
EinsteinSmallDiameter/Nil/, Models/           the nilmanifold and the local models
EinsteinSmallDiameter/Construction/           the manifolds and the Atiyah–Hitchin end
EinsteinSmallDiameter/Elliptic/, Existence/   linear theory and the nonlinear existence step
EinsteinSmallDiameter/Approx/                 the approximate solutions and their estimates
EinsteinSmallDiameter/AHClassical/, AHL2/, AHBuild/   construction of the Atiyah–Hitchin geometry
EinsteinSmallDiameter/Assembly/, G2Export/    assembly; G2Export/Final.lean has the theorem
audit/                                        #print axioms for the final theorems
```

## Licence

Apache License 2.0, see [`../LICENSE`](../LICENSE).
