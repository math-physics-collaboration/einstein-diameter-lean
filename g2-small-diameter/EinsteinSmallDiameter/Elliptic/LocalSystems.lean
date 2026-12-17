import TauCeti.Analysis.Pseudodifferential.EllipticRegularity.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import EinsteinSmallDiameter.Elliptic.LocalSystemsAux4

/-!
# G-C (Euclidean core): interior regularity for square systems of differential operators

Tau Ceti proves interior regularity on `𝓓'(Ω, ℂ)` for one scalar differential operator
(`Distribution.IsLocallySobolevAt.of_mem_differentialOperators`,
`TauCeti/Analysis/Pseudodifferential/DistributionalRegularity.lean`), and on Bessel-potential
spaces for **matrix** symbols (`TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM`, values in
a complex Hilbert space `V`). This file joins the two for an `N × N` matrix of real differential
operators.

Here: real coefficient matrices complexified into
`V = EuclideanSpace ℂ (Fin N)` give a constant-coefficient symbol that is elliptic above a radius
(`exists_isEllipticAbove_flat`), and the vector-valued regularity theorem applies to it
(`flat_regularity`); `H^s` of a vector-valued tempered distribution is tested on coordinates
(`memSobolev_iff_coords`).
-/

open scoped BesselPotentialSpace SchwartzMap ContDiff Distributions Manifold

namespace EinsteinSmallDiameter
namespace Elliptic

open TauCeti

section Flat

variable {n N : ℕ}

/-- `ℂᴺ` with the Hilbert norm (the value space of the Euclidean symbol calculus). -/
abbrev CV (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-- The complexification of a real `N × N` matrix, as a `ℂ`-linear map of `ℂᴺ`. -/
noncomputable def cplx (A : Matrix (Fin N) (Fin N) ℝ) : CV N →L[ℂ] CV N :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (fun r : ℝ => (r : ℂ))))

/-- The flat symbol `ξ ↦ ∑ⱼ ξⱼ Aⱼ` (complexified real matrices), real-linear in `ξ`. -/
noncomputable def flatL (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    CoordinateSpace n →L[ℝ] (CV N →L[ℂ] CV N) :=
  ∑ j, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight (cplx (A j))

/-- The constant-coefficient symbol of `u ↦ -i ∑ⱼ Aⱼ ∂ⱼ u` (order 1). -/
noncomputable def pFlat (A : Fin n → Matrix (Fin N) (Fin N) ℝ) : Symbol n (CV N) (CV N) 1 :=
  (ClassicalSymbol.ofLinear (flatL A)).toSymbol

/-- If `∑ⱼ ξⱼ Aⱼ` is invertible for `ξ ≠ 0`, the flat symbol is elliptic above
some radius (`ClassicalSymbol.isElliptic_ofLinear_iff`,
`ClassicalSymbol.IsElliptic.exists_isEllipticAbove`). -/
theorem exists_isEllipticAbove_flat (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ ξ : CoordinateSpace n, ξ ≠ 0 → (flatL A ξ).IsInvertible) :
    ∃ R, (pFlat A).IsEllipticAbove R := by
  have he : (ClassicalSymbol.ofLinear (flatL A)).IsElliptic :=
    (ClassicalSymbol.isElliptic_ofLinear_iff _).2 hA
  refine he.exists_isEllipticAbove (K := {0}) isCompact_singleton fun x _ => ⟨0, rfl, fun ξ => ?_⟩
  simp [ClassicalSymbol.coefficient_toSymbol_ofLinear]

/-- Interior regularity for the flat real system through any cut-off symbol
`a` with compact spatial support that agrees with `pFlat A` near `tsupport φ`: `u ∈ H^t` and
`Op(a) u ∈ H^{s-1}` give `φ u ∈ H^s` (`TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM`). -/
theorem flat_regularity (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ ξ : CoordinateSpace n, ξ ≠ 0 → (flatL A ξ).IsInvertible)
    {a : Symbol n (CV N) (CV N) 1} (ha : a.HasCompactSpatialSupport)
    {φ : 𝓢(CoordinateSpace n, ℂ)}
    (hap : ∀ᶠ x in nhdsSet (tsupport φ), ∀ ξ, a.coefficient (x, ξ) = (pFlat A).coefficient (x, ξ))
    {s t : ℝ} (u : H^{t}(CoordinateSpace n, CV N))
    (hu : (a.quantizeSobolev ha t u).toDistr.MemSobolev (s - 1) 2) :
    (BesselPotentialSpace.smulLeftCLM t φ u).toDistr.MemSobolev s 2 := by
  obtain ⟨R, hR⟩ := exists_isEllipticAbove_flat A hA
  have h := hR.memSobolev_smulLeftCLM (a := a) ha hap (χ := fun _ => (1 : ℂ))
    (Function.HasTemperateGrowth.const 1) (Filter.Eventually.of_forall fun _ => rfl)
    (u := u) (s := s) (t := t) ?_
  · exact h
  · simpa using hu

/-- `H^s` of a `ℂᴺ`-valued tempered distribution is tested on its coordinates
(`TemperedDistribution.memSobolev_iff_forall_postcomp_coord`). -/
theorem memSobolev_iff_coords {s : ℝ} (f : 𝓢'(CoordinateSpace n, CV N)) :
    f.MemSobolev s 2 ↔ ∀ j : Fin N, TemperedDistribution.MemSobolev s 2
      (PointwiseConvergenceCLM.postcomp _
        ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.coord j).toContinuousLinearMap f) :=
  TemperedDistribution.memSobolev_iff_forall_postcomp_coord _

/-- Evaluation of a finite sum in the pointwise-convergence topology is the sum of the
evaluations. -/
theorem pcc_sum_apply {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℂ F]
    [ContinuousConstSMul ℂ F] {ι : Type*} (s : Finset ι) (T : ι → (E →Lₚₜ[ℂ] F)) (f : E) :
    (∑ x ∈ s, T x) f = ∑ x ∈ s, T x f :=
  map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F f) T s

/-- **Lemma. Packing scalar distributions into a vector.** For scalar tempered
distributions `S j`, the `ℂᴺ`-valued distribution `∑ⱼ eⱼ · S j` is `H^s` iff every `S j` is.

Proof plan. `memSobolev_iff_coords`; the `i`-th coordinate of `∑ⱼ eⱼ · S j` is `S i`
(`PointwiseConvergenceCLM.postcomp_apply_apply`, `map_sum`,
`EuclideanSpace.basisFun_apply`, `Module.Basis.coord_apply`, `EuclideanSpace.single_apply`,
`Finset.sum_ite_eq`). -/
theorem memSobolev_pack_iff {s : ℝ} (S : Fin N → 𝓢'(CoordinateSpace n, ℂ)) :
    TemperedDistribution.MemSobolev s 2 (∑ j, PointwiseConvergenceCLM.postcomp _
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ) : CV N)) (S j)) ↔
      ∀ j, TemperedDistribution.MemSobolev s 2 (S j) := by
  rw [memSobolev_iff_coords]
  refine forall_congr' fun i => ?_
  have : (PointwiseConvergenceCLM.postcomp _
        ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.coord i).toContinuousLinearMap
        (∑ j, PointwiseConvergenceCLM.postcomp _
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ) : CV N))
          (S j))) = S i := by
    ext f
    simp only [map_sum]
    rw [pcc_sum_apply, Finset.sum_eq_single i]
    · simp [PointwiseConvergenceCLM.postcomp_apply_apply]
    · intro j _ hj
      simp [PointwiseConvergenceCLM.postcomp_apply_apply, hj.symm]
    · simp
  rw [this]

end Flat

section Systems

variable {n N r : ℕ} {Ω : TopologicalSpace.Opens (CoordinateSpace n)}

/-- **Lemma. Interior regularity for square systems on `𝓓'(Ω, ℂ)`.** Let
`D j i` (`i, j : Fin N`) be differential operators of order at most `r` on `C^∞(ℝⁿ)`
(Grothendieck), whose principal-symbol matrix `(σ(D j i)(x, ⟪ξ, ·⟫))_{j i}` at `x` is invertible
for every `ξ ≠ 0`. If the distributions `S j` and `R i` satisfy the transposed system
`R i φ = ∑ⱼ S j (D j i φ)` for all real tests `φ`, and every `R i` is `H^s` near `x`, then every
`S j` is `H^{s+r}` near `x`. (For `N = 1` this is
`Distribution.IsLocallySobolevAt.of_mem_differentialOperators`.)

TRUE: the operator acting on `S` is the formal transpose of the matrix `D`, with principal symbol
`(-1)^r` times the transpose of the displayed matrix; square elliptic systems with smooth
coefficients are hypoelliptic in the Sobolev scale.

Proof plan: the proof of `IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`
(`DistributionalRegularity.lean`, ~250 lines), with values in `CV N`:
1. expand each `D j i` in coordinates (`exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero`,
   entrywise);
2. cut off: `χ S j` tempered and in some `H^t` (`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`),
   pack with `memSobolev_pack_iff`;
3. localized matrix symbol: `ClassicalSymbol.ofDifferentialOperatorMatrix` (values `ι → ℂ`),
   transported to `CV N` by `Symbol.map` with `coefficient_map_arrowCongr`
   (`EuclideanSpace.equiv`), compact spatial support by
   `hasCompactSpatialSupport_toSymbol_ofDifferentialOperatorMatrix`; its action on `H^t` is the
   differential operator on distributions (matrix analogue of
   `ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol`, by the same density argument);
4. freeze coefficients near `x` (ellipticity is open: determinant continuous) and get
   `IsEllipticAbove` from `ClassicalSymbol.IsElliptic.exists_isEllipticAbove`;
5. `TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM` (as in `flat_regularity`), unpack
   with `memSobolev_pack_iff`, and return to `IsLocallySobolevAt` with
   `Distribution.isLocallySobolevAt_iff_exists_memSobolev_cutoffTempered`. -/
theorem isLocallySobolevAt_of_matrix_differentialOperators (hn : 0 < n)
    (D : Fin N → Fin N → (C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯))
    (hD : ∀ j i, D j i ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (S R : Fin N → 𝓓'(Ω, ℂ))
    (hR : ∀ (i : Fin N) (φ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
      (ψ : Fin N → 𝓓(Ω, ℝ)), ⇑f = φ → (∀ j, ⇑(ψ j) = D j i f) → R i φ = ∑ j, S j (ψ j))
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ : CoordinateSpace n, ξ ≠ 0 → (Matrix.of fun j i => TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D j i, hD j i⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ i, (R i).IsLocallySobolevAt s x) : ∀ j, (S j).IsLocallySobolevAt (s + r) x := by
  exact matrix_main hn D hD S R hR hσ h

end Systems

end Elliptic
end EinsteinSmallDiameter
