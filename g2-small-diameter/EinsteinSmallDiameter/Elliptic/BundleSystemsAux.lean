import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import EinsteinSmallDiameter.Elliptic.LocalSystems

/-!
# Auxiliary lemmas for `Elliptic/BundleSystems.lean`

Local elliptic regularity for square systems on bundles, proved from the Euclidean systems theorem
`isLocallySobolevAt_of_matrix_differentialOperators` (`Elliptic/LocalSystems.lean`), following the
rank-one proof `TauCeti.BundleTest.IsLocallyAt.of_localOperatorDualCLM`.
-/

open Bundle Set
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace EinsteinSmallDiameter
namespace Elliptic

open TauCeti TauCeti.BundleTest

/-- Linear algebra: the matrix of a bijective linear map in two bases has nonzero determinant. -/
theorem det_toMatrix_ne_zero_of_bijective {N : ℕ} {F F' : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup F'] [Module ℝ F'] (b : Module.Basis (Fin N) ℝ F') (b' : Module.Basis (Fin N) ℝ F)
    (L : F →ₗ[ℝ] F') (hL : Function.Bijective L) : (LinearMap.toMatrix b' b L).det ≠ 0 := by
  let e := LinearEquiv.ofBijective L hL
  have h := LinearMap.toMatrix_comp b b' b (L : F →ₗ[ℝ] F') (e.symm : F' →ₗ[ℝ] F)
  have h2 : L ∘ₗ (e.symm : F' →ₗ[ℝ] F) = LinearMap.id := by
    ext y; exact e.apply_symm_apply y
  rw [h2, LinearMap.toMatrix_id] at h
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this.symm

/-- Bijective symbol, read through two linear equivalences, forces equal finite ranks. -/
theorem finrank_eq_of_bijective_comp {F F' G G' : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup F'] [Module ℝ F'] [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
    (eV : G ≃ₗ[ℝ] F) (eW : G' ≃ₗ[ℝ] F') (σ : G →ₗ[ℝ] G') (hσ : Function.Bijective σ) :
    Module.finrank ℝ F = Module.finrank ℝ F' := by
  have := (eV.symm.trans ((LinearEquiv.ofBijective σ hσ).trans eW)).finrank_eq
  exact this


variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯} {r : ℕ}

open Bundle.Trivialization InnerProductSpace TopologicalSpace

/-- **Local elliptic regularity for square systems on bundles** (the content of
`isLocallySobolevAt_of_localOperatorDualCLM_of_bijective`). In a chart `c` at `x` with frames of both
bundles, the matrix of chart-compression entries `D j i` (frame `b` of `F'`, frame `b'` of `F`) is a
square system on `ℝⁿ` whose principal symbol matrix at `c x` is the matrix of `σ(P)(ξ)` in these
frames, hence invertible; the components of `T` and of `T ∘ P` satisfy the transposed system, and
the Euclidean theorem applies. -/
theorem isLocallySobolevAt_of_localOperatorDualCLM_of_bijective_aux (hn : 0 < n)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ))
    (h : IsLocallySobolevAt s (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallySobolevAt (s + r) T x := by
  obtain ⟨c, he, hxc, hV, hW⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ F V F' W x
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hy : c x ∈ c.target := c.map_source hxc
  set tV := trivializationAt F V x
  set tW := trivializationAt F' W x
  -- a nonzero covector, and the ranks
  have hξ0 : ∃ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 :=
    ⟨(innerSL ℝ (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) :
      CoordinateSpace n →L[ℝ] ℝ), fun h0 => by
      have := congr($h0 (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)))
      simp at this
      exact one_ne_zero (this.trans rfl)⟩
  obtain ⟨ξ0, hξ0⟩ := hξ0
  have hrank : Module.finrank ℝ F = Module.finrank ℝ F' :=
    finrank_eq_of_bijective_comp (tV.continuousLinearEquivAt ℝ x (hV hxc)).toLinearEquiv
      (tW.continuousLinearEquivAt ℝ x (hW hxc)).toLinearEquiv _ (hσ ξ0 hξ0)
  have hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) →
      P s x = 0 := fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP
  let b := Module.finBasis ℝ F'
  let b' := Module.finBasisOfFinrankEq ℝ F hrank
  obtain ⟨χ, U, hUt, hyU, hU1⟩ :=
    TestFunction.exists_opens_le_forall_eq_one (n := ⊤) (Ω := ⟨c.target, c.open_target⟩) hy
  let D (j i : Fin (Module.finrank ℝ F')) := c.sectionChartCompressionDifferentialOperators he tV hV
    tW hW χ χ (LinearMap.toContinuousLinearMap (b.coord j)) (b' i) r ⟨P, hP⟩
  have hSym : ∀ η : CoordinateSpace n, η ≠ 0 → (Matrix.of fun j i => smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := c x) BoundarylessManifold.isInteriorPoint
      ⟨(D j i).val, (D j i).property⟩ (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0 := by
    intro η hη
    have hne : (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c (c.symm (c x))) ≠ 0 :=
      mt (OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_eq_zero_iff
        ⟨hc.mdifferentiableOn (by simp), hcs.mdifferentiableOn (by simp)⟩ hy).1
        fun h0 ↦ hη (by simpa using congr($h0 η))
    rw [c.left_inv hxc] at hne
    let ξ := (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c x)
    let L : F →ₗ[ℝ] F' := ((tW.continuousLinearEquivAt ℝ x (hW hxc)).toLinearEquiv : W x →ₗ[ℝ] F') ∘ₗ
      (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨P, hP⟩
        ξ : V x →ₗ[ℝ] W x) ∘ₗ
      ((tV.continuousLinearEquivAt ℝ x (hV hxc)).symm.toLinearEquiv : F →ₗ[ℝ] V x)
    have hLb : Function.Bijective L := by
      have h1 := (tW.continuousLinearEquivAt ℝ x (hW hxc)).bijective
      have h2 := (tV.continuousLinearEquivAt ℝ x (hV hxc)).symm.bijective
      exact h1.comp ((hσ ξ hne).comp h2)
    have hent : (Matrix.of fun j i => smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := c x) BoundarylessManifold.isInteriorPoint
      ⟨(D j i).val, (D j i).property⟩ (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ)) =
        LinearMap.toMatrix b' b L := by
      ext j i
      rw [Matrix.of_apply]
      have h1 := OpenPartialHomeomorph.smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators
        he tV hV tW hW χ χ (LinearMap.toContinuousLinearMap (b.coord j)) (b' i) ⟨P, hP⟩ hy
        (innerSL ℝ η : CoordinateSpace n →L[ℝ] ℝ)
      refine h1.trans ?_
      rw [c.left_inv hxc, hU1 _ hyU]
      simp [L, ξ, LinearMap.toMatrix_apply, b, Module.Basis.coord_apply, Trivialization.linearMapAt_apply, Trivialization.symmL_apply, hW hxc, hV hxc]
      rfl
    rw [hent]
    exact det_toMatrix_ne_zero_of_bijective b b' L hLb
  have key := isLocallySobolevAt_of_matrix_differentialOperators (Ω := U) (r := r) hn
    (fun j i => (D j i).val) (fun j i => (D j i).property)
    (fun j => (Distribution.restrictCLM (tW.chartComponent c hc hW T (b j)) : 𝓓'(U, ℂ)))
    (fun i => (Distribution.restrictCLM (tV.chartComponent c hc hV
      (localOperatorDualCLM P hloc T) (b' i)) : 𝓓'(U, ℂ)))
    (fun i φ f ψ hf hψ => by
      let φ' : 𝓓(⟨c.target, c.open_target⟩, ℝ) := TestFunction.monoCLM ℝ φ
      have hφχ : ∀ z ∈ tsupport φ', χ z = 1 := fun z hz ↦
        hU1 z (φ.tsupport_subset (by simpa [φ', hUt] using hz))
      have hψ' : ∀ j, ⇑(ψ j) = c.sectionChartCompression he tV hV tW hW χ χ
          (LinearMap.toContinuousLinearMap (b.coord j)) (b' i) P f := hψ
      rw [Distribution.restrictCLM_apply,
        chartComponent_localOperatorDualCLM_apply hloc he hV hW hφχ (φ := φ') (by simpa [φ', hUt] using hf)
          (b' i) b (fun j ↦ TestFunction.monoCLM ℝ (ψ j)) fun j ↦ by
            simpa [hUt] using hψ' j]
      simp only [Distribution.restrictCLM_apply])
    (x := c x) (s := s) hSym
    (fun i => (Distribution.isLocallySobolevAt_restrictCLM_iff hUt hyU).2
      ((isLocallySobolevAt_iff _ hc hcs hV hxc).1 h (b' i)))
  have hB := Distribution.isInvariantLocalRegularity_isLocallySobolevAt (E := CoordinateSpace n) (s + r)
  refine isLocallySobolevAt_def.2 ((isLocallyAt_iff hB T hc hcs hW hxc).2
    (chartComponent_of_basis hB.toIsLocalRegularity b T hy fun j ↦ ?_))
  exact (Distribution.isLocallySobolevAt_restrictCLM_iff hUt hyU).1 (key j)

end Elliptic
end EinsteinSmallDiameter
