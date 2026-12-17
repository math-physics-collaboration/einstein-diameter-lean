import EinsteinSmallDiameter.Assembly.Einstein

/-!
# L8 sanity: a G₂ frame determines the metric from the 3-form

For a nearly parallel structure `P` (`NearlyParallel.NearlyParallelG2`, field `frame`), the 3-form
`φ_x` is positive (`IsPositive`, the open `GL(7)`-orbit of `φ₀`) and the ambient inner product of
`T_xM` is `g_{φ_x}` (`Assembly.formInner`, the metric of a positive 3-form used in the construction).
So in `TargetG2` the metric of the manifold is really the metric of `φ`, not merely some metric for
which `φ` has a G₂ frame. -/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle

namespace EinsteinSmallDiameter
namespace G2Export

open Existence Assembly

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]

/-- The coordinate map `u ↦ (coordinates of u in b)` of an orthonormal basis `b` of `T_xM`, as an
automorphism of `E7` (the underlying space of `T_xM`). -/
noncomputable def frameCoord {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) :
    E7 ≃L[ℝ] E7 :=
  LinearEquiv.toContinuousLinearEquiv
    ((b.repr.trans G2.eb.repr.symm).toLinearEquiv : TangentSpace 𝓘(ℝ, E7) x ≃ₗ[ℝ] E7)

theorem frameCoord_apply {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (u : TangentSpace 𝓘(ℝ, E7) x) :
    frameCoord b u = (b.repr.trans G2.eb.repr.symm) u := rfl

theorem frameCoord_b {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (i : Fin 7) : frameCoord b (b i) = E7.e i := by
  rw [frameCoord_apply, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self,
    ← G2.eb_apply, ← G2.eb.repr_symm_single]

/-- The coordinate map is an isometry from the ambient inner product of `T_xM` to that of `E7`. -/
theorem inner_frameCoord {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (u v : TangentSpace 𝓘(ℝ, E7) x) :
    ⟪frameCoord b u, frameCoord b v⟫ = ⟪u, v⟫ := by
  rw [frameCoord_apply, frameCoord_apply, LinearIsometryEquiv.inner_map_map]

/-- If `b` is a G₂ frame of `φ` at `x`, then `φ_x = A^*φ₀` with `A` the coordinate map of `b`. -/
theorem atPoint_eq_pullAlt_of_isG2Frame (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7))
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (hb : NearlyParallel.IsG2Frame M o φ x b) :
    atPoint (k := 3) φ x = pullAlt ((frameCoord b : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating b.toBasis fun v _ => ?_
  have hv : (fun i => b.toBasis (v i)) = ![b (v 0), b (v 1), b (v 2)] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun m => (frameCoord b) (b.toBasis (v m))) =
      ![E7.e (v 0), E7.e (v 1), E7.e (v 2)] := by
    funext m; fin_cases m <;> simp [frameCoord_b]
  have hL : (φ x) (fun i => b.toBasis (v i)) = (G2.phiC (v 0) (v 1) (v 2) : ℝ) :=
    (congrArg (φ x) hv).trans (hb.2 _ _ _)
  have hR : stdPhi (fun m => (frameCoord b) (b.toBasis (v m))) =
      (G2.phiC (v 0) (v 1) (v 2) : ℝ) := by
    rw [h2, stdPhi_eq_phi0, G2.phi0_e]
  exact hL.trans hR.symm

/-- **Sanity.** The 3-form of a nearly parallel structure is positive at every point. -/
theorem isPositive_of_nearlyParallel (P : NearlyParallel.NearlyParallelG2 M) (x : M) :
    IsPositive (atPoint (k := 3) P.φ.val x) := by
  obtain ⟨b, hb⟩ := P.frame x
  exact ⟨frameCoord b, atPoint_eq_pullAlt_of_isG2Frame P.o P.φ.val x b hb⟩

/-- **Sanity.** The ambient inner product is the metric `g_φ` of the 3-form of a nearly parallel
structure: `⟪u, v⟫ = formInner (φ_x) u v`. -/
theorem inner_eq_formInner_of_nearlyParallel (P : NearlyParallel.NearlyParallelG2 M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E7) x) :
    ⟪u, v⟫ = formInner (atPoint (k := 3) P.φ.val x) u v := by
  obtain ⟨b, hb⟩ := P.frame x
  rw [atPoint_eq_pullAlt_of_isG2Frame P.o P.φ.val x b hb]
  exact (inner_frameCoord b u v).symm.trans (formInner_frame (frameCoord b) u v).symm

end G2Export
end EinsteinSmallDiameter
