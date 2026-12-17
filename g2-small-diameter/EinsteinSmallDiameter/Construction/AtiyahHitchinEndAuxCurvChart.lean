import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef

open scoped ContDiff Manifold Matrix
open Bundle TopologicalSpace TauCeti.Manifold

/-!
# Christoffel symbols of a coordinate metric on an open subset of `ℂ²` (helper file for `curv_endMap_eq_coordRm`)

`repr_csk_Gof`: for `U ⊂ ℂ²` open whose metric has coefficients `P`, the coordinates of the Christoffel symbols of
`Gof P` are `coordGamma P`.
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

section Main
variable {U : Opens C2} [RiemannianBundle (fun p : U ↦ TangentSpace 𝓘(ℝ, C2) p)]

theorem Gof_symm_nondeg (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (y : U) :
    (Gof P y.val).toBilinForm.IsSymm ∧ (Gof P y.val).toBilinForm.Nondegenerate := by
  have hGs : (Gof P y.val).toBilinForm.IsSymm := by
    refine ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun v w => ?_
    rw [← inner_eq_Gof P hP, ← inner_eq_Gof P hP]
    exact real_inner_comm _ _
  refine ⟨hGs, ?_⟩
  have hsep : (Gof P y.val).toBilinForm.SeparatingLeft := fun v hv => by
    have h := hv v
    rw [ContinuousLinearMap.toBilinForm_apply, ← inner_eq_Gof P hP] at h
    have h' : @inner ℝ (TangentSpace 𝓘(ℝ, C2) y) _ v v = 0 := h
    exact (inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, C2) y)).1 h'
  exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hGs.isRefl).mpr hsep

/-- The index formula for the Christoffel symbols of `Gof P`. -/
theorem repr_csk_Gof (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hP : ∀ (q : U) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      P q.val a b) (y : U) (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) y.val)
    (i j k : Fin 4) :
    cBasis.repr (christoffelSecondKind (Gof P) y.val (basis i) (basis j)) k =
      coordGamma P y.val k i j := by
  obtain ⟨hGs, hGn⟩ := Gof_symm_nondeg P hP y
  have hGd := Gof_differentiableAt P y.val hPd
  have hdG : ∀ i j l : Fin 4, fderiv ℝ (Gof P) y.val (basis l) (basis i) (basis j) =
      fderiv ℝ (fun w => P w i j) y.val (basis l) := by
    intro i j l
    rw [← TauCeti.fderiv_clm_apply_const_apply₂ hGd]
    have : (fun w => Gof P w (basis i) (basis j)) = fun w => P w i j :=
      funext fun w => Gof_basis P w i j
    rw [this]
  have hTM : LinearMap.toMatrix₂ cBasis cBasis (Gof P y.val).toBilinForm = Matrix.of (P y.val) := by
    ext a b
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, cBasis_apply, cBasis_apply,
      Gof_basis]
    rfl
  have := repr_christoffelSecondKind (g := Gof P) (x := y.val) hGs hGn cBasis i j k
  rw [cBasis_apply, cBasis_apply] at this
  rw [this, hTM]
  unfold coordGamma dP
  rw [one_div]
  refine congrArg (fun t => 2⁻¹ * t) (Finset.sum_congr rfl fun l _ => ?_)
  simp only [cBasis_apply, hdG]

end Main
end EinsteinSmallDiameter.Construction.AHEndAux
