import EinsteinSmallDiameter.Existence.SolvInstStepsSplitR

/-!
# Helpers (3): `⋆⋆ = 1` on `H¹`, `𝔤(H²) ⊥ 𝒮²`, and the core of `step3_comm`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- `⋆⋆ = 1`: `⋆(toL2 (incl (⋆u))) = toL2 (incl u)` for `u ∈ H¹(Λ³)`. -/
theorem star_star_H1 (u : HF D.toSevenManifold 3 1) :
    starL2F D (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) (O.star31 u))) =
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) u) := by
  let f1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (starL2F D).comp ((toL2 D 4 : _ →L[ℝ] L2F D 4).comp
    (((formSCP D.toSevenManifold 4).inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp O.star31))
  let f2 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  have hcl : IsClosed {u : HF D.toSevenManifold 3 1 | f1 u = f2 u} :=
    isClosed_eq f1.continuous f2.continuous
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 u)
  rintro _ ⟨w, hw, rfl⟩
  have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) three_add_four (w x)) :=
    SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) w hw
  show starL2F D (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num)
      (O.star31 (smH D.toSevenManifold 3 1 w)))) =
    toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (smH D.toSevenManifold 3 1 w))
  rw [O.star31_sm w hw, smH_incl (by norm_num) _ hs, smH_incl (by norm_num) w hw]
  have this : starL2F D (smL D 4 (fun x => starφ (D.φ x) three_add_four (w x))) =
      smL D 3 (fun x => starφ (D.φ x) Models.four_add_three
        ((fun x => starφ (D.φ x) three_add_four (w x)) x)) := (exists_starL2F D).choose_spec.1 _ hs
  show starL2F D (smL D 4 _) = smL D 3 w
  rw [this]
  refine congrArg (smL D 3) (funext fun x => ?_)
  exact grpD_star_star (D.φ x) (w x)

/-- `𝔤(H²(TM))` is `L²_φ`-orthogonal to `𝒮²`. -/
theorem orth_gmap2 (W : HVF D.toSevenManifold 2) (ζ : L2F D 3) (hζ : ζ ∈ Sig D) :
    ⟪ζ, toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (O.gmap2 W))⟫ = 0 := by
  let f3 : HVF D.toSevenManifold 2 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    (((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp O.gmap2)
  have hcl : IsClosed {W : HVF D.toSevenManifold 2 | ⟪ζ, f3 W⟫ = 0} :=
    isClosed_eq (continuous_const.inner f3.continuous) continuous_const
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 W)
  rintro _ ⟨Z, hZ, rfl⟩
  show ⟪ζ, toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
    (O.gmap2 (smV D.toSevenManifold 2 Z)))⟫ = 0
  rw [O.gmap2_sm Z hZ, smH_incl (by norm_num) _ (grpD_smooth_gaugeMap Z hZ)]
  exact hζ Z hZ

/-- Core of `step3_comm`: if `σ ∈ 𝒮²` is `⋆` of the first component of `(P - 𝖱)η`, then
`Π ⋆Pη = σ`. -/
theorem comm_core (R : XH O →L[ℝ] YH O) (hR : RChar O R) (x : XH O) (σ : Sig D)
    (hσ : (σ : L2F D 3) = starL2F D (toL2 D 4 (YH.val O ((Pc O - R) x)).fst)) :
    (Sig D).orthogonalProjectionOnto (starL2F D (toL2 D 4 (O.P (XH.val O x)))) = σ := by
  obtain ⟨W, hW⟩ := hR x
  have hP : (YH.val O (Pc O x)).fst = O.P (XH.val O x) := ((exists_Pc O).choose_spec x).1
  have h1 : (YH.val O ((Pc O - R) x)).fst = O.P (XH.val O x) - (YH.val O (R x)).fst := by
    rw [← hP]; rfl
  set ρ : L2F D 3 := toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (O.gmap2 W))
    with hρ
  have hρ' : starL2F D (toL2 D 4 (YH.val O (R x)).fst) = ρ := by
    rw [hW]; exact star_star_H1 O _
  have hρo : ρ ∈ (Sig D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact orth_gmap2 O W u hu
  have hsplit : starL2F D (toL2 D 4 (O.P (XH.val O x))) = (σ : L2F D 3) + ρ := by
    rw [hσ, h1, map_sub, map_sub, hρ']; abel
  rw [hsplit, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hρo, add_zero]

end GrpE
end Existence
end EinsteinSmallDiameter
