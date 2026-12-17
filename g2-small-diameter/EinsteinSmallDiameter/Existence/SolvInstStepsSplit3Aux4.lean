import EinsteinSmallDiameter.Existence.SolvInstStepsSplitR

/-!
# Helpers (4): `j : ker β → 𝒮²` (`exists_jE`)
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

/-- The first component as a continuous linear map on `𝒴`. -/
theorem exists_fstL : ∃ F : YH O →L[ℝ] HF D.toSevenManifold 4 0, ∀ y, F y = (YH.val O y).fst :=
  ⟨(ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp (YS O).subtypeL),
    fun _ => rfl⟩

/-- `y ∈ 𝒴` with zero first component is zero. -/
theorem YH_eq_zero_of_fst (y : YH O) (h : (YH.val O y).fst = 0) : y = 0 := by
  have hs : (YH.val O y).snd = 0 := by
    have h1 : O.d4 (YH.val O y).fst = incl5 (YH.val O y).snd := y.2
    rw [h, map_zero] at h1
    have hi : incl5 (YH.val O y).snd = incl5 0 := by rw [map_zero]; exact h1.symm
    exact (formSCP D.toSevenManifold 5).inclusion_injective (show (-1 : ℝ) ≤ 0 by norm_num) hi
  apply Subtype.ext
  show YH.val O y = 0
  exact (WithLp.ext_iff 2).2 (Prod.ext h hs)

/-- **Proved (from `B_eq_zero_iff`).** `j : ker β → 𝒮²`, `y ↦ ⋆f`. -/
theorem exists_jE_aux (β : YH O →L[ℝ] VH O) (hβ : BetaChar O β) :
    ∃ j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D, Function.Injective j ∧
      ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst) := by
  obtain ⟨F, hF⟩ := exists_fstL O
  let fL : YH O →L[ℝ] L2F D 3 := (starL2F D).comp ((toL2 D 4 : _ →L[ℝ] L2F D 4).comp F)
  have hfL : ∀ y, fL y = starL2F D (toL2 D 4 (YH.val O y).fst) := fun y => by
    show starL2F D (toL2 D 4 (F y)) = _
    rw [hF]
  have hmem : ∀ y : LinearMap.ker (β : YH O →ₗ[ℝ] VH O), fL (y : YH O) ∈ Sig D := by
    intro y
    have hy : β (y : YH O) = 0 := y.2
    have h1 := hβ (y : YH O)
    rw [hy] at h1
    have h0 : (O.dirac 1 (VH.val O (0 : VH O))).1 = 0 := by
      have : VH.val O (0 : VH O) = 0 := rfl
      rw [this, map_zero]; rfl
    rw [h0] at h1
    rw [hfL]
    exact (B_eq_zero_iff O (y : YH O)).1 h1.symm
  let j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D :=
    (fL.comp (LinearMap.ker (β : YH O →ₗ[ℝ] VH O)).subtypeL).codRestrict (Sig D) hmem
  refine ⟨j, ?_, fun y => hfL _⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 : ((j y : Sig D) : L2F D 3) = 0 := by rw [hy]; rfl
  rw [show ((j y : Sig D) : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst) from hfL _] at h1
  have h2 : toL2 D 4 (YH.val O (y : YH O)).fst = 0 := by
    have := (exists_starL2F D).choose_spec.2 (toL2 D 4 (YH.val O (y : YH O)).fst)
    have h3 : ‖toL2 D 4 (YH.val O (y : YH O)).fst‖ = 0 := by
      rw [← this]; exact (norm_eq_zero.2 h1)
    exact norm_eq_zero.1 h3
  have h4 : (YH.val O (y : YH O)).fst = 0 := by
    have := (toL2 D 4).injective (h2.trans (map_zero _).symm)
    exact this
  exact Subtype.ext (YH_eq_zero_of_fst O _ h4)

end GrpE
end Existence
end EinsteinSmallDiameter
