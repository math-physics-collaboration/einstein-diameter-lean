import EinsteinSmallDiameter.Approx.AtlasBulkAux1
import EinsteinSmallDiameter.Approx.VerifyAuxK3
import EinsteinSmallDiameter.Approx.BulkTorsionCoframe

/-!
# Bulk atlas, auxiliary 2: the horizontal lift is a smooth family of tangent vectors

`abx_hLift_smooth`: `(w, p) ↦ hLift I w p` is a `C^∞` map `E6 × BulkCover → TangentBundle` (the hypothesis of the parametric
flow theorems of Tau Ceti).
-/

open scoped ContDiff Manifold
open Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A map into `ℝ⁷` with smooth coordinates is smooth. -/
theorem abx_E7_smooth_of_coord {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {f : N → E7} {x : N} (h : ∀ m, ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y => E7.coord m (f y)) x) :
    ContMDiffAt J 𝓘(ℝ, E7) ∞ f x := by
  have h1 : ContMDiffAt J 𝓘(ℝ, Fin 7 → ℝ) ∞ (fun y => fun m => E7.coord m (f y)) x :=
    contMDiffAt_pi_space.2 h
  let Q : (Fin 7 → ℝ) →L[ℝ] E7 := (EuclideanSpace.equiv (Fin 7) ℝ).symm.toContinuousLinearMap
  have h2 : ContMDiffAt J 𝓘(ℝ, E7) ∞ (fun y => Q (fun m => E7.coord m (f y))) x :=
    (Q.contDiff.contMDiff.contMDiffAt).comp x h1
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (E7.ofFun_coord (f y)).symm)

/-- A family of linear maps of `ℝ⁷` with smooth values on every vector is smooth as an operator-valued function. -/
theorem abx_clm_of_apply {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {F : N → E7 →L[ℝ] E7} {x : N} (h : ∀ v, ContMDiffAt J 𝓘(ℝ, E7) ∞ (fun y => F y v) x) :
    ContMDiffAt J 𝓘(ℝ, E7 →L[ℝ] E7) ∞ F x := by
  have hF : F = fun y => ∑ n, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E7 E7 (E7.coord n)) (F y (E7.e n)) := by
    funext y
    ext1 v
    conv_lhs => rw [E7.eq_sum_e v]
    simp [map_sum, ContinuousLinearMap.smulRightL_apply_apply]
  rw [hF]
  refine ContMDiffAt.sum fun n _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E7 E7 (E7.coord n)).contDiff.contMDiff.contMDiffAt).comp x (h _)

/-- The coframe map, read in a tangent trivialisation, is smooth. -/
theorem abx_cofr_triv (I : ConstructionInput) (x₀ : BulkCover I.D) :
    ContMDiffAt 𝓘₇ 𝓘(ℝ, E7 →L[ℝ] E7) ∞ (fun y => (BulkTorsion.cofr I y).comp
      ((trivializationAt E7 (TangentSpace 𝓘₇) x₀).symmL ℝ y : E7 →L[ℝ] E7)) x₀ := by
  refine abx_clm_of_apply fun v => abx_E7_smooth_of_coord fun m => ?_
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨i, rfl⟩
  · have h := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1
      (thetaCover I.D).isSmoothForm) x₀ (fun _ => v)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    refine (BulkTorsion.coord_cofr I y 0 _).trans ?_
    show (thetaCover I.D).val y _ = (thetaCover I.D).val y _
    congr 1
    funext j; fin_cases j; rfl
  · have h := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1
      (kcoframe_smooth I.D i)) x₀ (fun _ => v)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    refine (BulkTorsion.coord_cofr I y i.succ _).trans ?_
    show (coframeCover I.D i) y _ = (coframeCover I.D i) y _
    congr 1
    funext j; fin_cases j; rfl

/-- The vector `(0, w) ∈ ℝ⁷` depends smoothly on `w ∈ ℝ⁶`. -/
theorem abx_cvec_smooth : ContDiff ℝ ∞
    (fun w : E6 => E7.ofFun (Fin.cons 0 (fun a : Fin 6 => w a) : Fin 7 → ℝ)) := by
  have h : ContDiff ℝ ∞ (fun w : E6 => (Fin.cons 0 (fun a : Fin 6 => w a) : Fin 7 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using contDiff_const
    · simpa using (EuclideanSpace.proj a : E6 →L[ℝ] ℝ).contDiff
  exact (EuclideanSpace.equiv (Fin 7) ℝ).symm.contDiff.comp h

/-- **The horizontal lift is a smooth family of tangent vectors** on `E6 × BulkCover`. -/
theorem abx_hLift_smooth (I : ConstructionInput) :
    ContMDiff (𝓘(ℝ, E6).prod 𝓘₇) (𝓘₇).tangent ∞
      (fun z : E6 × BulkCover I.D => (⟨z.2, hLift I z.1 z.2⟩ : TangentBundle 𝓘₇ (BulkCover I.D))) :=
  abx_dual_field (BulkTorsion.cofr I) (fun p => by obtain ⟨B, hB⟩ := BulkTorsion.bt_cofr_iso_aux I p; exact ⟨B, hB⟩) (abx_cofr_triv I) _
    abx_cvec_smooth

end Approx
end EinsteinSmallDiameter
