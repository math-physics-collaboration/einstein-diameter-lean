import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvOpen
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxB1
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle TopologicalSpace

/-!
# `curv_endMap_eq_coordRm` (helper file for `curv_le_of_end`)

`endS_isLocalIsometry`: `endS` is a local Riemannian isometry for the pulled-back metric `endMetric`. Naturality of the
curvature tensor (`IsLocalRiemannianIsometry.mfderiv_curvatureTensor`) and `curv_opens_coord` give
`curv_endMap_eq_coordRm_aux`: `R^Y(df e_i, df e_j) df e_k = ∑_l coordRiem P z l k i j · df e_l`, `P = pullMetric endMap`.
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

open TauCeti in
/-- `endS` is a local Riemannian isometry for the pulled-back metric. -/
theorem endS_isLocalIsometry :
    letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
      ⟨(endMetric AH).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4)
    (V := fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y)
  have hfs : ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, E4) (∞ + 1) (endS AH) := by simpa using endS_contMDiff AH
  have hgM : (⟨gM.toRiemannianMetric⟩ : RiemannianBundle (fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)) =
      (inferInstance : RiemannianBundle (fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)) := by
    have hinner : gM.toRiemannianMetric.inner = RiemannianBundle.g.inner := by
      ext x v w
      exact ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
        (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4) (V := fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x) x v w
    refine congrArg RiemannianBundle.mk ?_
    cases h₁ : gM.toRiemannianMetric
    cases h₂ : RiemannianBundle.g (E := fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)
    rw [h₁, h₂] at hinner
    cases hinner
    rfl
  letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    ⟨(endMetric AH).toRiemannianMetric⟩
  have h0 := gM.isLocalRiemannianIsometry_pullback_of_isInvertible hfs (endS_mfderiv_invertible AH)
  convert h0 using 1 <;> first | rfl | exact hgM.symm



/-- Linearity of a map on a coordinate expansion (stated with the instances left generic). -/
theorem clm_expand {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (L : X →L[ℝ] G) (b : Fin 4 → X) (c : Fin 4 → ℝ) : L (∑ l, c l • b l) = ∑ l, c l • L (b l) := by
  simp [map_sum, map_smul]

noncomputable local instance : IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

open TauCeti in
/-- C1. Curvature of `Y` at `endMap z` on the coordinate frame `df e_i`. -/
theorem curv_endMap_eq_coordRm_aux (z : C2) (hz : AH.R₁ < sqNorm z) (i j k : Fin 4) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor (AH.endMap z)
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis i)) (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis j))
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis k)) =
      ∑ l, coordRiem (pullMetric AH.endMap) z l k i j •
        mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis l) := by
  let x : endOpen AH := ⟨z, hz⟩
  letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    ⟨(endMetric AH).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, C2) ∞ C2 (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    Bundle.instIsContMDiffRiemannianBundle (endMetric AH)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    (Bundle.instIsContMDiffRiemannianBundle (endMetric AH)).of_le (by simp)
  have hiso := endS_isLocalIsometry AH
  have hc := hiso.mfderiv_curvatureTensor x (basis i) (basis j) (basis k)
  have hP : ∀ (q : endOpen AH) (a b : Fin 4), @inner ℝ (TangentSpace 𝓘(ℝ, C2) q) _ (basis a) (basis b) =
      pullMetric AH.endMap q.val a b := by
    intro q a b
    show (endMetric AH).inner q (basis a) (basis b) = _
    unfold endMetric
    refine (ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner _ _ _ q _ _).trans ?_
    exact congrArg₂ (fun u v => @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap q.1)) _ u v)
      (mfderiv_endS_apply AH q (basis a)) (mfderiv_endS_apply AH q (basis b))
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hPs : ∀ a b, ContDiffAt ℝ 2 (fun w => pullMetric AH.endMap w a b) x.val := fun a b =>
    ((pullMetric_smooth_aux AH a b).contDiffAt (hopen.mem_nhds hz)).of_le (by simp)
  have hR := curv_opens_coord (pullMetric AH.endMap) hP x hPs i j k
  rw [hR] at hc
  have hE (v : C2) : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x (v : TangentSpace 𝓘(ℝ, C2) x) =
      mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z v := mfderiv_endS_apply AH x v
  have e5 : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z
      (∑ l, coordRiem (pullMetric AH.endMap) z l k i j • (basis l : C2)) =
      ∑ l, coordRiem (pullMetric AH.endMap) z l k i j • mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis l) :=
    clm_expand _ _ _
  simp only [hE] at hc
  exact hc.symm.trans e5

end EinsteinSmallDiameter.Construction.AHEndAux
