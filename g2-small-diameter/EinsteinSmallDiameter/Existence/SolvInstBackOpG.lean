import EinsteinSmallDiameter.Existence.SolvInstBackOpGJ
import EinsteinSmallDiameter.Existence.SolvInstBackOpGm
import EinsteinSmallDiameter.Existence.SolvInstBackOpReg

/-!
# Backward operators: local regularity for `𝔤 : TM → Λ³` and its distributional identity

`gLocalReg`: if the symbol `v ↦ σ(d)(ξ)(ι_vφ)` is injective, and `T ∘ 𝔤ᵗ ∈ Hᵗ` near `x`, then `T ∈ H^{t+1}`
near `x` (`backSq3_abs` with three copies of the same operator).  `explT_distV_eq`: the vector-field copy of
`explT_dist_eq`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- Local regularity of `𝔤` from injectivity of its manifold symbol. -/
theorem gLocalReg
    (hinj : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x, dSymb D 2 x ξ (intL D D.φ x v) = 0 → v = 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7 →L[ℝ] ℝ)
      (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ}
    {x : D.M} {t : ℝ}
    (k : IsLocallySobolevAt t (localOperatorDualCLM (explT_gmap D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem) T) x) :
    IsLocallySobolevAt (t + 1) T x := by
  obtain ⟨Ji, hJiS, hJi⟩ := gjInv_ex D o
  have hint := smoothHom_intL D D.φ D.smooth
  have hI3 : SmoothHom 7 (FormFibre 3) (FormFibre 3)
      (fun x => ContinuousLinearMap.id ℝ (FormBundle D.toSevenManifold 3 x)) :=
    smoothHom_of_forall _ fun u hu => hu
  have hQ := comp_mem_differentialOperators (ptSec_mem hI3)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 2) (ptSec_mem hint))
  have hs : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hI3 ∘ₗ dSec D.toSevenManifold 2 ∘ₗ ptSec hint, hQ⟩ ξ = (explT_gmap D o).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 2) hint hI3 hQ x ξ]
    ext v
    rw [explT_gmap_symb]
    rfl
  refine backSq3_abs (n := 7) (by norm_num) (explT_gmap D o) (explT_gmap D o) (explT_gmap D o)
    (ptSec hI3 ∘ₗ dSec D.toSevenManifold 2 ∘ₗ ptSec hint)
    (ptSec hI3 ∘ₗ dSec D.toSevenManifold 2 ∘ₗ ptSec hint)
    (ptSec hI3 ∘ₗ dSec D.toSevenManifold 2 ∘ₗ ptSec hint) hQ hQ hQ hs hs hs
    (jMap D o (a := 3) (b := 4) (by norm_num)) (jMap D o (a := 3) (b := 4) (by norm_num))
    (jMap D o (a := 3) (b := 4) (by norm_num))
    (jMap_smooth D o _) (jMap_smooth D o _) (jMap_smooth D o _)
    (gjMap D o) Ji hJiS hJi (jRho D o) (jRho_ne_zero D o)
    (fun x a => jMap_self D o _ x a) (fun x a => jMap_self D o _ x a) (fun x a => jMap_self D o _ x a)
    (fun x => finite_testV D o x) ?_ k k k
  intro x ξ hξ u h1 _ _
  rw [explT_gmap_symb] at h1
  exact hinj x ξ hξ u h1


set_option maxHeartbeats 800000 in
/-- Vector-field copy of `explT_dist_eq`: `toDistribution (L V) = (toDistribution V) ∘ E.P`. -/
theorem explT_distV_eq (D : G2Datum) {b : ℕ} {r s : ℝ}
    {Op : ((x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) →
      ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (CoordinateSpace 7) (FormFibre b)
      (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (L : HVF D.toSevenManifold r →L[ℝ] HF D.toSevenManifold b s)
    (hL : ∀ V : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold V →
      L (smV D.toSevenManifold r V) = smH D.toSevenManifold b s (fun x => Op (fun y => V y) x))
    (η : HVF D.toSevenManifold r) :
    (formSCP D.toSevenManifold b).toDistribution s (L η) =
      localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((vecSCP D.toSevenManifold).toDistribution r η) := by
  have hsm : ∀ V : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold V →
      (formSCP D.toSevenManifold b).toDistribution s (L (smV D.toSevenManifold r V)) =
        localOperatorDualCLM E.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
          ((vecSCP D.toSevenManifold).toDistribution r (smV D.toSevenManifold r V)) := by
    intro V hV
    have hV' : (fun x => V x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
        SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV
    obtain ⟨hO, hrep⟩ := E.rep (fun x => V x) hV'
    have hOs := (mem_SmF_iff _).1 hO
    rw [hL V hV]
    have m1 := memSobolev_ofVF' V hV r
    have m2 := memSobolev_ofSection D.toSevenManifold (fun x => Op (fun y => V y) x) hOs s
    have t1 : (vecSCP D.toSevenManifold).toDistribution r (smV D.toSevenManifold r V) =
        distOfV D.toSevenManifold V := by
      unfold smV; rw [dif_pos m1]; exact (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev r m1
    have t2 : (formSCP D.toSevenManifold b).toDistribution s
        (smH D.toSevenManifold b s (fun x => Op (fun y => V y) x)) =
        distOf D.toSevenManifold (fun x => Op (fun y => V y) x) := by
      unfold smH; rw [dif_pos m2]; exact (formSCP D.toSevenManifold b).toDistribution_ofMemSobolev s m2
    rw [t1, t2]
    exact hrep
  ext φ
  have hc1 : Continuous fun η : HVF D.toSevenManifold r =>
      (formSCP D.toSevenManifold b).toDistribution s (L η) φ :=
    ((formSCP D.toSevenManifold b).continuous_toDistribution_apply s φ).comp L.continuous
  have hc2 : Continuous fun η : HVF D.toSevenManifold r =>
      localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((vecSCP D.toSevenManifold).toDistribution r η) φ := by
    simp only [localOperatorDualCLM_apply]
    exact (vecSCP D.toSevenManifold).continuous_toDistribution_apply r _
  have hcl := isClosed_eq hc1 hc2
  have hS : {x | ∃ V, SmoothVF D.toSevenManifold V ∧ smV D.toSevenManifold r V = x} ⊆
      {η | (formSCP D.toSevenManifold b).toDistribution s (L η) φ =
        localOperatorDualCLM E.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
          ((vecSCP D.toSevenManifold).toDistribution r η) φ} := by
    rintro _ ⟨V, hV, rfl⟩
    exact congrArg (fun T => T φ) (hsm V hV)
  exact (closure_minimal hS hcl) (smV_dense D.toSevenManifold r η)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
