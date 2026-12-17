import EinsteinSmallDiameter.Existence.SolvInstBackOpPFinS
import EinsteinSmallDiameter.Existence.SolvInstBackOpGFin

/-!
# Gårding inequality for the Dirac pair `Q_s = (𝔻⁽ˢ⁾, d*)` (`exists_c_diracGard`)

Closed graph (`Elliptic.exists_norm_le_of_regularity`) with `X = H¹(TM) × H¹`, `Z = H⁰(TM) × H⁰`,
`Y = H⁰(Λ¹) × H⁰`, on functionals of tests; regularity from `dirac_localReg_s`
(model: `gmap_garding_main'`).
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

/-- Precomposition `T ↦ T ∘ L` on `ℝ`-valued functions (product topology). -/
noncomputable def dgPre {A B : Type*} (L : A → B) : (B → ℝ) →L[ℝ] (A → ℝ) :=
  { toFun := fun T φ => T (L φ)
    map_add' := fun T T' => rfl
    map_smul' := fun c T => rfl
    cont := continuous_pi fun φ => continuous_apply _ }

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- The test-side Dirac system on pairs of functionals of tests. -/
noncomputable def dgQ (s : ℝ) :
    ((BundleTest 𝓘(ℝ, CoordinateSpace 7)
      (CoordinateSpace 7 →L[ℝ] ℝ) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) ×
     (BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 0 →L[ℝ] ℝ)
      (fun x : D.M => FormBundle D.toSevenManifold 0 x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ)) →L[ℝ]
    ((BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 1 →L[ℝ] ℝ)
      (fun x : D.M => FormBundle D.toSevenManifold 1 x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) ×
     (BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 0 →L[ℝ] ℝ)
      (fun x : D.M => FormBundle D.toSevenManifold 0 x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ)) :=
  (((dgPre (localOperatorCLM (explT_diracVec D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (explT_diracVec D o s).mem))).comp (ContinuousLinearMap.fst ℝ _ _)) +
    ((dgPre (localOperatorCLM (explT_diracFun D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (explT_diracFun D o s).mem))).comp (ContinuousLinearMap.snd ℝ _ _))).prod
    ((dgPre (localOperatorCLM (explT_dstar D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (explT_dstar D o).mem))).comp (ContinuousLinearMap.fst ℝ _ _))


set_option maxHeartbeats 800000 in
/-- Regularity from `L²` at the level of distributions: if `Q_s(T_z) = T_y` with `z ∈ H⁰`,
`y ∈ H⁰`, then `z ∈ H¹` (under injectivity of the stacked symbol). -/
theorem dg_hreg (s : ℝ)
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0)
    (z : HVF D.toSevenManifold 0 × HF D.toSevenManifold 0 0)
    (y : HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0)
    (hzy : dgQ D o s (gmDistV D.toSevenManifold 0 z.1, gmDistF D.toSevenManifold 0 0 z.2) =
      (gmDistF D.toSevenManifold 1 0 y.1, gmDistF D.toSevenManifold 0 0 y.2)) :
    ∃ x : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      (gmDistV D.toSevenManifold 1 x.1, gmDistF D.toSevenManifold 0 1 x.2) =
        (gmDistV D.toSevenManifold 0 z.1, gmDistF D.toSevenManifold 0 0 z.2) := by
  set TA := (vecSCP D.toSevenManifold).toDistribution 0 z.1 with hTA
  set TB := (formSCP D.toSevenManifold 0).toDistribution 0 z.2 with hTB
  have h1 : localOperatorDualCLM (explT_diracVec D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracVec D o s).mem) TA +
      localOperatorDualCLM (explT_diracFun D o s).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracFun D o s).mem) TB =
      (formSCP D.toSevenManifold 1).toDistribution 0 y.1 := by
    ext φ
    have := congrFun (congrArg Prod.fst hzy) φ
    simpa [dgQ, dgPre, localOperatorDualCLM_apply, gmDistV_apply, gmDistF_apply] using this
  have h2 : localOperatorDualCLM (explT_dstar D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dstar D o).mem) TA =
      (formSCP D.toSevenManifold 0).toDistribution 0 y.2 := by
    ext φ
    have := congrFun (congrArg Prod.snd hzy) φ
    simpa [dgQ, dgPre, localOperatorDualCLM_apply, gmDistV_apply, gmDistF_apply] using this
  have m1 := (formSCP D.toSevenManifold 1).memSobolev_toDistribution 0 y.1
  have m2 := (formSCP D.toSevenManifold 0).memSobolev_toDistribution 0 y.2
  rw [← h1] at m1
  rw [← h2] at m2
  have l1 := (formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1 m1
  have l2 := (formSCP D.toSevenManifold 0).memSobolev_iff_forall_isLocallySobolevAt.1 m2
  have hloc := fun x => dirac_localReg_s D o s hI (l1 x) (l2 x)
  have hmA : (vecSCP D.toSevenManifold).MemSobolev 1 TA := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact fun x => (hloc x).1
  have hmB : (formSCP D.toSevenManifold 0).MemSobolev 1 TB := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact fun x => (hloc x).2
  refine ⟨((vecSCP D.toSevenManifold).ofMemSobolev 1 hmA,
    (formSCP D.toSevenManifold 0).ofMemSobolev 1 hmB), ?_⟩
  refine Prod.ext ?_ ?_
  · ext φ
    simp only [gmDistV_apply, (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev]
    try rfl
  · ext φ
    simp only [gmDistF_apply, (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev]
    try rfl

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
