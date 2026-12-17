import EinsteinSmallDiameter.Existence.SolvInstBackOpG
import EinsteinSmallDiameter.Elliptic.AbstractScale

/-!
# Backward operators: the Gårding inequality for `𝔤` (`gmap_garding`)

`gmap_garding_main`: `‖W‖_{H¹} ≤ C (‖𝔤W‖_{L²} + ‖W‖_{L²})`.  Closed graph theorem
(`Elliptic.exists_norm_le_of_regularity`) with `X = H¹(TM)`, `Z = H⁰(TM)`, `Y = H⁰(Λ³)`, `Q = (· ∘ 𝔤ᵗ)` on
functionals of tests (product topology), regularity from `gLocalReg`.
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

/-- Injectivity of the symbol of `𝔤` on the manifold. -/
theorem g_hinj (D : G2Datum) (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (hξ : ξ ≠ 0) (v : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (h : dSymb D 2 x ξ (intL D D.φ x v) = 0) : v = 0 := by
  have e := bridge_dSymb_eq D 2 x ξ (intL D D.φ x v)
  exact gm_key (D.φ x) (D.positive x) ξ hξ v (e.symm.trans h)

/-- The distribution of a vector-field class, as a continuous linear map to `ℝ`-valued functionals. -/
noncomputable def gmDistV (D : SevenManifold) (s : ℝ) : HVF D s →L[ℝ] (BundleTest 𝓘(ℝ, CoordinateSpace 7)
    (CoordinateSpace 7 →L[ℝ] ℝ) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) :=
  { toFun := fun u φ => (vecSCP D).toDistribution s u φ
    map_add' := fun u v => by ext φ; simp
    map_smul' := fun c u => by ext φ; simp
    cont := continuous_pi ((vecSCP D).continuous_toDistribution_apply s) }

theorem gmDistV_apply (D : SevenManifold) (s : ℝ) (u : HVF D s) (φ) :
    gmDistV D s u φ = (vecSCP D).toDistribution s u φ := rfl

/-- The distribution of a 3-form class. -/
noncomputable def gmDistF (D : SevenManifold) (b : ℕ) (s : ℝ) : HF D b s →L[ℝ] (BundleTest 𝓘(ℝ, CoordinateSpace 7)
    (FormFibre b →L[ℝ] ℝ) (fun x : D.M => FormBundle D b x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) :=
  { toFun := fun u φ => (formSCP D b).toDistribution s u φ
    map_add' := fun u v => by ext φ; simp
    map_smul' := fun c u => by ext φ; simp
    cont := continuous_pi ((formSCP D b).continuous_toDistribution_apply s) }

theorem gmDistF_apply (D : SevenManifold) (b : ℕ) (s : ℝ) (u : HF D b s) (φ) :
    gmDistF D b s u φ = (formSCP D b).toDistribution s u φ := rfl

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- `T ↦ T ∘ 𝔤ᵗ` on `ℝ`-valued functionals of tests. -/
noncomputable def gmQ : (BundleTest 𝓘(ℝ, CoordinateSpace 7)
      (CoordinateSpace 7 →L[ℝ] ℝ) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) →L[ℝ]
      (BundleTest 𝓘(ℝ, CoordinateSpace 7)
        (FormFibre 3 →L[ℝ] ℝ) (fun x : D.M => FormBundle D.toSevenManifold 3 x →L[ℝ]
          DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) :=
  { toFun := fun T φ => T (localOperatorCLM (explT_gmap D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem) φ)
    map_add' := fun T T' => rfl
    map_smul' := fun c T => rfl
    cont := continuous_pi fun φ => continuous_apply _ }

theorem gmQ_apply (T : BundleTest 𝓘(ℝ, CoordinateSpace 7)
      (CoordinateSpace 7 →L[ℝ] ℝ) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ) (φ) :
    gmQ D o T φ = localOperatorDualCLM (explT_gmap D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem) T φ :=
  by rw [localOperatorDualCLM_apply]; rfl

theorem gm_hreg (O : SolvOps D) (z : HVF D.toSevenManifold 0) (y : HF D.toSevenManifold 3 0)
    (hzy : gmQ D o (gmDistV D.toSevenManifold 0 z) = gmDistF D.toSevenManifold 3 0 y) :
    ∃ x : HVF D.toSevenManifold 1, gmDistV D.toSevenManifold 1 x = gmDistV D.toSevenManifold 0 z := by
  set T := (vecSCP D.toSevenManifold).toDistribution 0 z with hT
  have hdual : localOperatorDualCLM (explT_gmap D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem) T =
      (formSCP D.toSevenManifold 3).toDistribution 0 y := by
    ext φ
    rw [← gmQ_apply]
    exact congrFun hzy φ
  have hmy := (formSCP D.toSevenManifold 3).memSobolev_toDistribution 0 y
  rw [← hdual] at hmy
  have hloc := (formSCP D.toSevenManifold 3).memSobolev_iff_forall_isLocallySobolevAt.1 hmy
  have hm : (vecSCP D.toSevenManifold).MemSobolev 1 T := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    intro x
    exact gLocalReg D o (g_hinj D) (hloc x)
  refine ⟨(vecSCP D.toSevenManifold).ofMemSobolev 1 hm, ?_⟩
  ext φ
  rw [gmDistV_apply, gmDistV_apply, (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev]

theorem gmap_garding_main' (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (O : SolvOps D) :
    ∃ C : ℝ, ∀ W : HVF D.toSevenManifold 1,
      ‖W‖ ≤ C * (‖O.gmap W‖ +
        ‖(vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W‖) := by
  have hiX : Function.Injective (gmDistV D.toSevenManifold 1) := fun u v h =>
    (vecSCP D.toSevenManifold).toDistribution_injective 1 (by
      ext φ
      exact congrFun h φ)
  obtain ⟨C, hC0, hC⟩ := Elliptic.exists_norm_le_of_regularity (gmDistV D.toSevenManifold 1)
    (gmDistV D.toSevenManifold 0) (gmDistF D.toSevenManifold 3 0) (gmQ D o) hiX
    (fun z y hzy => gm_hreg D o O z y hzy)
  refine ⟨C, fun W => ?_⟩
  have e1 : gmDistV D.toSevenManifold 1 W = gmDistV D.toSevenManifold 0
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W) := by
    ext φ
    rw [gmDistV_apply, gmDistV_apply, (vecSCP D.toSevenManifold).toDistribution_inclusion]
  have e2 : gmQ D o (gmDistV D.toSevenManifold 0
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W)) =
      gmDistF D.toSevenManifold 3 0 (O.gmap W) := by
    ext φ
    have hd := explT_distV_eq D (explT_gmap D o) O.gmap (fun V hV => O.gmap_sm V hV) W
    change (gmDistV D.toSevenManifold 0 ((vecSCP D.toSevenManifold).inclusion
      (by norm_num : (0 : ℝ) ≤ 1) W)) (localOperatorCLM (explT_gmap D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem) φ) =
      gmDistF D.toSevenManifold 3 0 (O.gmap W) φ
    rw [gmDistV_apply, (vecSCP D.toSevenManifold).toDistribution_inclusion, gmDistF_apply, hd,
      localOperatorDualCLM_apply]
  have := hC W ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W) (O.gmap W) e1 e2
  linarith [this, mul_comm C (‖O.gmap W‖ + ‖(vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W‖)]

theorem gmap_garding_main (D : G2Datum) (O : SolvOps D) :
    ∃ C : ℝ, ∀ W : HVF D.toSevenManifold 1,
      ‖W‖ ≤ C * (‖O.gmap W‖ +
        ‖(vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W‖) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  exact gmap_garding_main' D o O

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
