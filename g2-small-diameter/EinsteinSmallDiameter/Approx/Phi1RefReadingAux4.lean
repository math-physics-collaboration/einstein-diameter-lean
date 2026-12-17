import EinsteinSmallDiameter.Approx.Phi1RefReadingAux2

/-!
# Phi1RefReadingAux4: the wedge as a bounded bilinear map, algebra of `chartReading`, reading of `λⁱ`
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- left wedge with a fixed form, as a bounded linear map. -/
noncomputable def wedgeL {k : ℕ} (l : ℕ) (a : Alt k) : Alt l →L[ℝ] Alt (k + l) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ContinuousAlternatingMap.wedge a b
      map_add' := fun b b' ↦ ContinuousAlternatingMap.wedge_add_right a b b'
      map_smul' := fun c b ↦ ContinuousAlternatingMap.wedge_smul_right c a b }
    ((((k + l).choose k : ℕ) : ℝ) * ‖a‖) (fun b ↦ ContinuousAlternatingMap.norm_wedge_le a b)

theorem wedgeL_apply {k l : ℕ} (a : Alt k) (b : Alt l) :
    wedgeL l a b = ContinuousAlternatingMap.wedge a b := rfl

theorem wedgeL_norm_le {k l : ℕ} (a : Alt k) :
    ‖wedgeL l a‖ ≤ (((k + l).choose k : ℕ) : ℝ) * ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- right wedge with a fixed form, as a bounded linear map. -/
noncomputable def wedgeR (k : ℕ) {l : ℕ} (b : Alt l) : Alt k →L[ℝ] Alt (k + l) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ContinuousAlternatingMap.wedge a b
      map_add' := fun a a' ↦ ContinuousAlternatingMap.wedge_add_left a a' b
      map_smul' := fun c a ↦ ContinuousAlternatingMap.wedge_smul_left c a b }
    ((((k + l).choose k : ℕ) : ℝ) * ‖b‖) (fun a ↦ by
      have := ContinuousAlternatingMap.norm_wedge_le a b
      calc ‖ContinuousAlternatingMap.wedge a b‖ ≤ (((k + l).choose k : ℕ) : ℝ) * ‖a‖ * ‖b‖ := this
        _ = _ := by ring)

theorem wedgeR_apply {k l : ℕ} (a : Alt k) (b : Alt l) :
    wedgeR k b a = ContinuousAlternatingMap.wedge a b := rfl

theorem wedgeR_norm_le {k l : ℕ} (b : Alt l) :
    ‖wedgeR k b‖ ≤ (((k + l).choose k : ℕ) : ℝ) * ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

section Algebra
variable {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]

theorem chartReading_add {k : ℕ} (Ψ : E7 → X) (a b : TauCeti.RoughForm 𝓘₇ X ℝ k) (p : E7) :
    chartReading Ψ (a + b) p = chartReading Ψ a p + chartReading Ψ b p := by
  unfold chartReading
  ext v
  rfl

theorem chartReading_smul {k : ℕ} (Ψ : E7 → X) (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ X ℝ k) (p : E7) :
    chartReading Ψ (c • a) p = c • chartReading Ψ a p := by
  unfold chartReading
  ext v
  rfl

theorem atPoint_add' {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ X ℝ k) (x : X) :
    atPoint (a + b) x = atPoint a x + atPoint b x := rfl

theorem atPoint_smul' {k : ℕ} (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ X ℝ k) (x : X) :
    atPoint (c • a) x = c • atPoint a x := rfl

theorem rough_wedge_apply {k l : ℕ} (a : TauCeti.RoughForm 𝓘₇ X ℝ k) (b : TauCeti.RoughForm 𝓘₇ X ℝ l) (x : X) :
    atPoint (TauCeti.RoughForm.wedge a b) x = ContinuousAlternatingMap.wedge (atPoint a x) (atPoint b x) :=
  TauCeti.RoughForm.wedgeWith_apply' (ContinuousLinearMap.mul ℝ ℝ) a b x

theorem chartReading_eq' {k : ℕ} (Ψ : E7 → X) (u : TauCeti.RoughForm 𝓘₇ X ℝ k) (p : E7) :
    chartReading Ψ u p = (atPoint u (Ψ p)).compContinuousLinearMap
      (show E7 →L[ℝ] E7 from mfderiv 𝓘₇ 𝓘₇ Ψ p) := rfl

theorem chartReading_wedge {k l : ℕ} (Ψ : E7 → X) (a : TauCeti.RoughForm 𝓘₇ X ℝ k)
    (b : TauCeti.RoughForm 𝓘₇ X ℝ l) (p : E7) :
    chartReading Ψ (TauCeti.RoughForm.wedge a b) p =
      ContinuousAlternatingMap.wedge (chartReading Ψ a p) (chartReading Ψ b p) := by
  rw [chartReading_eq', chartReading_eq', chartReading_eq', rough_wedge_apply]
  exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap _ _ _).symm

end Algebra

end Phi1RR2
end Approx
end EinsteinSmallDiameter
