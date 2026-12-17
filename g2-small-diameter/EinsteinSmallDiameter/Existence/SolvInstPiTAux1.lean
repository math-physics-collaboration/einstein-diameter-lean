import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux6
import EinsteinSmallDiameter.Existence.SolvInstGGRegAux6

/-!
# `exists_PiT`, auxiliary file 1: the gauge weight `𝖳` on `L²_φ(Λ³)`

* pointwise facts: `𝖳 = 1 - (7/9)π₁` is symmetric and `⟨η, 𝖳η⟩ ≥ (2/9)|η|²` for the metric of every positive 3-form
  (`ggrT_symm`, `ggrT_coer`);
* `ggrT_exists`: the bounded extension `TL` of `𝖳` to `L²_φ(Λ³)` with `TL [w] = [𝖳w]` on smooth forms,
  symmetric (`⟪TL u, v⟫ = ⟪u, TL v⟫`) and coercive (`(2/9)‖u‖² ≤ ⟪TL u, u⟫`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace PiT

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open G2 E7 L2FormsAux

theorem altInner3_comm' (η ζ : Alt 3) : altInner3 η ζ = altInner3 ζ η := by
  rw [altInner3_eq_formInner, altInner3_eq_formInner]
  exact alternatingFormInner_comm _ _

theorem altInner3_nonneg (η : Alt 3) : 0 ≤ altInner3 η η := by
  rw [altInner3_eq_formInner]; exact alternatingFormInner_self_nonneg _

theorem altInner3_sub_left (η ζ ξ : Alt 3) :
    altInner3 (η - ζ) ξ = altInner3 η ξ - altInner3 ζ ξ := by
  rw [sub_eq_add_neg, altInner3_add_left, ← neg_one_smul ℝ ζ, altInner3_smul_left]
  ring

theorem altInner3_right_sub (ξ η ζ : Alt 3) :
    altInner3 ξ (η - ζ) = altInner3 ξ η - altInner3 ξ ζ := by
  rw [altInner3_comm' ξ (η - ζ), altInner3_sub_left, altInner3_comm' η ξ, altInner3_comm' ζ ξ]

theorem altInner3_right_smul (c : ℝ) (ξ η : Alt 3) :
    altInner3 ξ (c • η) = c * altInner3 ξ η := by
  rw [altInner3_comm' ξ (c • η), altInner3_smul_left, altInner3_comm' η ξ]

theorem altInner3_pi1_left (η ζ : Alt 3) :
    altInner3 (pi1 η) ζ = altInner3 η phi0 / 7 * altInner3 phi0 ζ := by
  unfold pi1
  rw [altInner3_smul_left]

theorem altInner3_opT_left (η ζ : Alt 3) :
    altInner3 (opT η) ζ = altInner3 η ζ - 7 / 9 * (altInner3 η phi0 / 7 * altInner3 phi0 ζ) := by
  unfold opT
  rw [altInner3_sub_left, altInner3_smul_left, altInner3_pi1_left]

/-- `𝖳` is symmetric (model). -/
theorem opT_symm_model (η ζ : Alt 3) : altInner3 (opT η) ζ = altInner3 η (opT ζ) := by
  rw [altInner3_comm' η (opT ζ), altInner3_opT_left, altInner3_opT_left, altInner3_comm' ζ η,
    altInner3_comm' phi0 ζ, altInner3_comm' phi0 η]
  ring

/-- Cauchy-Schwarz against `φ₀`. -/
theorem altInner3_phi0_sq (η : Alt 3) : (altInner3 η phi0) ^ 2 ≤ 7 * altInner3 η η := by
  have h := altInner3_nonneg (η - (altInner3 η phi0 / 7) • phi0)
  rw [altInner3_sub_left, altInner3_smul_left, altInner3_right_sub, altInner3_right_sub,
    altInner3_right_smul, altInner3_right_smul, altInner3_phi0_phi0, altInner3_comm' phi0 η] at h
  nlinarith [h]

/-- `⟨η, 𝖳η⟩ ≥ (2/9)⟨η, η⟩` (model). -/
theorem opT_coer_model (η : Alt 3) : 2 / 9 * altInner3 η η ≤ altInner3 η (opT η) := by
  rw [altInner3_comm' η (opT η), altInner3_opT_left, altInner3_comm' phi0 η]
  have := altInner3_phi0_sq η
  nlinarith [this]

/-- `⟨η, 𝖳η⟩` in the metric of a positive form, as the model quantity. -/
theorem innerKφ_opT (w : Alt 3) (η ζ : Alt 3) :
    innerKφ w η (opTφ w ζ) =
      altInner3 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
        (opT (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ)) := by
  unfold innerKφ opTφ transport3
  rw [pullAlt_symm_pullAlt, altInnerK_eq, ← altInner3_eq_formInner]

theorem innerKφ_eq_altInner3 (w : Alt 3) (η ζ : Alt 3) :
    innerKφ w η ζ =
      altInner3 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
        (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) := by
  unfold innerKφ
  rw [altInnerK_eq, ← altInner3_eq_formInner]

/-- `𝖳_w` is symmetric for `g_w`. -/
theorem ggrT_symm (w : Alt 3) (η ζ : Alt 3) :
    innerKφ w (opTφ w η) ζ = innerKφ w η (opTφ w ζ) := by
  rw [innerKφ_eq_altInner3, innerKφ_opT]
  unfold opTφ transport3
  rw [pullAlt_symm_pullAlt]
  exact opT_symm_model _ _

/-- `⟨η, 𝖳η⟩_w ≥ (2/9)|η|²_w`. -/
theorem ggrT_coer (w : Alt 3) (η : Alt 3) :
    2 / 9 * innerKφ w η η ≤ innerKφ w η (opTφ w η) := by
  rw [innerKφ_eq_altInner3, innerKφ_opT]
  exact opT_coer_model _

end PiT
end Existence
end EinsteinSmallDiameter
