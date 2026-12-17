import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.Existence.G2Frame
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# `ChartNormMetric`: the Gram operator `Sm(w)` of a positive 3-form, smooth, `GL(7)`-covariant
-/

open scoped ContDiff InnerProductSpace
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Existence G2

/-- The adjoint as a continuous linear map on `End(ℝ⁷)` (real scalars: no conjugation). -/
noncomputable def adjL : (E7 →L[ℝ] E7) →L[ℝ] (E7 →L[ℝ] E7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ]; simp }

theorem adjL_apply (A : E7 →L[ℝ] E7) : adjL A = ContinuousLinearMap.adjoint A := rfl

/-- The Gram operator `Sm(w) = A^† A` for a frame `A` of `w`: `⟪u, Sm w v⟫ = g_w(u,v)`. -/
noncomputable def Sm (w : Alt 3) : E7 →L[ℝ] E7 :=
  (ContinuousLinearMap.adjoint (frame w : E7 →L[ℝ] E7)).comp (frame w : E7 →L[ℝ] E7)

theorem Sm_inner (w : Alt 3) (u v : E7) :
    ⟪u, Sm w v⟫_ℝ = ⟪(frame w : E7 →L[ℝ] E7) u, (frame w : E7 →L[ℝ] E7) v⟫_ℝ := by
  unfold Sm
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem Sm_selfAdjoint (w : Alt 3) (u v : E7) : ⟪u, Sm w v⟫_ℝ = ⟪Sm w u, v⟫_ℝ := by
  rw [Sm_inner, real_inner_comm v (Sm w u), Sm_inner, real_inner_comm]

theorem Sm_eq {w : Alt 3} {A : E7 ≃L[ℝ] E7} (hw : w = pullAlt (A : E7 →L[ℝ] E7) stdPhi) (u v : E7) :
    ⟪u, Sm w v⟫_ℝ = ⟪A u, A v⟫_ℝ := by
  subst hw
  have hn : ∀ x : E7, ‖(frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 →L[ℝ] E7) x‖ = ‖A x‖ := fun x =>
    norm_frame_apply_eq A x
  rw [Sm_inner]
  have key : ∀ x y : E7, ⟪x, y⟫_ℝ = (‖x + y‖ * ‖x + y‖ - ‖x‖ * ‖x‖ - ‖y‖ * ‖y‖) / 2 :=
    fun x y => real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y
  rw [key, key (A u) (A v)]
  have h1 := hn (u + v)
  have h2 := hn u
  have h3 := hn v
  simp only [map_add] at h1
  rw [h1, h2, h3]

theorem Sm_cov {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (u v : E7) :
    ⟪u, Sm (pullAlt (B : E7 →L[ℝ] E7) w) v⟫_ℝ = ⟪B u, Sm w (B v)⟫_ℝ := by
  obtain ⟨A, rfl⟩ := hw
  have hc : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [hc, Sm_eq rfl, Sm_eq rfl]
  rfl

theorem Sm_eq_adj {w : Alt 3} {A : E7 ≃L[ℝ] E7} (hw : w = pullAlt (A : E7 →L[ℝ] E7) stdPhi) :
    Sm w = (ContinuousLinearMap.adjoint (A : E7 →L[ℝ] E7)).comp (A : E7 →L[ℝ] E7) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun u => ?_
  rw [Sm_eq hw]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem contDiffOn_Sm : ContDiffOn ℝ ∞ Sm {w : Alt 3 | IsPositive w} := by
  refine contDiffOn_of_locally_contDiffOn (fun w₀ h₀ => ?_)
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame h₀
  obtain ⟨V, hVU, hVo, hw₀V⟩ := _root_.mem_nhds_iff.mp hU
  refine ⟨V, hVo, hw₀V, ?_⟩
  have hsmooth : ContDiffOn ℝ ∞ (fun w => (adjL (F w)).comp (F w)) V := by
    have h1 : ContDiffOn ℝ ∞ (fun w => adjL (F w)) V := adjL.contDiff.comp_contDiffOn (hF.mono hVU)
    exact (ContinuousLinearMap.compL ℝ E7 E7 E7).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (h1.prodMk (hF.mono hVU))
  refine (hsmooth.mono Set.inter_subset_right).congr (fun w hw => ?_)
  obtain ⟨A, hA, hwA⟩ := hFw w (hVU hw.2)
  rw [← hA]
  exact Sm_eq_adj hwA

end ChartNorm
end Approx
end EinsteinSmallDiameter
