import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvF
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvD2

open scoped ContDiff ComplexConjugate Matrix

/-!
# Smoothness of the Taub-NUT model coefficients (helper file for `coordRiem_close`)
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem ucoord_contDiff (j : Fin 4) : ContDiff ℝ ∞ (fun z : C2 => ucoord j z) := by
  have e : (fun w : C2 => ucoord j w) = ⇑(ucoordCLM j) := funext fun w => (ucoordCLM_apply j w).symm
  rw [e]; exact (ucoordCLM j).contDiff

theorem Tent_contDiffAt (k a : Fin 4) (z : C2) (hz : 0 < sqNorm z) : ContDiffAt ℝ ∞ (fun w => Tent k a w) z := by
  unfold Tent
  have hs : ContDiffAt ℝ ∞ (fun w : C2 => (sqNorm w)⁻¹) z := (sqNorm_contDiff.contDiffAt).inv hz.ne'
  by_cases hk : k = 3
  · simp only [hk, ite_true]
    exact (((contDiffAt_const.mul hs).mul contDiffAt_const).mul (ucoord_contDiff _).contDiffAt)
  · simp only [hk, ite_false]
    exact ((contDiffAt_const.mul contDiffAt_const).mul (ucoord_contDiff _).contDiffAt)

theorem GTN_contDiffAt (z : C2) (hz : 2 < sqNorm z) (a b : Fin 4) :
    ContDiffAt ℝ ∞ (fun w => GTN w a b) z := by
  have h0 : 0 < sqNorm z := by linarith
  have hopen : IsOpen {w : C2 | 2 < sqNorm w} := isOpen_lt continuous_const sqNorm_cont
  have hs : ContDiffAt ℝ ∞ (fun w : C2 => (sqNorm w)⁻¹) z := (sqNorm_contDiff.contDiffAt).inv h0.ne'
  have hV : ContDiffAt ℝ ∞ (fun w => Vfun w) z := by
    have : (fun w => Vfun w) = fun w => 1 - 2 * (sqNorm w)⁻¹ := by
      funext w; unfold Vfun; ring
    rw [this]; exact contDiffAt_const.sub (contDiffAt_const.mul hs)
  have hVne : Vfun z ≠ 0 := by
    unfold Vfun
    have : 2 / sqNorm z < 1 := by rw [div_lt_one h0]; exact hz
    linarith
  have hVi : ContDiffAt ℝ ∞ (fun w => (Vfun w)⁻¹) z := hV.inv hVne
  have hsf : ∀ k, ContDiffAt ℝ ∞ (fun w => sfun k w) z := fun k => by
    unfold sfun
    by_cases hk : k = 3
    · simp only [hk, ite_true]; exact hVi
    · simp only [hk, ite_false]; exact hV
  have hsum : ContDiffAt ℝ ∞ (fun w => ∑ k : Fin 4, Tent k a w * sfun k w * Tent k b w) z :=
    ContDiffAt.sum fun k _ => ((Tent_contDiffAt k a z h0).mul (hsf k)).mul (Tent_contDiffAt k b z h0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact GTN_eq_sum w (by linarith [show (2:ℝ) < sqNorm w from hw]) a b

end EinsteinSmallDiameter.Construction.AHEndAux
