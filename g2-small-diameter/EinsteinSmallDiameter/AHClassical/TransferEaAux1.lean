import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Part 1: lemma E15 (`Iop_spec`) and lemma E0 (`xiFlatR_smooth`)
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEaAux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

theorem Iop_spec {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace 𝓘₄ y) :
    β ![u, v] = @inner ℝ (TangentSpace 𝓘₄ y) _ (Iop Q β u) v := by
  set e := stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y) with he
  have hv : v = ∑ b, @inner ℝ (TangentSpace 𝓘₄ y) _ (e b) v • e b := (e.sum_repr' v).symm
  let L : TangentSpace 𝓘₄ y →L[ℝ] ℝ := β.toContinuousMultilinearMap.toContinuousLinearMap ![u, 0] 1
  have hL : ∀ w, L w = β ![u, w] := by
    intro w
    have hu : Function.update ![u, 0] 1 w = ![u, w] := by
      funext i; fin_cases i <;> simp
    show β.toContinuousMultilinearMap (Function.update ![u, 0] 1 w) = _
    rw [hu]; rfl
  have h1 : β ![u, v] = ∑ b, @inner ℝ (TangentSpace 𝓘₄ y) _ (e b) v * β ![u, e b] := by
    rw [← hL]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hL, smul_eq_mul]
  rw [h1]
  unfold Iop
  rw [sum_apply, sum_inner]
  apply Finset.sum_congr rfl; intro b _
  simp only [ContinuousLinearMap.smulRight_apply, inner_smul_left]
  have : (β.toContinuousMultilinearMap.toContinuousLinearMap ![0, e b] 0) u = β ![u, e b] := by
    have hu : Function.update ![0, e b] 0 u = ![u, e b] := by
      funext i; fin_cases i <;> simp
    show β.toContinuousMultilinearMap (Function.update ![0, e b] 0 u) = _
    rw [hu]; rfl
  rw [this, mul_comm]
  rfl

end EinsteinSmallDiameter.AHClassical.TransferEaAux1
