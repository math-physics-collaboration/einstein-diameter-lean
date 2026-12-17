import EinsteinSmallDiameter.Existence.SolvInstBackOpPModel
import EinsteinSmallDiameter.Existence.SolvInstBackOpBridge
import EinsteinSmallDiameter.Existence.SolvInstSymbDirac
import EinsteinSmallDiameter.Existence.SolvInstSymbSymb

/-!
# Backward operators, Dirac pair: the manifold symbol at `s = 0` is the model symbol

`dirac0_hinj`: at `x` and `ξ ≠ 0`, the system `(V, u) ↦ (E₀(σ(d)(ι_Vψ + uφ)), (-⋆)σ(d)⋆V♭)` is injective:
it is `∑ⱼ ξ(eⱼ) symDH φ(x) j` on `(V♭, u)` (`pc_symDH_eq`), injective by `pair_symDH_injective`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- `ξ ⊗ a = ∑ⱼ ξ(eⱼ) coordⱼ ⊗ a`, any target. -/
theorem pbridge_cov_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ξ : E7 →L[ℝ] ℝ) (a : X) :
    ξ.smulRight a = ∑ j, (ξ (E7.e j)) • (E7.coord j).smulRight a := by
  ext v
  have hv := E7.eq_sum_e v
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_smul]

theorem pbridge_symDH_zero (w : Alt 3) (hw : IsPositive w) (j : Fin 7) :
    symDH w j (0 : Alt 1 × Alt 0) = 0 := by
  rw [pc_symDH_eq hw]
  have h1 : pcE1 w (0 : Alt 1 × Alt 0) = 0 := map_zero _
  have h2 : pcS1 w (0 : Alt 1 × Alt 0).1 = 0 := map_zero _
  have e : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X], (E7.coord j).smulRight (0 : X) = 0 :=
    fun {X} _ _ => by ext v; simp
  rw [h1, h2, e, e]
  exact pcPhi_zero w

variable (D : G2Datum)

theorem dirac0_hinj (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x)
    (h1 : diracL D 0 x (dSymb D 3 x ξ (intL D D.ψ x V)) +
      diracL D 0 x (dSymb D 3 x ξ (scalL D x u)) = 0)
    (h2 : negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0) : V = 0 ∧ u = 0 := by
  have hw := D.positive x
  let w : Alt 3 := D.φ x
  let x' : Alt 1 × Alt 0 := (pcFlat w V, u)
  have hE : pcE1 w x' = intL D D.ψ x V + scalL D x u := by
    rw [pcE1_apply]
    show (Theta w).curryLeft (pcSharp w (pcFlat w V)) + (u ![]) • w = _
    have e0 : pcSharp w (pcFlat w V) = V := pcSharp_pcFlat w V
    rw [e0]
    rfl
  let ξ' : E7 →L[ℝ] ℝ := ξ
  have hsum : ∑ j, (ξ' (E7.e j)) • symDH w j x' =
      pcPhi w (ξ'.smulRight (pcE1 w x')) (ξ'.smulRight (pcS1 w x'.1)) := by
    have hw' : IsPositive w := hw
    simp_rw [pc_symDH_eq hw', ← pcPhi_smul]
    rw [pcPhi_sum, ← pbridge_cov_sum ξ' (pcE1 w x'), ← pbridge_cov_sum ξ' (pcS1 w x'.1)]
  have hL : ∀ f : Alt 4, diracL D 0 x f = pcL1 w f := fun f => by
    show (1 - (0 : ℝ)) • sdoR1 D x f + (0 : ℝ) • sdoB1 D x f = pcL1 w f
    rw [sub_zero, one_smul, zero_smul, add_zero]
    rfl
  have hA3 : ∀ Z : Alt 3, csymAlt3 (ξ'.smulRight Z) = dSymb D 3 x ξ Z := fun Z =>
    (bridge_dSymb_eq D 3 x ξ Z).symm
  have hA6 : ∀ Z : Alt 6, pcAlt6 (ξ'.smulRight Z) = dSymb D 6 x ξ Z := fun Z =>
    (bridge_dSymb_eq D 6 x ξ Z).symm
  have hz : ∑ j, (ξ' (E7.e j)) • symDH w j x' = 0 := by
    rw [hsum]
    refine Prod.ext ?_ ?_
    · show pcL1 w (csymAlt3 (ξ'.smulRight (pcE1 w x'))) = 0
      have e1 := hA3 (intL D D.ψ x V + scalL D x u)
      rw [hE, ← hL, e1, map_add, map_add]
      exact h1
    · show -(pcS7 w (pcAlt6 (ξ'.smulRight (pcS1 w x'.1)))) = 0
      have hS1 : pcS1 w x'.1 = starL16 D x (flatL D x V) := by
        show pcS1 w (pcFlat w V) = _
        rw [pcS1_apply]
        rfl
      rw [hS1]
      have e6 := hA6 (starL16 D x (flatL D x V))
      rw [e6]
      have : negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) =
          -(pcS7 w (dSymb D 6 x ξ (starL16 D x (flatL D x V)))) := by
        rw [negStarL70_apply]
        exact congrArg Neg.neg (pcS7_apply w _).symm
      rw [← this]
      exact h2
  have hinj := pair_symDH_injective w hw (fun j => ξ' (E7.e j)) (bridge_cov_ne ξ' hξ)
  have h0 : ∑ j, (ξ' (E7.e j)) • symDH w j (0 : Alt 1 × Alt 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pbridge_symDH_zero w hw j, smul_zero]
  have hx : x' = 0 := hinj (hz.trans h0.symm)
  have hV0 : pcFlat w V = 0 := congrArg Prod.fst hx
  refine ⟨?_, congrArg Prod.snd hx⟩
  have e0 : pcSharp w (pcFlat w V) = V := pcSharp_pcFlat w V
  rw [← e0, hV0]
  exact map_zero (pcSharpL w)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
