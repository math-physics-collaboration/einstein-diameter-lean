import EinsteinSmallDiameter.Existence.SolvInstBackOpDT
import EinsteinSmallDiameter.Existence.SolvInstSymbSqModel
import EinsteinSmallDiameter.Existence.ChartSystemAuxSym

/-!
# Backward operators: the manifold symbol of `𝒟_𝖳` is the model symbol

For `w = φ x` and a covector `ξ`, `u ↦ (σ(d)u, -τ₀ σ(d)Θ'u, G₂ σ(d)⋆𝖳u)` equals, up to the factor
`-τ₀` on the second component, `u ↦ ∑ⱼ ξ(eⱼ) symDT w j u` (`csymPhi0 w (ξ ⊗ u)`), so its injectivity
is `sq_symDT_injective`.  Result: `dt_hinj`, the hypothesis of `dtLocalReg`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- `∑ⱼ ξ(eⱼ) coordⱼ = ξ`. -/
theorem bridge_cov_sum (ξ : E7 →L[ℝ] ℝ) :
    ∀ (u : Alt 3), ξ.smulRight u = ∑ j, (ξ (E7.e j)) • (E7.coord j).smulRight u := by
  intro u
  ext v
  have hv := E7.eq_sum_e v
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_smul]

theorem bridge_phi0_sum (w : Alt 3) (ξ : E7 →L[ℝ] ℝ) (u : Alt 3) :
    csymPhi0 w (ξ.smulRight u) = ∑ j, (ξ (E7.e j)) • csymPhi0 w ((E7.coord j).smulRight u) := by
  rw [bridge_cov_sum ξ u]
  let L : (E7 →L[ℝ] Alt 3) →ₗ[ℝ] (Alt 4 × Alt 5 × Alt 1) :=
    { toFun := csymPhi0 w
      map_add' := csymPhi0_add w
      map_smul' := fun c Z => csymPhi0_smul w c Z }
  have h := map_sum L (fun j => (ξ (E7.e j)) • (E7.coord j).smulRight u) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun j _ => L.map_smul _ _)

/-- Injectivity of the covector coefficients: `ξ ≠ 0 → (ξ(eⱼ))ⱼ ≠ 0`. -/
theorem bridge_cov_ne (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) : (fun j => ξ (E7.e j)) ≠ 0 := by
  intro h
  apply hξ
  ext v
  have hv := E7.eq_sum_e v
  have : ∀ j, ξ (E7.e j) = 0 := fun j => congrFun h j
  conv_lhs => rw [hv]
  simp [map_sum, this]

variable (D : G2Datum)

theorem bridge_dSymb_eq (k : ℕ) (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (α : FormBundle D.toSevenManifold k x) :
    dSymb D k x ξ α = (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ :
      (E7 →L[ℝ] Alt k) →L[ℝ] Alt (k + 1)) (ξ.smulRight α) := by
  show sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨dSec D.toSevenManifold k, dSec_mem D.toSevenManifold k⟩ ξ α = _
  rw [symbol_dSec_eq]
  ext v
  rw [castDeg_apply]
  exact (ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge (E := E7) ξ α _).symm

/-- Clean (model-space) form of the pointwise computation. -/
theorem bridge_gc_eq (w : Alt 3) (c : Alt 5) (i : Fin 7) :
    inner2φ w (w.curryLeft (E7.e i)) (-starφ w five_add_two c) =
      csymGc w c 0 0 i := by
  unfold csymGc
  rw [csymS2_apply]
  have : ((0 : Alt 4).curryLeft (E7.e i)) = 0 := by ext v; simp
  rw [this, csym_inner3_zero_left, add_zero]

theorem bridge_sdoG2_eq (x : D.M) (c : Alt 5) :
    sdoG2 D x c = csymVec1 (fun i => csymGc (D.φ x) c 0 0 i) := by
  show basisForm (sdoFG2 (D.φ x) (D.φ x) c) = _
  unfold basisForm csymVec1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact bridge_gc_eq _ c i

theorem bridge_core (w : Alt 3) (hw : IsPositive w) (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (u : Alt 3)
    (h1 : csymAlt3 (ξ.smulRight u) = 0)
    (h2 : csymAlt4 (ξ.smulRight (csymTh w u)) = 0)
    (h3 : csymVec1 (fun i => csymGc w (csymAlt4 (ξ.smulRight (csymS1 w u))) 0 0 i) = 0) : u = 0 := by
  have hz : csymPhi0 w (ξ.smulRight u) = 0 := by
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · have : (csymTh w).comp (ξ.smulRight u) = ξ.smulRight (csymTh w u) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
      show csymAlt4 ((csymTh w).comp (ξ.smulRight u)) = 0
      rw [this]; exact h2
    · have : (csymS1 w).comp (ξ.smulRight u) = ξ.smulRight (csymS1 w u) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
      show csymVec1 (fun i => csymGc w (csymAlt4 ((csymS1 w).comp (ξ.smulRight u))) 0 0 i) = 0
      rw [this]; exact h3
  rw [bridge_phi0_sum] at hz
  have hz' : ∑ j, (ξ (E7.e j)) • symDT w j u = 0 := by
    rw [← hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← csym_symDT_eq hw]; rfl
  refine sq_symDT_injective w hw (fun j => ξ (E7.e j)) (bridge_cov_ne ξ hξ) ?_
  show ∑ j, (ξ (E7.e j)) • symDT w j u = ∑ j, (ξ (E7.e j)) • symDT w j 0
  rw [hz']
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  have : symDT w j 0 = 0 := (csym_symDT_linear hw j).map_zero
  rw [this, smul_zero]

/-- **Injectivity of the stacked manifold symbol of `𝒟_𝖳`** (the hypothesis of `dtLocalReg`). -/
theorem dt_hinj (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (u : FormBundle D.toSevenManifold 3 x) (h1 : dSymb D 3 x ξ u = 0)
    (h2 : (-D.τ₀) • dSymb D 4 x ξ (dThetaL D x u) = 0)
    (h3 : sdoG2 D x (dSymb D 4 x ξ (starL D x (opTL D x u))) = 0) : u = 0 := by
  have h2' : dSymb D 4 x ξ (dThetaL D x u) = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd (neg_eq_zero.1 h) D.τ₀_ne
    · exact h
  have e1 := bridge_dSymb_eq D 3 x ξ u
  have e2 := bridge_dSymb_eq D 4 x ξ (dThetaL D x u)
  have e3 := bridge_dSymb_eq D 4 x ξ (csymS1 (D.φ x) u)
  have hS : starL D x (opTL D x u) = csymS1 (D.φ x) u := (csymS1_apply _ _).symm
  rw [hS] at h3
  have key := (bridge_sdoG2_eq D x (dSymb D 4 x ξ (csymS1 (D.φ x) u))).symm.trans h3
  refine bridge_core (D.φ x) (D.positive x) ξ hξ u (e1.symm.trans h1) (e2.symm.trans h2') ?_
  have e3' : csymAlt4 (ξ.smulRight (csymS1 (D.φ x) u)) = dSymb D 4 x ξ (csymS1 (D.φ x) u) := e3.symm
  exact (congrArg (fun c : Alt 5 => csymVec1 (fun i => csymGc (D.φ x) c 0 0 i)) e3').trans key

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
