import EinsteinSmallDiameter.Existence.SolvInstBackOpPPert
import EinsteinSmallDiameter.Existence.SolvInstBackOpPBridge

/-!
# Backward operators, Dirac pair: the manifold symbol of `𝔻⁽ˢ⁾` under smallness of `T₁`

`diracS_hinj`: there is a universal `c > 0` such that if `|T₁(x)|_{g_φ} ≤ c|τ₀|` and `s ∈ [0,1]`, the stacked
manifold symbol `(V, u) ↦ (E_s σ(d)(ι_Vψ + uφ), (-⋆)σ(d)⋆V♭)` is injective at every `ξ ≠ 0`
(`diracL D s x = R_Θ + s τ₀⁻¹ B(T₁)`, then `symT_inj_general`).
-/

open scoped Manifold ContDiff
open Bundle TauCeti Set

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

theorem formNorm_smul_aux (w : Alt 3) (c : ℝ) (η : Alt 4) : formNorm w (c • η) = |c| * formNorm w η := by
  unfold formNorm
  rw [pert_pullAlt_smul, norm_smul, Real.norm_eq_abs]

theorem alt_aux1 (s τ : ℝ) (hτ : τ⁻¹ * τ = 1) (R B : Alt 1) :
    (1 - s) • R + s • (τ⁻¹ • (B + τ • R)) = R + s • (τ⁻¹ • B) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- `φ x` as an element of `Λ³(ℝ⁷)`. -/
noncomputable abbrev wA (x : D.M) : Alt 3 := D.φ x

/-- `T₁ x` as an element of `Λ⁴(ℝ⁷)`. -/
noncomputable abbrev T1A (x : D.M) : Alt 4 := D.T₁ x

/-- `E_s = R_Θ + s τ₀⁻¹ B(T₁)` pointwise. -/
theorem diracL_eq_small (s : ℝ) (x : D.M) (f : Alt 4) :
    diracL D s x f = pcL1 (wA D x) f + s • pcnT (wA D x) (D.τ₀⁻¹ • T1A D x) f := by
  have hd : (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x : Alt 4) =
      T1A D x + D.τ₀ • Theta (wA D x) := by
    have : T1A D x = (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x : Alt 4) -
        D.τ₀ • Theta (wA D x) := rfl
    rw [this]; abel
  show ((1 - s) • (sdoR1 D x f : Alt 1) + s • (sdoB1 D x f : Alt 1) : Alt 1) = _
  have hB : sdoB1 D x f = D.τ₀⁻¹ • (sdoRatB44 (wA D x) (T1A D x) f +
      D.τ₀ • sdoRatB44 (wA D x) (Theta (wA D x)) f) := by
    show D.τ₀⁻¹ • sdoRatB44 (wA D x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) f = _
    rw [hd]
    have hin : sdoRatB44 (wA D x) (T1A D x + D.τ₀ • Theta (wA D x)) f =
        sdoRatB44 (wA D x) (T1A D x) f + D.τ₀ • sdoRatB44 (wA D x) (Theta (wA D x)) f := by
      show sdoRatA44 (wA D x) f (T1A D x + D.τ₀ • Theta (wA D x)) =
        sdoRatA44 (wA D x) f (T1A D x) + D.τ₀ • sdoRatA44 (wA D x) f (Theta (wA D x))
      rw [map_add, map_smul]
    rw [hin]
  have hT : pcnT (wA D x) (D.τ₀⁻¹ • T1A D x) f = D.τ₀⁻¹ • sdoRatB44 (wA D x) (T1A D x) f := by
    rw [pcnT_eq_sdo]
    show sdoRatA44 (wA D x) f (D.τ₀⁻¹ • T1A D x) = _
    rw [map_smul]
    rfl
  have hR : sdoR1 D x f = pcL1 (wA D x) f := rfl
  have hR' : sdoRatB44 (wA D x) (Theta (wA D x)) f = pcL1 (wA D x) f := rfl
  rw [hB, hT, hR, hR']
  exact alt_aux1 s D.τ₀ (inv_mul_cancel₀ D.τ₀_ne) _ _

set_option maxHeartbeats 800000 in
/-- **Injectivity of the stacked manifold symbol of `(𝔻⁽ˢ⁾, d*)` for small torsion.** -/
theorem diracS_hinj : ∃ c : ℝ, 0 < c ∧ ∀ (D : G2Datum) (x : D.M) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
    formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀| →
    ∀ (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
    ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
    diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
      diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
    negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0 := by
  obtain ⟨c, hc, hI⟩ := symT_inj_general
  refine ⟨c, hc, fun D x s hs hsm ξ hξ V u h1 h2 => ?_⟩
  have hw := D.positive x
  let w : Alt 3 := D.φ x
  let T : Alt 4 := D.τ₀⁻¹ • (T1A D x)
  have hTn : formNorm w T ≤ c := by
    show formNorm w (D.τ₀⁻¹ • (T1A D x)) ≤ c
    rw [formNorm_smul_aux, abs_inv]
    have hτ : 0 < |D.τ₀| := abs_pos.2 D.τ₀_ne
    have : formNorm w (T1A D x) ≤ c * |D.τ₀| := hsm
    calc |D.τ₀|⁻¹ * formNorm w (T1A D x) ≤ |D.τ₀|⁻¹ * (c * |D.τ₀|) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hτ.le)
      _ = c := by field_simp
  let x' : Alt 1 × Alt 0 := (pcFlat w V, u)
  have hE : pcE1 w x' = intL D D.ψ x V + scalL D x u := by
    rw [pcE1_apply]
    show (Theta w).curryLeft (pcSharp w (pcFlat w V)) + (u ![]) • w = _
    have e0 : pcSharp w (pcFlat w V) = V := pcSharp_pcFlat w V
    rw [e0]
    rfl
  let ξ' : E7 →L[ℝ] ℝ := ξ
  have hA3 : ∀ Z : Alt 3, csymAlt3 (ξ'.smulRight Z) = dSymb D 3 x ξ Z := fun Z =>
    (bridge_dSymb_eq D 3 x ξ Z).symm
  have hA6 : ∀ Z : Alt 6, pcAlt6 (ξ'.smulRight Z) = dSymb D 6 x ξ Z := fun Z =>
    (bridge_dSymb_eq D 6 x ξ Z).symm
  have hz : symT w T s ξ' x' = 0 := by
    refine Prod.ext ?_ ?_
    · show pcL1 w (csymAlt3 (ξ'.smulRight (pcE1 w x'))) +
          s • pcnT w T (csymAlt3 (ξ'.smulRight (pcE1 w x'))) = 0
      have e1 := hA3 (intL D D.ψ x V + scalL D x u)
      rw [hE, e1]
      refine (diracL_eq_small D s x _).symm.trans ?_
      rw [map_add, map_add]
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
  have hx : x' = 0 := hI w hw T hTn s hs ξ' hξ x' hz
  have hV0 : pcFlat w V = 0 := congrArg Prod.fst hx
  refine ⟨?_, congrArg Prod.snd hx⟩
  have e0 : pcSharp w (pcFlat w V) = V := pcSharp_pcFlat w V
  rw [← e0, hV0]
  exact map_zero (pcSharpL w)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
