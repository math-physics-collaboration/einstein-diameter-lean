import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux4
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux6b
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux8
import EinsteinSmallDiameter.Existence.SolvInstOpsAux9

/-!
# Helpers (7): `reg_v_step`

Pointwise: `B₁ = P₁ + τ₀⁻¹ A₂` (`sdoB1_eq`, from the antisymmetry `ι_Z a ∧ b = -ι_Z b ∧ a` of `Aux6`).
Operator level: `(𝔻⁽⁰⁾w) = B(μw, 0) - τ₀⁻¹ A₂(μw)`; then the weak equation of the ellipticity lemma for `𝔻^(t)`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open SolvOpsAux

variable {D : G2Datum} (O : SolvOps D)

/-- Pointwise antisymmetry of `F44` (`ι_Z a ∧ b = - ι_Z b ∧ a`, `leib44`). -/
theorem F44_antisym (w : Alt 3) (a b : Alt 4) (Z : E7) : sdoF44 w a b Z = - sdoF44 w b a Z := by
  have hsum : sdoW44 (sdoCLL 3 a Z) b + sdoW44 (sdoCLL 3 b Z) a = 0 := by
    ext v
    have h := leib44_aux a b Z v
    rw [sdoW44_raw_apply, sdoW44_raw_apply] at h
    rw [ContinuousAlternatingMap.add_apply]
    exact h
  unfold sdoF44
  rw [eq_neg_iff_add_eq_zero, ← sdo_topRatio_add, hsum]
  unfold topRatio
  simp

theorem sdoB1_algmod {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : ℝ) (hτ : τ ≠ 0) (X Y Z : V)
    (hX : X = -Z) : τ⁻¹ • (X + τ • Y) = Y + τ⁻¹ • (-Z) := by
  subst hX
  rw [smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul, add_comm]

/-- Pure-`Alt` algebra of `B₁ = P₁ + τ₀⁻¹ A₂` (`dφ = T₁ + τ₀ ψ` and the antisymmetry). -/
theorem sdoB1_alt (w : Alt 3) (T ψ dφ : Alt 4) (τ : ℝ) (hτ : τ ≠ 0) (hd : dφ = T + τ • ψ)
    (μ : Alt 4) :
    (τ⁻¹ • sdoRatB44 w dφ) μ = sdoRatB44 w ψ μ + τ⁻¹ • (-(sdoRatA44 w T)) μ := by
  have anti : sdoRatA44 w μ T = - sdoRatA44 w T μ := by
    have h1 : sdoRatA44 w μ T = basisForm (sdoF44 w T μ) := sdoRatA44_apply w T μ
    have h2 : sdoRatA44 w T μ = basisForm (sdoF44 w μ T) := sdoRatA44_apply w μ T
    have h3 : sdoF44 w T μ = fun Z => -(sdoF44 w μ T Z) := funext fun Z => F44_antisym w T μ Z
    rw [h1, h2, h3, sdo_basisForm_neg]
  have hL : (τ⁻¹ • sdoRatB44 w dφ) μ = τ⁻¹ • sdoRatB44 w dφ μ := rfl
  have hR : (-(sdoRatA44 w T)) μ = -(sdoRatA44 w T μ) := rfl
  have e1 : sdoRatB44 w dφ μ = sdoRatA44 w μ dφ := rfl
  have e2 : sdoRatB44 w ψ μ = sdoRatA44 w μ ψ := rfl
  rw [hL, hR, e1, e2, hd, map_add, map_smul, anti, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul,
    add_comm]

set_option maxRecDepth 200000 in
/-- `B₁ = P₁ + τ₀⁻¹ A₂` pointwise. -/
theorem sdoB1_eq (x : D.M) (μ : FormBundle D.toSevenManifold 4 x) :
    @Eq (SdoFib D x 1) (sdoB1 D x μ) (sdoP1 D x μ + D.τ₀⁻¹ • sdoA2 D x μ) := by
  have hd' : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial D.M ℝ x)
      (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial D.M ℝ x)
        (atPoint (k := 4) D.T₁ x + D.τ₀ • Theta (D.φ x))) := SolvJetAux.noetherAux_keyA _ _ _
  simp only [sdoB1, sdoP1, sdoA2]
  exact sdoB1_alt (atPoint (k := 3) D.φ x) (atPoint (k := 4) D.T₁ x) (atPoint (k := 4) D.ψ x)
    (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) D.τ₀ D.τ₀_ne hd' μ

end GrpF
end Existence
end EinsteinSmallDiameter
