import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux20

/-!
# `step3_R_est`, auxiliary file 11: the integration-by-parts identity `⟪ζ, w - u⟫ = ⟪Pζ, v₁ + d*v₂⟫`

`LM.ibp_main`: `u ∈ H¹(Λ³)` with `⟪𝒟u, 𝒟σ⟫ + ⟪u, σ⟫ = ⟪w, σ⟫` for all `σ ∈ H¹`, and `v₁, v₂, v₃ ∈ H¹` with
`v = 𝒟u` in `L²`; then for `ζ ∈ 𝒮²` with weak derivative `g`:
`⟪ζ, w - u⟫ = ⟪g - τ₀Θ'ζ, v₁ + d*v₂⟫`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open SolvOpsAux

variable {D : G2Datum} (O : SolvOps D)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem ibp_main
    (Dst4 : HF D.toSevenManifold 4 1 →L[ℝ] L2F D 3)
    (hD4 : ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
      Dst4 (smH D.toSevenManifold 4 1 χ) = smL D 3 (cdf D (k := 3) (l := 3) (by norm_num) χ))
    (Dst5 : HF D.toSevenManifold 5 1 →L[ℝ] L2F D 4)
    (hD5 : ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 5, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
      Dst5 (smH D.toSevenManifold 5 1 χ) = smL D 4 (cdf D (k := 4) (l := 2) (by norm_num) χ))
    (K : HF D.toSevenManifold 1 1 →L[ℝ] L2F D 3)
    (hK : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      K (smH D.toSevenManifold 1 1 (flatφ D.φ Z)) = smL D 3 (D.gaugeMap Z))
    (w : L2F D 3) (u : HF D.toSevenManifold 3 1)
    (v₁ : HF D.toSevenManifold 4 1) (v₂ : HF D.toSevenManifold 5 1) (v₃ : HF D.toSevenManifold 1 1)
    (h1 : incLk D 4 v₁ = toL2 D 4 (O.P u)) (h2 : incLk D 5 v₂ = toL2 D 5 (O.dP u))
    (h3 : incLk D 1 v₃ = toL2 D 1 (O.gauge u))
    (hlm : ∀ σ : HF D.toSevenManifold 3 1,
      ⟪toL2 D 4 (O.P u), toL2 D 4 (O.P σ)⟫ + ⟪toL2 D 5 (O.dP u), toL2 D 5 (O.dP σ)⟫ +
        ⟪toL2 D 1 (O.gauge u), toL2 D 1 (O.gauge σ)⟫ + ⟪incLk D 3 u, incLk D 3 σ⟫ = ⟪w, incLk D 3 σ⟫)
    (ζ : L2F D 3) (g : L2F D 4) (hζ : ζ ∈ Sig D)
    (hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫) :
    ⟪ζ, w - incLk D 3 u⟫ = ⟪g - D.τ₀ • thetaL2F D ζ, incLk D 4 v₁ + Dst5 v₂⟫ := by
  let Tt : L2F D 4 →L[ℝ] L2F D 3 := ContinuousLinearMap.adjoint (thetaL2F D)
  have hTt : ∀ (a : L2F D 3) (b : L2F D 4), ⟪a, Tt b⟫ = ⟪thetaL2F D a, b⟫ :=
    fun a b => ContinuousLinearMap.adjoint_inner_right (thetaL2F D) a b
  let N : L2F D 3 := Dst4 v₁ - D.τ₀ • Tt (incLk D 4 v₁) - D.τ₀ • Tt (Dst5 v₂) + K v₃
  have hcN : w - incLk D 3 u = N := by
    have hz : ∀ σ : HF D.toSevenManifold 3 1, ⟪w - incLk D 3 u - N, incLk D 3 σ⟫ = 0 := by
      intro σ
      have hl := hlm σ
      rw [← h1, ← h2, ← h3] at hl
      have eA := ibpA O Dst4 hD4 σ v₁
      have eB := ibpB O Dst5 hD5 σ v₂
      have eC := ibpC O Dst5 hD5 σ v₂
      have eG := gauge_adj_K O K hK σ v₃
      have hd : dOp O σ = toL2 D 4 (O.P σ) + D.τ₀ • thetaL2F D (incLk D 3 σ) := rfl
      rw [hd] at eA eC
      have eG' : ⟪incLk D 3 σ, K v₃⟫ = ⟪toL2 D 1 (O.gauge σ), incLk D 1 v₃⟫ := eG
      have hl2 : ⟪w - incLk D 3 u, incLk D 3 σ⟫ = ⟪incLk D 4 v₁, toL2 D 4 (O.P σ)⟫ +
          ⟪incLk D 5 v₂, toL2 D 5 (O.dP σ)⟫ + ⟪incLk D 1 v₃, toL2 D 1 (O.gauge σ)⟫ := by
        rw [inner_sub_left]; linarith
      have f1 : ∀ b : L2F D 4, ⟪Tt b, incLk D 3 σ⟫ = ⟪thetaL2F D (incLk D 3 σ), b⟫ := fun b => by
        rw [real_inner_comm, hTt]
      have n1 : ⟪N, incLk D 3 σ⟫ = ⟪Dst4 v₁, incLk D 3 σ⟫ -
          D.τ₀ * ⟪thetaL2F D (incLk D 3 σ), incLk D 4 v₁⟫ -
          D.τ₀ * ⟪thetaL2F D (incLk D 3 σ), Dst5 v₂⟫ + ⟪K v₃, incLk D 3 σ⟫ := by
        simp only [N, inner_add_left, inner_sub_left, real_inner_smul_left, f1]
      simp only [inner_add_left, real_inner_smul_left] at eA eC
      have c1 := real_inner_comm (toL2 D 4 (O.P σ)) (incLk D 4 v₁)
      have c2 := real_inner_comm (toL2 D 5 (O.dP σ)) (incLk D 5 v₂)
      have c3 := real_inner_comm (toL2 D 1 (O.gauge σ)) (incLk D 1 v₃)
      have c4 := real_inner_comm (incLk D 3 σ) (Dst4 v₁)
      have c5 := real_inner_comm (incLk D 3 σ) (K v₃)
      rw [inner_sub_left, hl2, n1]
      linarith
    have h0 : w - incLk D 3 u - N = 0 := by
      apply GrpE.eq_zero_of_smL_orth
      intro w' hw'
      have := hz (smH D.toSevenManifold 3 1 w')
      rw [incLk_smooth 3 w' hw'] at this
      exact this
    exact sub_eq_zero.mp h0
  rw [hcN]
  have e1 := ibpE1 Dst4 hD4 ζ g hE v₁
  have e2 := ibpE2 Dst5 hD5 ζ g hE v₂
  have e3 := orth_K K hK ζ hζ v₃
  simp only [N, inner_add_right, inner_sub_right, inner_sub_left, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, hTt]
  linarith

end LM
end Existence
end EinsteinSmallDiameter
