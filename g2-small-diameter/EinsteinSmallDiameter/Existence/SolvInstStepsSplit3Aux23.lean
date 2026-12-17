import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux14
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux16
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux17
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux21
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux22

/-!
# `step3_R_est`, auxiliary file 12: the estimate `‖ζ‖ ≤ C‖Pζ‖ + ‖Rζ‖`, abstract in the domain

`LM.R_est_core` (from the Gårding inequality `DGard O`): for a normed space `X` with bounded `ζL : X → L²(Λ³)`,
`gL : X → L²(Λ⁴)` such that `ζL x ∈ 𝒮²` and `gL x = d(ζL x)` weakly, there are a compact `Rc : X → L²(Λ³)` and `C` with
`‖ζL x‖ ≤ C ‖gL x - τ₀Θ' ζL x‖ + ‖Rc x‖`.  (`Rc = (L² ⊂ H¹ → L²)∘R∘ζL`, `R = (𝒟*𝒟+1)⁻¹`.)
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

variable {D : G2Datum}

theorem incL2_eq (D : G2Datum) : incL2 D = incLk D 3 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- Regularity of the Lax–Milgram solution: `R w ∈ H²`. -/
theorem R_reg (O : SolvOps D) (R : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 1)
    (hR : ∀ (w : L2F D 3) (u' : HF D.toSevenManifold 3 1),
      ⟪toL2 D 4 (O.P (R w)), toL2 D 4 (O.P u')⟫ + ⟪toL2 D 5 (O.dP (R w)), toL2 D 5 (O.dP u')⟫ +
        ⟪toL2 D 1 (O.gauge (R w)), toL2 D 1 (O.gauge u')⟫ + ⟪incLk D 3 (R w), incLk D 3 u'⟫ =
      ⟪w, incLk D 3 u'⟫) (w : L2F D 3) : RegF 2 (R w) := by
  refine DDR.ddReg_main O (R w) ((toL2 D 3).symm (w - incLk D 3 (R w))) (fun Z hZ => ?_)
  have h := hR w (smH D.toSevenManifold 3 1 Z)
  rw [O.P_sm Z hZ, O.dP_sm Z hZ, O.gauge_sm Z hZ, incLk_smooth 3 Z hZ] at h
  rw [ContinuousLinearEquiv.apply_symm_apply, inner_sub_left]
  show ⟪toL2 D 4 (O.P (R w)), smL D 4 (D.P Z)⟫ + ⟪toL2 D 5 (O.dP (R w)), smL D 5 (TauCeti.mextDeriv (D.P Z))⟫ +
    ⟪toL2 D 1 (O.gauge (R w)), smL D 1 (gaugeForm1 D.φ Z)⟫ = _
  linarith

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3200000 in
theorem R_est_core (O : SolvOps D) (hG : DGard O) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ζL : X →L[ℝ] L2F D 3) (gL : X →L[ℝ] L2F D 4) (hSig : ∀ x, ζL x ∈ Sig D)
    (hE : ∀ x χ χ', IsCodiffK D 3 χ χ' → ⟪gL x, smL D 4 χ⟫ = ⟪ζL x, smL D 3 χ'⟫) :
    ∃ (Rc : X →L[ℝ] L2F D 3) (C : ℝ), IsCompactOperator Rc ∧
      ∀ x, ‖ζL x‖ ≤ C * ‖gL x - D.τ₀ • thetaL2F D (ζL x)‖ + ‖Rc x‖ := by
  obtain ⟨R, hR⟩ := lm_D O hG
  have hreg := R_reg O R hR
  have hinj := (formSCP D.toSevenManifold 3).inclusion_injective (show (1 : ℝ) ≤ 2 by norm_num)
  obtain ⟨R₂, hR₂⟩ := lift_closed ((formSCP D.toSevenManifold 3).inclusion (show (1 : ℝ) ≤ 2 by norm_num))
    hinj R (fun w => by
      obtain ⟨_, u', hu'⟩ := hreg w
      exact ⟨u', hu'⟩)
  obtain ⟨⟨P2, hP2⟩, ⟨dP2, hdP2⟩, ⟨G2, hG2⟩⟩ := exists_H2ops O
  obtain ⟨Dst4, hD4⟩ := exists_Dst D (k := 3) (l := 3) (by norm_num)
  obtain ⟨Dst5, hD5⟩ := exists_Dst D (k := 4) (l := 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_Kg D
  let A1 : L2F D 3 →L[ℝ] L2F D 4 := (incLk D 4).comp (P2.comp R₂)
  let A2 : L2F D 3 →L[ℝ] L2F D 4 := Dst5.comp (dP2.comp R₂)
  let Rcomp : L2F D 3 →L[ℝ] L2F D 3 := (incLk D 3).comp R
  have hcompInc : IsCompactOperator (incLk D 3) := by
    have hi := (formSCP D.toSevenManifold 3).isCompactOperator_inclusion (show (0 : ℝ) < 1 by norm_num)
    exact hi.clm_comp (toL2 D 3 : _ →L[ℝ] L2F D 3)
  refine ⟨Rcomp.comp ζL, ‖A1‖ + ‖A2‖, (hcompInc.comp_clm R).comp_clm ζL, fun x => ?_⟩
  have hpe := ibp_main O Dst4 hD4 Dst5 hD5 K hK (ζL x) (R (ζL x)) (P2 (R₂ (ζL x))) (dP2 (R₂ (ζL x)))
    (G2 (R₂ (ζL x)))
    (by show toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion _ (P2 (R₂ (ζL x)))) = _
        rw [hP2, hR₂])
    (by show toL2 D 5 ((formSCP D.toSevenManifold 5).inclusion _ (dP2 (R₂ (ζL x)))) = _
        rw [hdP2, hR₂])
    (by show toL2 D 1 ((formSCP D.toSevenManifold 1).inclusion _ (G2 (R₂ (ζL x)))) = _
        rw [hG2, hR₂])
    (fun σ => hR (ζL x) σ) (ζL x) (gL x) (hSig x) (hE x)
  set ζ := ζL x with hζ
  set a := ‖gL x - D.τ₀ • thetaL2F D ζ‖ with ha
  set M := ‖A1‖ + ‖A2‖ with hM
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hAn : ‖incLk D 4 (P2 (R₂ ζ)) + Dst5 (dP2 (R₂ ζ))‖ ≤ M * ‖ζ‖ := by
    have h1 : ‖A1 ζ‖ ≤ ‖A1‖ * ‖ζ‖ := A1.le_opNorm ζ
    have h2 : ‖A2 ζ‖ ≤ ‖A2‖ * ‖ζ‖ := A2.le_opNorm ζ
    calc ‖incLk D 4 (P2 (R₂ ζ)) + Dst5 (dP2 (R₂ ζ))‖ = ‖A1 ζ + A2 ζ‖ := rfl
      _ ≤ ‖A1 ζ‖ + ‖A2 ζ‖ := norm_add_le _ _
      _ ≤ M * ‖ζ‖ := by rw [hM]; nlinarith
  have hsq : ‖ζ‖ * ‖ζ‖ ≤ (M * a + ‖Rcomp (ζL x)‖) * ‖ζ‖ := by
    have e1 : ⟪ζ, ζ⟫ = ⟪ζ, ζ - incLk D 3 (R ζ)⟫ + ⟪ζ, incLk D 3 (R ζ)⟫ := by
      rw [← inner_add_right]; congr 1; abel
    have e2 : ⟪ζ, ζ⟫ = ‖ζ‖ * ‖ζ‖ := real_inner_self_eq_norm_mul_norm ζ
    have b1 : ⟪ζ, ζ - incLk D 3 (R ζ)⟫ ≤ a * (M * ‖ζ‖) := by
      rw [hpe]
      calc _ ≤ ‖gL x - D.τ₀ • thetaL2F D ζ‖ * ‖incLk D 4 (P2 (R₂ ζ)) + Dst5 (dP2 (R₂ ζ))‖ :=
            real_inner_le_norm _ _
        _ ≤ a * (M * ‖ζ‖) := mul_le_mul_of_nonneg_left hAn (norm_nonneg _)
    have b2 : ⟪ζ, incLk D 3 (R ζ)⟫ ≤ ‖ζ‖ * ‖Rcomp (ζL x)‖ := by
      calc _ ≤ ‖ζ‖ * ‖incLk D 3 (R ζ)‖ := real_inner_le_norm _ _
        _ = _ := rfl
    nlinarith [mul_comm a (M * ‖ζ‖)]
  show ‖ζ‖ ≤ M * a + ‖Rcomp (ζL x)‖
  by_cases h0 : ‖ζ‖ = 0
  · rw [h0]; exact add_nonneg (mul_nonneg hM0 (norm_nonneg _)) (norm_nonneg _)
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end LM
end Existence
end EinsteinSmallDiameter
