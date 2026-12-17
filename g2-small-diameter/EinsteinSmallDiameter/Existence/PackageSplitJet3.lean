import EinsteinSmallDiameter.Existence.JetIdentityNoether
import EinsteinSmallDiameter.Existence.LocalScaledDefs

open scoped ContDiff Manifold
open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
namespace JetNoether
open G2 E7

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `C¹` version of `np_key`: the weak derivative `d(Pη) = -τ₀ dΘ'η` is supplied by `dThetaPrime`. -/
theorem npc_key (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η)
    (x : D.M) (Z : E7) :
    (@id (Alt 7) (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft Z)
          (atPoint (k := 5) (-D.τ₀ • D.dThetaPrime η) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft Z)
          (atPoint (k := 4) (D.P η) x) : Alt 7))) =
      (@id (Alt 7) (-(D.τ₀ • ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft Z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft Z)
          (D.T₁ x) : Alt 7))) := by
  have hlin := ji_chart_lin D.φ η (D.smooth.of_le (by norm_num)) hη (fun x => D.positive x) x Z
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, id]
  have hdpsi : atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x =
      atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) D.φ y) : Alt 4))) x := rfl
  have hD5 : atPoint (k := 5) (-D.τ₀ • D.dThetaPrime η) x = (-D.τ₀) • atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4))) x := rfl
  have hP : atPoint (k := 4) (D.P η) x = atPoint (k := 4) (TauCeti.mextDeriv η) x -
      D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x) := rfl
  have hT1 : D.T₁ x = atPoint (k := 4) (TauCeti.mextDeriv D.φ) x -
      D.τ₀ • Theta (atPoint (k := 3) D.φ x) := rfl
  exact np_alg_pt' D.τ₀ Z (atPoint (k := 3) D.φ x) (η x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
    (atPoint (k := 4) (TauCeti.mextDeriv η) x) (Theta (atPoint (k := 3) D.φ x))
    (fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x))
    (atPoint (k := 4) (D.P η) x) (D.T₁ x)
    (atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4))) x)
    (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) D.φ y) : Alt 4))) x)
    (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) (atPoint (k := 5) (-D.τ₀ • D.dThetaPrime η) x)
    hdpsi hD5 hP hT1 hlin v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem npc_pt (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) (z : E7) :
    topRatio (atPoint (k := 3) D.φ x)
      (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft z)
          (atPoint (k := 5) (-D.τ₀ • D.dThetaPrime η) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft z)
          (atPoint (k := 4) (D.P η) x) : Alt 7)) =
      topRatio (atPoint (k := 3) D.φ x)
        (-(D.τ₀ • ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft z)
          (D.T₁ x) : Alt 7)) :=
  np_topRatio_eq _ _ _ (npc_key D η hη x z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- **The lemma on B and P for `C¹` forms**: `τ₀⁻¹B_φ(Pη)/vol = τ₀⁻¹𝔞(η)` with `d(Pη) = -τ₀dΘ'η`. -/
theorem npc_main (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) :
    noetherForm D.φ D.τ₀ (D.P η) (-D.τ₀ • D.dThetaPrime η) = D.τ₀⁻¹ • aForm D η := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  have hL := SolvJetAux.nj_nf_eval D.φ D.τ₀ (D.P η) (-D.τ₀ • D.dThetaPrime η) x (w 0)
  have hR := np_a_eval D η x (w 0)
  have hm := congrArg (fun r => D.τ₀⁻¹ * r) (npc_pt D η hη x (w 0))
  have key : (noetherForm D.φ D.τ₀ (D.P η) (-D.τ₀ • D.dThetaPrime η) x) ![w 0] =
      ((D.τ₀⁻¹ • aForm D η) x) ![w 0] := hL.trans (hm.trans hR.symm)
  rw [hw]
  exact key

end JetNoether
end Existence
end EinsteinSmallDiameter
