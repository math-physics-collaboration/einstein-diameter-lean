import EinsteinSmallDiameter.Existence.JetIdentityNoether
import EinsteinSmallDiameter.Existence.PackageSplit1AuxN1
import EinsteinSmallDiameter.Existence.SolvInstOps

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hj_topRatio_gen (w : Alt 3) (τ : ℝ) (A B : Alt 7) :
    topRatio w (-(τ • A) - B) = (-τ) * topRatio w A + (-1 : ℝ) * topRatio w B := by
  unfold topRatio
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_alt1 (w : Alt 3) (τ : ℝ) (a : Alt 3) (da : Alt 5) (e f : Alt 4) :
    (basisForm fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft Z) f : Alt 7))) =
      (-τ) • sdoRatB35 w a da + (-1 : ℝ) • sdoRatB44 w e f := by
  have h1 := SolvOpsAux.rat35_raw w a da
  have h2 := SolvOpsAux.rat44_raw w e f
  have h3 : (fun Z => topRatio w
      (-(τ • ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) -
        (ContinuousAlternatingMap.wedge (e.curryLeft Z) f : Alt 7))) =
      fun Z => (-τ) * topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) da) +
        (-1 : ℝ) * topRatio w (ContinuousAlternatingMap.wedge (e.curryLeft Z) f) :=
    funext fun Z => hj_topRatio_gen _ _ _ _
  rw [h3, sdo_basisForm_add, sdo_basisForm_smul, sdo_basisForm_smul, h1, h2]

theorem hj_ev (a b : ℝ) (X Y : Alt 1) (z : E7) :
    ((a • X + b • Y : Alt 1)) ![z] = a * X ![z] + b * Y ![z] := by
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_aForm_eval (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) (z : E7) :
    (aForm D η x) ![z] =
      ((-D.τ₀) • sdoRatB35 (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) +
        (-1 : ℝ) • sdoRatB44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv η) x)
          (atPoint (k := 4) D.T₁ x) : Alt 1) ![z] := by
  have h := congrArg (fun F : Alt 1 => F ![z]) (hj_alt1 (atPoint (k := 3) D.φ x) D.τ₀
    (atPoint (k := 3) η x) (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x)
    (atPoint (k := 4) (TauCeti.mextDeriv η) x) (D.T₁ x))
  refine Eq.trans ?_ h
  unfold aForm
  exact congrArg (fun F : E7 → ℝ => (basisForm F : Alt 1) ![z]) (funext fun Z => rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_aForm_eq (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    D.τ₀⁻¹ • aForm D η = fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) D.φ y)
        (atPoint (k := 3) η y) (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) y) +
      (-D.τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) D.φ y) (atPoint (k := 4) (TauCeti.mextDeriv η) y)
        (atPoint (k := 4) D.T₁ y) := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hw]
  have h1 := hj_aForm_eval D η x (w 0)
  have e1 : ((D.τ₀⁻¹ • aForm D η) x) ![w 0] = D.τ₀⁻¹ * (aForm D η x) ![w 0] := by
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [e1, h1]
  have hL := hj_ev (-D.τ₀) (-1 : ℝ) (sdoRatB35 (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x)
    (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x))
    (sdoRatB44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv η) x)
      (atPoint (k := 4) D.T₁ x)) (w 0)
  have hR := hj_ev (-1 : ℝ) (-D.τ₀⁻¹) (sdoRatB35 (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x)
    (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x))
    (sdoRatB44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv η) x)
      (atPoint (k := 4) D.T₁ x)) (w 0)
  rw [hL]
  refine Eq.trans ?_ hR.symm
  have hτ := D.τ₀_ne
  field_simp

end Existence
end EinsteinSmallDiameter
