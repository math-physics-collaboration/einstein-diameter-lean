import EinsteinSmallDiameter.Existence.SolvInstOpsAux5

/-!
# `noetherForm` evaluated on `![z]` (helper of `SolvInstJet.integral_noether`)

Abstract-atom lemmas (the kernel dies on the same statements with concrete `atPoint` terms):
linearity of `Z ↦ topRatio_w(-(ι_Z a ∧ da) + (ι_Z dφ ∧ f))` and `nj_basis_apply`.
-/

open scoped Manifold ContDiff
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
namespace SolvJetAux
open G2 E7

theorem nj_lin_add (w : Alt 3) (X Y X1 X2 Y1 Y2 : Alt 7) (hX : X = X1 + X2) (hY : Y = Y1 + Y2) :
    topRatio w (-X + Y) = topRatio w (-X1 + Y1) + topRatio w (-X2 + Y2) := by
  subst hX hY
  unfold topRatio
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply]
  ring

theorem nj_lin_smul (w : Alt 3) (c : ℝ) (X Y X1 Y1 : Alt 7) (hX : X = c • X1) (hY : Y = c • Y1) :
    topRatio w (-X + Y) = c * topRatio w (-X1 + Y1) := by
  subst hX hY
  unfold topRatio
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_F_add (w : Alt 3) (a : Alt 3) (da : Alt 5) (dphi : Alt 4) (f : Alt 4) (x y : E7) :
    topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft (x + y)) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft (x + y)) f : Alt 7)) =
      topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft x) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft x) f : Alt 7)) +
      topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft y) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft y) f : Alt 7)) :=
  nj_lin_add w _ _ _ _ _ _
    (by rw [map_add, ContinuousAlternatingMap.wedge_add_left])
    (by rw [map_add, ContinuousAlternatingMap.wedge_add_left])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_F_smul (w : Alt 3) (a : Alt 3) (da : Alt 5) (dphi : Alt 4) (f : Alt 4) (c : ℝ) (x : E7) :
    topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft (c • x)) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft (c • x)) f : Alt 7)) =
      c * topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft x) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft x) f : Alt 7)) :=
  nj_lin_smul w c _ _ _ _
    (by rw [map_smul, ContinuousAlternatingMap.wedge_smul_left])
    (by rw [map_smul, ContinuousAlternatingMap.wedge_smul_left])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- The evaluation of `noetherForm` on `![z]` (abstract atoms). -/
theorem nj_basis_apply (w : Alt 3) (τ : ℝ) (a : Alt 3) (da : Alt 5) (dphi : Alt 4) (f : Alt 4) (z : E7) :
    (τ⁻¹ • basisForm fun Z => topRatio w
      (-(ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft Z) f : Alt 7))) ![z] =
      τ⁻¹ * topRatio w (-(ContinuousAlternatingMap.wedge (a.curryLeft z) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft z) f : Alt 7)) := by
  have h := sdo_basisForm_apply (fun Z => topRatio w
      (-(ContinuousAlternatingMap.wedge (a.curryLeft Z) da : Alt 7) +
        (ContinuousAlternatingMap.wedge (dphi.curryLeft Z) f : Alt 7)))
    (nj_F_add w a da dphi f) (nj_F_smul w a da dphi f) ![z]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (fun r => τ⁻¹ * r) h

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
/-- `noetherForm` evaluated on `![z]` for a vector `z : E7` (the fibre-typed unfolding is closed by
`rfl` only pointwise; see the proof). -/
theorem nj_nf_eval (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ : ℝ) (f : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (df : TauCeti.RoughForm 𝓘₇ M ℝ 5) (x : M) (z : E7) :
    (noetherForm φ τ₀ f df x) ![z] =
      τ₀⁻¹ * topRatio (atPoint (k := 3) φ x)
        (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) φ x).curryLeft z)
          (atPoint (k := 5) df x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv φ) x).curryLeft z)
          (atPoint (k := 4) f x) : Alt 7)) := by
  have h := nj_basis_apply (atPoint (k := 3) φ x) τ₀ (atPoint (k := 3) φ x)
    (atPoint (k := 5) df x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x) (atPoint (k := 4) f x) z
  unfold noetherForm
  refine (ContinuousAlternatingMap.smul_apply _ _ _).trans ?_
  refine (smul_eq_mul _ _).trans ?_
  have h2 := h
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun r => τ₀⁻¹ * r) ?_
  refine congrArg (fun F : E7 → ℝ => (basisForm F : Alt 1) ![z]) (funext fun Z => ?_)
  rfl

end SolvJetAux
end Existence
end EinsteinSmallDiameter
