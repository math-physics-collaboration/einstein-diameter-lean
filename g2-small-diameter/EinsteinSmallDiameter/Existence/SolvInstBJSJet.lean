import EinsteinSmallDiameter.Existence.SolvInstOps

/-!
# Helpers for `SolvInstJet.noether_mu` (pointwise algebra of `noetherForm` and `diracForm`)

`bjs_core2`: for any `φ`, `dφ = T + τ Θ(φ)` pointwise and `df = 0`, the form
`τ⁻¹ B_φ(μ)/vol` equals `𝔻(μ) + τ⁻¹ (T ∧ μ)/vol`; all statements are written with the exact
fibre-typed terms of `noetherForm` (a version with `Alt`-typed arguments makes the elaborator
loop on the instance diamond of `TangentSpace`).
-/

open scoped Manifold ContDiff
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem bjs_basisForm_add (f g : E7 → ℝ) :
    basisForm (fun Z => f Z + g Z) = basisForm f + basisForm g := by
  simp only [basisForm, add_smul, Finset.sum_add_distrib]

theorem bjs_basisForm_smul (c : ℝ) (f : E7 → ℝ) :
    basisForm (fun Z => c * f Z) = c • basisForm f := by
  simp only [basisForm, Finset.smul_sum, smul_smul]

theorem bjs_topRatio_add (w : Alt 3) (a b : Alt 7) :
    topRatio w (a + b) = topRatio w a + topRatio w b := by
  simp [topRatio, add_div]

theorem bjs_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  simp [topRatio, mul_div_assoc]

theorem bjs_topRatio_zero (w : Alt 3) : topRatio w 0 = 0 := by simp [topRatio]

set_option maxRecDepth 100000 in
theorem bjs_core (w φx : Alt 3) (τ : ℝ) (hτ : τ ≠ 0) (Φ T Θ μ : Alt 4) (hΦ : Φ = T + τ • Θ) :
    τ⁻¹ • basisForm (fun Z => topRatio w
      (-(ContinuousAlternatingMap.wedge (φx.curryLeft Z) (0 : Alt 5) : Alt 7) +
        (ContinuousAlternatingMap.wedge (Φ.curryLeft Z) μ : Alt 7))) =
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (Θ.curryLeft Z) μ)) +
      τ⁻¹ • basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (T.curryLeft Z) μ)) := by
  subst hΦ
  have : (fun Z : E7 => topRatio w
      (-(ContinuousAlternatingMap.wedge (φx.curryLeft Z) (0 : Alt 5) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((T + τ • Θ).curryLeft Z) μ : Alt 7))) =
      fun Z => τ * topRatio w (ContinuousAlternatingMap.wedge (Θ.curryLeft Z) μ)
        + topRatio w (ContinuousAlternatingMap.wedge (T.curryLeft Z) μ) := by
    funext Z
    simp [ContinuousAlternatingMap.curryLeft_add, ContinuousAlternatingMap.curryLeft_smul]
    refine (bjs_topRatio_add _ _ _).trans ?_
    rw [add_comm, show topRatio w (τ • ((ContinuousAlternatingMap.curryLeft Θ) Z).wedge μ) = τ * _ from bjs_topRatio_smul _ _ _]
  rw [this, bjs_basisForm_add, bjs_basisForm_smul, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul]

set_option maxRecDepth 4000 in
theorem bjs_core2 {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ : ℝ) (hτ : τ ≠ 0)
    (dφ T : TauCeti.RoughForm 𝓘₇ M ℝ 4) (μ : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (hd : ∀ x, atPoint (k := 4) dφ x = atPoint (k := 4) T x + τ • Theta (atPoint (k := 3) φ x)) :
    (fun x => τ⁻¹ • basisForm fun Z => topRatio (φ x)
      (-(ContinuousAlternatingMap.wedge ((φ x).curryLeft Z)
          (atPoint (k := 5) (0 : TauCeti.RoughForm 𝓘₇ M ℝ 5) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) dφ x).curryLeft Z)
          (atPoint (k := 4) μ x) : Alt 7))) =
    fun x => basisForm (fun Z => topRatio (φ x)
        (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z) (atPoint (k := 4) μ x))) +
      τ⁻¹ • basisForm fun Z => topRatio (φ x)
        (ContinuousAlternatingMap.wedge ((T x).curryLeft Z) (atPoint (k := 4) μ x)) := by
  funext x
  have h0 : atPoint (k := 5) (0 : TauCeti.RoughForm 𝓘₇ M ℝ 5) x = 0 := rfl
  rw [h0, hd x]
  have e : (fun Z : E7 => topRatio (φ x)
      (-(ContinuousAlternatingMap.wedge ((φ x).curryLeft Z) (0 : Alt 5) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) T x + τ • Theta (atPoint (k := 3) φ x) : Alt 4).curryLeft Z)
          (atPoint (k := 4) μ x) : Alt 7))) =
      fun Z => τ * topRatio (φ x) (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z) (atPoint (k := 4) μ x))
        + topRatio (φ x) (ContinuousAlternatingMap.wedge ((T x).curryLeft Z) (atPoint (k := 4) μ x)) := by
    funext Z
    simp [ContinuousAlternatingMap.curryLeft_add, ContinuousAlternatingMap.curryLeft_smul]
    refine (bjs_topRatio_add _ _ _).trans ?_
    rw [add_comm]
    have hs := bjs_topRatio_smul (φ x) τ (ContinuousAlternatingMap.wedge
      ((Theta (atPoint (k := 3) φ x)).curryLeft Z) (atPoint (k := 4) μ x))
    rw [hs]
    rfl
  rw [e, bjs_basisForm_add, bjs_basisForm_smul, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul]


end Existence
end EinsteinSmallDiameter
