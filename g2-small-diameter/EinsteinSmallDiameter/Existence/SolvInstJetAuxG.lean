import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.CoreVectorVAux3
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv.ExtDeriv

/-!
# Helper for `SolvInstJet.P_gaugeMap` (the gauge lemma, (i)): naturality of `Θ` under the Lie derivative

* `lie_ThF_apply`: `L_V Θ(φ) = DΘ_φ(L_V φ)` (chart-wise `GL(7)`-equivariance of `Θ`, `flat_lie_Theta`);
* `P_gaugeMap'`: `P(L_Zφ) = d(ι_Z T₁) + ι_Z dT₁`, via `L_Zφ = gaugeMap Z` (Cartan), `d L = L d`
  (`SmoothForm.mextDeriv_mlieDerivForm`), `T₁ = dφ - τ₀Θ(φ)`, and Cartan for `T₁`.
Values are always wrapped in `atPoint` when mixed with `Alt`-typed terms (fibre-type pitfall).
-/

open scoped Manifold ContDiff
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace SolvJetAux
open CoreVectorVAux3

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

/-- `L_V Θ(φ) = DΘ_φ(L_V φ)` pointwise (chart-wise naturality of `Θ`). -/
theorem lie_ThF_apply (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ x, IsPositive (φ x)) (V : (x : M) → TangentSpace 𝓘₇ x) (p : M) :
    TauCeti.mlieDerivForm V (ThF φ) p =
      fderiv ℝ Theta (φ p) (TauCeti.mlieDerivForm V φ p) := by
  have hφd := hφ.contMDiff.mdifferentiableAt (x := p) (by simp)
  obtain ⟨W, hW⟩ := mlie_chart V p
  have hdiff : DifferentiableAt ℝ (φ.inChartAt p) (extChartAt 𝓘₇ p p) := by
    have := φ.differentiableWithinAt_inChartAt hφd
    simpa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using this
  have hpos0 : IsPositive (φ.inChartAt p (extChartAt 𝓘₇ p p)) := by
    rw [inChartAt_self]; exact hpos p
  have hev : (ThF φ).inChartAt p =ᶠ[nhds (extChartAt 𝓘₇ p p)]
      fun z => Theta (φ.inChartAt p z) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
    have hx := (extChartAt 𝓘₇ p).map_target hz
    have := inChartAt_Theta φ hpos p _ hx
    rwa [(extChartAt 𝓘₇ p).right_inv hz] at this
  rw [hW, lieDerivForm_congr W hev, flat_lie_Theta _ W _ hdiff hpos0, ← hW, inChartAt_self]


variable (D : G2Datum)

/-- `a - t c = a + (-t) c` on `Alt 4`. -/
theorem key4 (a c : Alt 4) (t : ℝ) : a - t • c = a + (-t) • c := by module

/-- `T₁ = dφ + (-τ₀) Θ(φ)` as rough forms. -/
theorem T₁_eq_sub : D.T₁ = (TauCeti.mextDeriv D.φ + (-D.τ₀) • ThF D.φ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := by
  funext x
  change atPoint (k := 4) (TauCeti.mextDeriv D.φ) x - D.τ₀ • Theta (D.φ x) =
    atPoint (k := 4) (TauCeti.mextDeriv D.φ) x + (-D.τ₀) • Theta (D.φ x)
  exact key4 _ _ _

/-- **Gauge lemma, (i), version of `SolvInstJet.P_gaugeMap`.** -/
theorem P_gaugeMap' (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    D.P (D.gaugeMap Z) = fun x => atPoint (k := 4)
      (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.T₁)) x +
      atPoint (k := 4) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.T₁)) x := by
  have hφ := D.smooth
  have hpos : ∀ x, IsPositive (D.φ x) := D.positive
  have hΘ : TauCeti.IsSmoothForm 𝓘₇ ∞ (ThF D.φ) := isSmoothForm_Theta D.φ hφ hpos
  have hdφ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
    TauCeti.isSmoothForm_mextDeriv hφ (by simp)
  have hT : TauCeti.IsSmoothForm 𝓘₇ ∞ D.T₁ := by
    rw [T₁_eq_sub]
    exact hdφ.add (hΘ.smul _)
  have hZd : MDifferentiable 𝓘₇ (𝓘(ℝ, E7)).tangent (fun y => (Z y : TangentBundle 𝓘₇ D.M)) :=
    hZ.mdifferentiable (by simp)
  -- (a) the gauge map is the Lie derivative
  have hG : D.gaugeMap Z = TauCeti.mlieDerivForm Z D.φ := by
    funext x
    rw [TauCeti.mlieDerivForm_eq_interior_mextDeriv_add_apply (hφ.contMDiff.mdifferentiableAt (by simp)) (hZd x), add_comm]
    rfl
  -- (b) d commutes with L
  have hb : TauCeti.mextDeriv (TauCeti.mlieDerivForm Z D.φ) =
      TauCeti.mlieDerivForm Z (TauCeti.mextDeriv D.φ) :=
    TauCeti.SmoothForm.mextDeriv_mlieDerivForm (⟨D.φ, hφ.mem_smoothBundleForms⟩ : TauCeti.SmoothForm 𝓘₇ D.M ℝ 3) hZ
  funext x
  have hc := TauCeti.mlieDerivForm_eq_interior_mextDeriv_add_apply (V := Z)
    (hT.contMDiff.mdifferentiableAt (x := x) (by simp)) (hZd x)
  have hd1 : DifferentiableWithinAt ℝ ((TauCeti.mextDeriv D.φ).inChartAt x) (Set.range 𝓘₇)
      (extChartAt 𝓘₇ x x) :=
    by simpa only [Set.preimage_univ, Set.univ_inter] using
      (TauCeti.mextDeriv D.φ).differentiableWithinAt_inChartAt
        (hdφ.contMDiff.mdifferentiableAt (x := x) (by simp))
  have hd2 : DifferentiableWithinAt ℝ (((-D.τ₀) • ThF D.φ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4).inChartAt x)
      (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    by simpa only [Set.preimage_univ, Set.univ_inter] using
      (((-D.τ₀) • ThF D.φ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)).differentiableWithinAt_inChartAt
        ((hΘ.smul _).contMDiff.mdifferentiableAt (x := x) (by simp))
  have hL : TauCeti.mlieDerivForm Z D.T₁ x = TauCeti.mlieDerivForm Z (TauCeti.mextDeriv D.φ) x +
      (-D.τ₀) • TauCeti.mlieDerivForm Z (ThF D.φ) x := by
    rw [T₁_eq_sub, TauCeti.mlieDerivForm_add hd1 hd2, TauCeti.mlieDerivForm_smul, Pi.smul_apply]
  have he := lie_ThF_apply D.φ hφ hpos Z x
  show atPoint (k := 4) (TauCeti.mextDeriv (D.gaugeMap Z)) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (D.gaugeMap Z x) = _
  rw [hG, hb]
  have hfin : atPoint (k := 4) (TauCeti.mlieDerivForm Z (TauCeti.mextDeriv D.φ)) x -
      D.τ₀ • atPoint (k := 4) (TauCeti.mlieDerivForm Z (ThF D.φ)) x =
      atPoint (k := 4) (TauCeti.mlieDerivForm Z D.T₁) x :=
    (key4 _ _ _).trans hL.symm
  exact ((congrArg (fun v : Alt 4 =>
    atPoint (k := 4) (TauCeti.mlieDerivForm Z (TauCeti.mextDeriv D.φ)) x - D.τ₀ • v) he.symm).trans
      hfin).trans (hc.trans (add_comm _ _))

end SolvJetAux
end Existence
end EinsteinSmallDiameter
