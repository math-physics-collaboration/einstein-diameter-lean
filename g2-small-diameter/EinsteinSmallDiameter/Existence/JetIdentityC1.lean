import EinsteinSmallDiameter.Existence.JetIdentityAux2
import EinsteinSmallDiameter.Existence.CoreVectorVAux3
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2
import EinsteinSmallDiameter.Existence.Operators

/-!
# `lem_identity_C1` from the first-jet identity (chart reading)

`ji_chart_identity`: on any manifold modelled on `E7`, for a `C¹` positive 3-form `φ'`, a point `x` and `Z`,
`(ι_Zφ')∧d(Θ∘φ') + (ι_ZΘ(φ'))∧dφ' = 0` at `x`. In the chart at `x`: `d(Θ∘φ')(x)` and `dφ'(x)` are
the alternatizations of `DΘ_w ∘ L` and `L`, `w = φ'(x)`, `L` the derivative of the chart reading
(`inChartAt_Theta` of `CoreVectorVAux3`, `mextDeriv_eq_extDeriv_inChartAt`), and `jet_identity` applies.
-/

open scoped ContDiff Manifold Topology
open Set Bundle TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_chart_abs (X : Alt 5) (Y : Alt 4) (w : Alt 3) (L : E7 →L[ℝ] Alt 3) (Z : E7)
    (hw : IsPositive w) (hX : X = csymAlt4 ((csymTh w).comp L)) (hY : Y = csymAlt3 L) :
    (ContinuousAlternatingMap.wedge (w.curryLeft Z) X : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) Y : Alt 7) = 0 := by
  subst hX hY
  exact jet_identity hw L Z

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_chart_identity (φ' : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ' : TauCeti.IsSmoothForm 𝓘₇ 1 φ')
    (hpos : ∀ x, IsPositive (atPoint (k := 3) φ' x)) (x : M) (Z : E7) :
    (ContinuousAlternatingMap.wedge ((atPoint (k := 3) φ' x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) φ' y) : Alt 4))) x) :
        Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta (atPoint (k := 3) φ' x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv φ') x) : Alt 7) = 0 := by
  set b : E7 → Alt 3 := φ'.inChartAt x with hb
  set z₀ := extChartAt 𝓘₇ x x with hz₀
  have hbz : b z₀ = atPoint (k := 3) φ' x := CoreVectorVAux3.inChartAt_self φ' x
  have hdb : DifferentiableAt ℝ b z₀ := by
    have := (hφ'.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hposb : IsPositive (b z₀) := by rw [hbz]; exact hpos x
  have hΘ : DifferentiableAt ℝ Theta (b z₀) :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hposb)).differentiableAt (by simp)
  have e1 : atPoint (k := 4) (TauCeti.mextDeriv φ') x = csymAlt3 (fderiv ℝ b z₀) := by
    show TauCeti.mextDeriv φ' x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]; rfl
  have hev : (CoreVectorVAux3.ThF φ').inChartAt x =ᶠ[nhds z₀] fun z => Theta (b z) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘₇) x).mem_nhds (mem_extChartAt_target x)] with z hz
    have hs : (extChartAt 𝓘₇ x).symm z ∈ (extChartAt 𝓘₇ x).source := (extChartAt 𝓘₇ x).map_target hz
    have := CoreVectorVAux3.inChartAt_Theta φ' hpos x ((extChartAt 𝓘₇ x).symm z) hs
    rwa [(extChartAt 𝓘₇ x).right_inv hz] at this
  have e2 : atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) φ' y) : Alt 4))) x =
      csymAlt4 ((csymTh (atPoint (k := 3) φ' x)).comp (fderiv ℝ b z₀)) := by
    rw [← hbz]
    show TauCeti.mextDeriv (CoreVectorVAux3.ThF φ') x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ((CoreVectorVAux3.ThF φ').inChartAt x) z₀) = _
    have hc : fderiv ℝ (fun z => Theta (b z)) z₀ = (fderiv ℝ Theta (b z₀)).comp (fderiv ℝ b z₀) :=
      fderiv_comp z₀ hΘ hdb
    rw [hev.fderiv_eq, hc]
    rfl
  exact ji_chart_abs _ _ _ _ Z (hbz ▸ hposb) e2 e1

end Existence
end EinsteinSmallDiameter
