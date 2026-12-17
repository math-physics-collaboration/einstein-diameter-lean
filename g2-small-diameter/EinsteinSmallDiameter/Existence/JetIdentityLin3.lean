import EinsteinSmallDiameter.Existence.JetIdentityLin2
import EinsteinSmallDiameter.Existence.JetIdentityC1

/-!
# `lem_identity_lin` from the jet identity (chart reading)

`jl_assemble` (abstract atoms) and `ji_chart_lin`: on any manifold modelled on `E7`, for `C¹` 3-forms `φ`
(positive) and `η`, at every point `x` and for every `Z`,
`(ι_Zη)∧d(Θ∘φ) + (ι_Zφ)∧d(DΘ_φ η) + (ι_Z DΘ_φ η)∧dφ + (ι_ZΘ(φ))∧dη = 0` (the derivative of the
Noether/torsion identity (the identity lemma for positive three-forms) in the direction `φ ↦ φ + tη`). Charts: `inChartAt_pullAlt`,
`fac_csymTh_pull`, `csym_fderiv_jet`; the algebra is `jet_identity_pt` (rank-one jets at `φ`
and `η`) and `jet_identity_lin_pt` (derivative in `t`), symmetry of the Hessian of `Θ` (`jl_symm`).
-/

open scoped ContDiff Manifold Topology
open Set Bundle TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Abstract assembly of the four terms of `lem_identity_lin` from the jets (atoms). -/
theorem jl_assemble (wh ew : Alt 3) (Ψ Ξ : Alt 5) (Δ : Alt 4) (dφ dη : Alt 4)
    {w₀ η₀ : Alt 3} (L₀ Lη : E7 →L[ℝ] Alt 3) (hw : IsPositive w₀) (Z : E7)
    (hwh : wh = w₀) (hew : ew = η₀)
    (hΨ : Ψ = csymAlt4 ((csymTh w₀).comp L₀))
    (hΞ : Ξ = csymAlt4 (((fderiv ℝ (fun w' => csymTh w' η₀) w₀).comp L₀) + (csymTh w₀).comp Lη))
    (hΔ : Δ = fderiv ℝ Theta w₀ η₀)
    (hdφ : dφ = csymAlt3 L₀) (hdη : dη = csymAlt3 Lη) :
    (ContinuousAlternatingMap.wedge (ew.curryLeft Z) Ψ : Alt 7) +
      (ContinuousAlternatingMap.wedge (wh.curryLeft Z) Ξ : Alt 7) +
      (ContinuousAlternatingMap.wedge (Δ.curryLeft Z) dφ : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta wh).curryLeft Z) dη : Alt 7) = 0 := by
  subst hwh hew hΨ hΞ hΔ hdφ hdη
  ext v
  simp only [ContinuousAlternatingMap.add_apply]
  have hsym : fderiv ℝ csymTh wh ew = fderiv ℝ (fun w' => csymTh w' ew) wh := by
    ext1 u
    exact jl_symm hw ew u
  have h1 := jet_identity_lin_pt hw ew L₀ Z v
  have h2 := jet_identity_pt hw Lη Z v
  rw [hsym] at h1
  have hsplit : (ContinuousAlternatingMap.wedge (wh.curryLeft Z)
      (csymAlt4 (((fderiv ℝ (fun w' => csymTh w' ew) wh).comp L₀) + (csymTh wh).comp Lη))) v =
      (ContinuousAlternatingMap.wedge (wh.curryLeft Z)
        (csymAlt4 ((fderiv ℝ (fun w' => csymTh w' ew) wh).comp L₀))) v +
      (ContinuousAlternatingMap.wedge (wh.curryLeft Z) (csymAlt4 ((csymTh wh).comp Lη))) v := by
    rw [map_add, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.add_apply]
  rw [hsplit]
  have h3 : (fderiv ℝ Theta wh ew) = csymTh wh ew := rfl
  rw [h3]
  have hz0 : (0 : Alt (2 + 5)) v = 0 := rfl
  rw [hz0]
  linarith


variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ji_chart_lin (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ 1 φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hpos : ∀ x, IsPositive (atPoint (k := 3) φ x)) (x : M) (Z : E7) :
    (ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) φ y) : Alt 4))) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((atPoint (k := 3) φ x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv
          (fun y => (fderiv ℝ Theta (atPoint (k := 3) φ y) (atPoint (k := 3) η y) : Alt 4))) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((fderiv ℝ Theta (atPoint (k := 3) φ x) (atPoint (k := 3) η x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv φ) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta (atPoint (k := 3) φ x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv η) x) : Alt 7) = 0 := by
  set bφ : E7 → Alt 3 := φ.inChartAt x with hbφ
  set bη : E7 → Alt 3 := η.inChartAt x with hbη
  set z₀ := extChartAt 𝓘₇ x x with hz₀
  let Fφ : TauCeti.RoughForm 𝓘₇ M ℝ 4 :=
    fun y => (fderiv ℝ Theta (atPoint (k := 3) φ y) (atPoint (k := 3) η y) : Alt 4)
  have hbz : bφ z₀ = atPoint (k := 3) φ x := CoreVectorVAux3.inChartAt_self φ x
  have hbzη : bη z₀ = atPoint (k := 3) η x := CoreVectorVAux3.inChartAt_self η x
  have hdφ : DifferentiableAt ℝ bφ z₀ := by
    have := (hφ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hdη : DifferentiableAt ℝ bη z₀ := by
    have := (hη.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at this
  have hposb : IsPositive (bφ z₀) := by rw [hbz]; exact hpos x
  have hΘ : DifferentiableAt ℝ Theta (bφ z₀) :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hposb)).differentiableAt (by simp)
  have e1 : atPoint (k := 4) (TauCeti.mextDeriv φ) x = csymAlt3 (fderiv ℝ bφ z₀) := by
    show TauCeti.mextDeriv φ x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]; rfl
  have e3 : atPoint (k := 4) (TauCeti.mextDeriv η) x = csymAlt3 (fderiv ℝ bη z₀) := by
    show TauCeti.mextDeriv η x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]; rfl
  have hev : (CoreVectorVAux3.ThF φ).inChartAt x =ᶠ[nhds z₀] fun z => Theta (bφ z) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘₇) x).mem_nhds (mem_extChartAt_target x)] with z hz
    have hs : (extChartAt 𝓘₇ x).symm z ∈ (extChartAt 𝓘₇ x).source := (extChartAt 𝓘₇ x).map_target hz
    have := CoreVectorVAux3.inChartAt_Theta φ hpos x ((extChartAt 𝓘₇ x).symm z) hs
    rwa [(extChartAt 𝓘₇ x).right_inv hz] at this
  have e2 : atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) φ y) : Alt 4))) x =
      csymAlt4 ((csymTh (bφ z₀)).comp (fderiv ℝ bφ z₀)) := by
    show TauCeti.mextDeriv (CoreVectorVAux3.ThF φ) x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ((CoreVectorVAux3.ThF φ).inChartAt x) z₀) = _
    have hc : fderiv ℝ (fun z => Theta (bφ z)) z₀ = (fderiv ℝ Theta (bφ z₀)).comp (fderiv ℝ bφ z₀) :=
      fderiv_comp z₀ hΘ hdφ
    rw [hev.fderiv_eq, hc]
    rfl
  have hevF : Fφ.inChartAt x =ᶠ[nhds z₀] fun z => csymTh (bφ z) (bη z) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘₇) x).mem_nhds (mem_extChartAt_target x)] with z hz
    have hs : (extChartAt 𝓘₇ x).symm z ∈ (extChartAt 𝓘₇ x).source := (extChartAt 𝓘₇ x).map_target hz
    obtain ⟨B, hB⟩ := CoreVectorVAux3.inChartAt_pullAlt φ x ((extChartAt 𝓘₇ x).symm z) hs
    rw [(extChartAt 𝓘₇ x).right_inv hz] at hB
    rw [hB, hbφ, hB, hbη, hB]
    exact (fac_csymTh_pull (hpos _) B (atPoint (k := 3) η _)).symm
  have e4 : atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => (fderiv ℝ Theta (atPoint (k := 3) φ y) (atPoint (k := 3) η y) : Alt 4))) x =
      csymAlt4 (((fderiv ℝ (fun w' => csymTh w' (bη z₀)) (bφ z₀)).comp (fderiv ℝ bφ z₀)) +
        (csymTh (bφ z₀)).comp (fderiv ℝ bη z₀)) := by
    show TauCeti.mextDeriv Fφ x = _
    rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
    show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (Fφ.inChartAt x) z₀) = _
    have hc : fderiv ℝ (fun z => csymTh (bφ z) (bη z)) z₀ =
        ((fderiv ℝ (fun w' => csymTh w' (bη z₀)) (bφ z₀)).comp (fderiv ℝ bφ z₀)) +
          (csymTh (bφ z₀)).comp (fderiv ℝ bη z₀) := by
      ext1 u
      exact csym_fderiv_jet csymTh (csym_diffAt_Th hposb) hdφ hdη u
    rw [hevF.fderiv_eq, hc]
    rfl
  exact jl_assemble _ _ _ _ _ _ _ (fderiv ℝ bφ z₀) (fderiv ℝ bη z₀) hposb Z hbz.symm hbzη.symm e2 e4 (by rw [hbz, hbzη]) e1 e3

end Existence
end EinsteinSmallDiameter
