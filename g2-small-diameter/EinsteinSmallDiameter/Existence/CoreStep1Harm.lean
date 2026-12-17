import EinsteinSmallDiameter.Existence.CoreStep1HarmDiff

/-!
# `fN_codiff_zero'` (a modified harmonicity lemma)

Final assembly: gauge condition + `gauge_pointwise` give `∗df = -(6/7) d(α∧ψ)`, hence `d∗df = 0`.
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Harm

open Construction G2 CoreStep1HarmPt

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

theorem pullAlt_zero_h {m : ℕ} (B : E7 →L[ℝ] E7) : pullAlt B (0 : Alt m) = 0 := by
  ext v; simp [pullAlt]

theorem starφ_zero_h {k l : ℕ} (w : Alt 3) (hkl : k + l = Module.finrank ℝ E7) :
    starφ w hkl (0 : Alt k) = 0 := by
  unfold starφ; rw [pullAlt_zero_h, map_zero, pullAlt_zero_h]

theorem inner2φ_phiN_neg_right (p : E3 × Y.ah.Y) (x y : Alt 2) :
    inner2φ (phiN Y p) x (-y) = -inner2φ (phiN Y p) x y := by
  rw [inner2φ_phiN, inner2φ_phiN, cfa_pullAlt_neg, altInner2_eq_formInner, altInner2_eq_formInner]
  simp [map_neg]

theorem inner3φ_zero_left (w : Alt 3) (z : Alt 3) : inner3φ w (0 : Alt 3) z = 0 := by
  unfold inner3φ
  rw [pullAlt_zero_h, altInner3_eq_formInner]
  simp

theorem alg_df {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V)
    (h : (14 / 3 : ℝ) • A + (4 : ℝ) • B = 0) : A = (-(6 / 7) : ℝ) • B := by
  linear_combination (norm := module) (3 / 14 : ℝ) • h

/-- Pointwise: `∗df = -(6/7) dα ∧ ψ`. -/
theorem starDf_eq {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hker : IsKernelDT0 (phiN Y) η) (p : E3 × Y.ah.Y) :
    starφ (phiN Y p) (deg7 (show 1 + 6 = 7 from rfl))
      (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η))) p) =
      (-(6 / 7) : ℝ) • (ContinuousAlternatingMap.wedge
        (atPoint (k := 2) (TauCeti.mextDeriv (alphaF Y η)) p) (Theta (phiN Y p)) : Alt 6) := by
  refine alg_df (V := Alt 6) _ _ (gauge_pointwise Y p _ _ (fun Z => ?_))
  have hG := hker.2.2 p Z
  unfold gaugeFun codiff3 at hG
  have hd : atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p = 0 := CoreStep1.phiN_closed Y p
  have hT := dStarT Y hη hker.2.1 p
  set X : Alt 5 := (14 / 9 : ℝ) • (ContinuousAlternatingMap.wedge
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η))) p)
        (Theta (phiN Y p)) : Alt 5) +
      (2 : ℝ) • (ContinuousAlternatingMap.wedge (atPoint (k := 2) (TauCeti.mextDeriv (alphaF Y η)) p)
        (phiA Y p) : Alt 5) with hX
  have hG1 : inner2φ (phiN Y p) ((phiA Y p).curryLeft Z)
      (-(starφ (phiN Y p) (deg7 (show 5 + 2 = 7 from rfl))
        (atPoint (k := 5) (TauCeti.mextDeriv
          (fun y => starφ (phiN Y y) three_add_four (opTφ (phiN Y y) (η y)))) p))) +
      inner3φ (phiN Y p) ((atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p).curryLeft Z)
        (opTφ (phiN Y p) (η p)) = 0 := hG
  have hc : ((0 : Alt 4).curryLeft Z) = 0 := by ext v; rfl
  rw [hd, hc] at hG1
  erw [inner3φ_zero_left] at hG1
  rw [add_zero, hT, inner2φ_phiN_neg_right] at hG1
  exact neg_eq_zero.mp hG1

/-- **Stage 4.** `d∗df = 0` (identical statement to `CoreStep1.fN_codiff_zero`). -/
theorem fN_codiff_zero' {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η) (p : E3 × Y.ah.Y) :
    codiff1 (phiN Y) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η)))
      p = 0 := by
  have hα := alphaF_smooth Y hη
  have hψ := CoreStep1Aux4.ThetaN_smooth' Y
  have hW : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.wedge (alphaF Y η) (fun q => Theta (phiN Y q)) :
      TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) := hα.wedge hψ
  have hg : (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η)) y)) =
      (-(6 / 7) : ℝ) • TauCeti.mextDeriv (TauCeti.RoughForm.wedge (alphaF Y η) (fun q => Theta (phiN Y q)) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) := by
    funext y
    refine (starDf_eq Y hη hker y).trans ?_
    have h := d_wedge_form Y hα hψ (fun q => CoreStep1.ThetaN_closed Y q) y
    show _ = (-(6 / 7) : ℝ) • atPoint (k := 6) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (alphaF Y η) (fun q => Theta (phiN Y q)) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5)) y
    rw [h]
    refine congrArg (fun X : Alt 6 => (-(6 / 7) : ℝ) • X) ?_
    unfold castAlt
    rfl
  have hd0 : TauCeti.mextDeriv (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η)) y)) =
      (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 7) := by
    rw [hg]
    have h2 := TauCeti.mextDeriv_smul (I := 𝓘₇) (M := E3 × Y.ah.Y) (F := ℝ) (-(6 / 7) : ℝ)
      (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (alphaF Y η) (fun q => Theta (phiN Y q)) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 6)
    have h3 := CoreHodgeNAuxA5.chna_dd_zero Y hW
    exact h2.trans ((congrArg (fun X => (-(6 / 7) : ℝ) • X) h3).trans (smul_zero _))
  have h7 : atPoint (k := 7) (TauCeti.mextDeriv (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η)) y))) p = 0 := by
    exact congrArg (fun G => atPoint (k := 7) G p) hd0
  unfold codiff1
  rw [h7]
  erw [starφ_zero_h]
  simp

end CoreStep1Harm
end Existence
end EinsteinSmallDiameter
