import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1

/-!
# X3, easy lemmas of the core side (`endGammaW_zero`, `pullsTo_D`)
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

theorem endGammaW_zero_X3 (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (w : W)
    (h : P.gs * sqNorm w.2 ≤ Scales.rc P / 8) : endGammaW P φe w = 0 := by
  have hc : endCut P w.2 = 0 := by
    unfold endCut
    apply Real.smoothTransition.zero_of_nonpos
    have hrc : 0 < Scales.rc P := by unfold Scales.rc; exact div_pos P.LT_pos (by norm_num)
    rw [sub_nonpos, div_le_one hrc]
    nlinarith
  unfold endGammaW
  rw [hc, zero_smul]

theorem pullsTo_D_X3 (I : ConstructionInput) (om φc : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) (A B Cd : EndRough 3) (lo : ℝ)
    (hA : PullsTo I.P I.AH om A lo) (hB : PullsTo I.P I.AH φc B lo)
    (hC : PullsTo I.P I.AH (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) Cd lo) :
    PullsTo I.P I.AH (fun q ↦ (atPoint om q - atPoint φc q - atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3))
      (fun w ↦ A w - B w - Cd w) lo := by
  intro w h h1 h2
  have a := hA w h h1 h2
  have b := hB w h h1 h2
  have c := hC w h h1 h2
  show ((atPoint om ⟨endCore I.AH w, h⟩ - atPoint φc ⟨endCore I.AH w, h⟩ -
      atPoint (k := 3) (TauCeti.mextDeriv Γ) ⟨endCore I.AH w, h⟩ : Alt 3)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E7) (endCore I.AH) w) = A w - B w - Cd w
  rw [← a, ← b, ← c]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply]
  rfl

end Approx
end EinsteinSmallDiameter
