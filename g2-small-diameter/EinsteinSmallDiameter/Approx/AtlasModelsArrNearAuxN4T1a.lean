import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Defs
import EinsteinSmallDiameter.Approx.Phi1RefReading

/-!
# `arrN_GE`, term (a), part 1: `endCore^* φ_prod^TN = φ_prod^TN` in `W` (without the core cover)

`n4a_prodTN_pull`: for a Taub–NUT triple `WT` and `2R₁ < |z|²`, `endCorePull (phiProdTNX WT) = endPhiTN` (copy of the
`φ_prod^TN` part of `X3d.phiCoreTN_pullsTo_X3`, with the product forms `LamX`, `YFX` on `ℝ³ × Y` instead of the core-cover
forms, so that no `endCore w ∈ CoreCover` is needed).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem n4a_lamX_pull (P : Params) (AH : AtiyahHitchinData) (i : Fin 3) (w : W) (hw : AH.R₁ < sqNorm w.2) :
    (atPoint (LamX P AH i) (endCore AH w) : Alt 1).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) = lamEnd P i w.1 := by
  ext v
  change (atPoint (LamX P AH i) (endCore AH w) : Alt 1) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = _
  unfold LamX atPoint
  refine Eq.trans (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (Prod.fst : E3 × AH.Y → E3) (lamN P i)
    (endCore AH w) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) ?_
  have e : ∀ j : Fin 1, mfderiv 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (endCore AH w)
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = (v j).1 := fun j ↦
    (ccp_mfderiv_fst_prod (AHEndFacts.coreYOfEnd AH) (endCore AH w) _).trans (X3d.endCore_fst AH w hw (v j))
  simp only [e]
  fin_cases i
  · simp only [lamN, lamEnd, dn, dnW, fstForm]
    rfl
  · rfl
  · rfl

theorem n4a_yfx_pull (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (hWT : IsTNTriple AH WT) (i : Fin 3) (w : W) (hw : 2 * AH.R₁ < sqNorm w.2) :
    (atPoint (YFX AH (WT i)) (endCore AH w) : Alt 2).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) = endWTN i w.2 := by
  have hR : AH.R₁ < sqNorm w.2 := by linarith [AH.two_lt_R₁]
  ext v
  change (atPoint (YFX AH (WT i)) (endCore AH w) : Alt 2) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = _
  unfold YFX atPoint
  refine Eq.trans (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₄) (Prod.snd : E3 × AH.Y → AH.Y) (WT i)
    (endCore AH w) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) ?_
  have e : ∀ j : Fin 2, mfderiv 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) (endCore AH w)
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v j).2 := fun j ↦
    (coreN_mfderiv_snd (AHEndFacts.coreYOfEnd AH) (endCore AH w) _).trans (X3d.endCore_snd AH w hR (v j))
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  have e' : (fun j => mfderiv 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) (endCore AH w)
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) =
      ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v 0).2, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v 1).2] := by
    funext j; fin_cases j
    · exact e 0
    · exact e 1
  rw [e']
  have hA := Phi1RR2.alt2_expand AH w.2 (WT i (AH.endMap w.2)) (v 0).2 (v 1).2
  have hB' : ∀ a b : Fin 4, WT i (AH.endMap w.2) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis a),
      mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis b)] = WTN i w.2 (basis a) (basis b) := fun a b => hWT.2 i w.2 hw a b
  refine hA.trans ?_
  simp only [hB']
  rw [← Phi1RR2.WTN_expand]
  have h5 := ExtGammaMatch.endWTN_apply i w.2 (v 0) (v 1)
  rw [← h5]
  exact congrArg (fun u => endWTN i w.2 u) hv.symm

theorem n4a_prodTN_pull (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (hWT : IsTNTriple AH WT) (w : W) (hw : 2 * AH.R₁ < sqNorm w.2) :
    endCorePull AH (Phi1RR2.phiProdTNX P AH WT) w = endPhiTN P w.1 w.2 := by
  have hR : AH.R₁ < sqNorm w.2 := by linarith [AH.two_lt_R₁]
  obtain ⟨D, hD⟩ : ∃ D : W →L[ℝ] E7, D = mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w := ⟨_, rfl⟩
  have hl : ∀ i, (atPoint (LamX P AH i) (endCore AH w) : Alt 1).compContinuousLinearMap D = lamEnd P i w.1 :=
    fun i => hD ▸ n4a_lamX_pull P AH i w hR
  have hy : ∀ i, (atPoint (YFX AH (WT i)) (endCore AH w) : Alt 2).compContinuousLinearMap D = endWTN i w.2 :=
    fun i => hD ▸ n4a_yfx_pull P AH WT hWT i w hw
  have hW : ∀ i, (atPoint (Phi1RR2.WcTX P AH WT i) (endCore AH w) : Alt 2) =
      P.gs ^ 2 • (atPoint (YFX AH (WT i)) (endCore AH w) : Alt 2) := fun i => rfl
  have h123 : (w12 (atPoint (LamX P AH 0) (endCore AH w)) (w11 (atPoint (LamX P AH 1) (endCore AH w))
      (atPoint (LamX P AH 2) (endCore AH w))) : Alt 3).compContinuousLinearMap D =
      w3 (lamEnd P 0 w.1) (lamEnd P 1 w.1) (lamEnd P 2 w.1) := by
    unfold w12 w11 w3
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      hl, hl, hl]
  have hprod : ∀ i, (w12 (atPoint (LamX P AH i) (endCore AH w)) (atPoint (Phi1RR2.WcTX P AH WT i) (endCore AH w)) :
      Alt 3).compContinuousLinearMap D =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i w.1) ((P.gs ^ 2) • endWTN i w.2) := by
    intro i
    unfold w12
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, hl, hW, X3d.cl_smul7, hy]
  show (atPoint (Phi1RR2.phiProdTNX P AH WT) (endCore AH w) : Alt 3).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) = _
  rw [← hD, phiProdTNX_apply]
  erw [X3d.cl_add7, X3d.cl_add7, X3d.cl_add7, h123, hprod, hprod, hprod]
  rw [EGM9.endPhiTN_eq, Fin.sum_univ_three]
  rfl

end ArrNearN4
end Approx
end EinsteinSmallDiameter
