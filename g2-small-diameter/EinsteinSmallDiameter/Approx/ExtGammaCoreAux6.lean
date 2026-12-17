import EinsteinSmallDiameter.Approx.ExtGammaCoreAux5
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux3
import EinsteinSmallDiameter.Approx.Phi1RefReadingBase
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKill
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd25
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux1

/-!
# X3: pull-back of `φ_core^TN` to `W` (`phiCoreTN_pullsTo`)

Differential of `endCore` in the product coordinates (`e37.symm (D endCore v) = (v.1, D endMap v.2)`), pull-back of the
`λⁱ` and of `yForm (WT i)`; assembly.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

namespace X3d

theorem endCore_fst (AH : AtiyahHitchinData) (w : W) (hw : AH.R₁ < sqNorm w.2) (v : W) :
    (e37.symm (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w v)).1 = v.1 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, W) 𝓘₇ (endCore AH) w :=
    (endCore_contMDiffAt_X1 AH w hw).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (endCore AH w) :=
    ((pr2_contMDiff_fst AH).mdifferentiable (by simp)) _
  have h := mfderiv_comp (I := 𝓘(ℝ, W)) (I' := 𝓘₇) (I'' := 𝓘(ℝ, E3)) w hf hmd
  have key := congrArg (fun L => L v) h
  have h2 : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E3) (fun q : W => q.1) w v = v.1 := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L => L v) (ContinuousLinearMap.fst ℝ E3 C2).fderiv
  exact ((ccp_mfderiv_fst_prod (AHEndFacts.coreYOfEnd AH) (endCore AH w) _).symm.trans key.symm).trans h2

theorem endCore_snd (AH : AtiyahHitchinData) (w : W) (hw : AH.R₁ < sqNorm w.2) (v : W) :
    (e37.symm (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w v)).2 =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 v.2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, W) 𝓘₇ (endCore AH) w :=
    (endCore_contMDiffAt_X1 AH w hw).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) (endCore AH w) :=
    ((pr2_contMDiff_snd AH).mdifferentiable (by simp)) _
  have h := mfderiv_comp (I := 𝓘(ℝ, W)) (I' := 𝓘₇) (I'' := 𝓘₄) w hf hmd
  have key := congrArg (fun L => L v) h
  have hm : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 :=
    (endMap_contMDiffAt' AH hw).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, C2) (fun q : W => q.2) w :=
    ((contDiff_snd.contMDiff (n := ∞)).mdifferentiableAt (by simp))
  have h' := mfderiv_comp (I := 𝓘(ℝ, W)) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) w hm hs
  have key' := congrArg (fun L => L v) h'
  have h3 : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, C2) (fun q : W => q.2) w v = v.2 := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L => L v) (ContinuousLinearMap.snd ℝ E3 C2).fderiv
  have e : ((Prod.snd : E3 × AH.Y → AH.Y) ∘ endCore AH) = AH.endMap ∘ (fun q : W => q.2) := rfl
  have key2 : (mfderiv 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) (endCore AH w))
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w v) = mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 v.2 := by
    refine key.symm.trans ?_
    rw [e]
    refine key'.trans ?_
    exact congrArg (fun u => (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2) u) h3
  exact (coreN_mfderiv_snd (AHEndFacts.coreYOfEnd AH) (endCore AH w) _).symm.trans key2

theorem lam_pull (P : Params) (AH : AtiyahHitchinData) (i : Fin 3) (w : W) (hw : AH.R₁ < sqNorm w.2)
    (h : endCore AH w ∈ coreCoverOpens P AH) :
    (lam P AH i ⟨endCore AH w, h⟩ : Alt 1).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) =
      lamEnd P i w.1 := by
  ext v
  change (lam P AH i ⟨endCore AH w, h⟩ : Alt 1) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = _
  unfold lam atPoint
  refine Eq.trans (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘(ℝ, E3)) (fun q : CoreCover P AH ↦ q.1.1) (lamN P i)
    ⟨endCore AH w, h⟩ (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) ?_
  have e : ∀ j : Fin 1, mfderiv 𝓘₇ 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) ⟨endCore AH w, h⟩
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = (v j).1 := fun j ↦
    (ccp_mfderiv_fst P (AHEndFacts.coreYOfEnd AH) ⟨endCore AH w, h⟩ _).trans (endCore_fst AH w hw (v j))
  simp only [e]
  fin_cases i
  · simp only [lamN, lamEnd, dn, dnW, fstForm]
    rfl
  · rfl
  · rfl

theorem cl_add {E' E : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℝ E'] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (D : E' →L[ℝ] E) (a b : E [⋀^Fin k]→L[ℝ] ℝ) :
    (a + b).compContinuousLinearMap D = a.compContinuousLinearMap D + b.compContinuousLinearMap D := by
  ext v; rfl

theorem cl_smul {E' E : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℝ E'] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (D : E' →L[ℝ] E) (c : ℝ) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    (c • a).compContinuousLinearMap D = c • a.compContinuousLinearMap D := by
  ext v; rfl

theorem cl_add7 {k : ℕ} (D : W →L[ℝ] E7) (a b : Alt k) :
    (a + b).compContinuousLinearMap D = a.compContinuousLinearMap D + b.compContinuousLinearMap D := by
  ext v; rfl

theorem cl_smul7 {k : ℕ} (D : W →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    (c • a).compContinuousLinearMap D = c • a.compContinuousLinearMap D := by
  ext v; rfl

theorem yform_pull (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (hWT : IsTNTriple AH WT) (i : Fin 3) (w : W) (hw : 2 * AH.R₁ < sqNorm w.2)
    (h : endCore AH w ∈ coreCoverOpens P AH) :
    (yForm AH P (WT i) ⟨endCore AH w, h⟩ : Alt 2).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) = endWTN i w.2 := by
  have hR : AH.R₁ < sqNorm w.2 := by linarith [AH.two_lt_R₁]
  ext v
  change (yForm AH P (WT i) ⟨endCore AH w, h⟩ : Alt 2) (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = _
  unfold yForm atPoint
  refine Eq.trans (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₄) (fun q : CoreCover P AH ↦ q.1.2) (WT i)
    ⟨endCore AH w, h⟩ (fun j => mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) ?_
  have e : ∀ j : Fin 2, mfderiv 𝓘₇ 𝓘₄ (fun q : CoreCover P AH ↦ q.1.2) ⟨endCore AH w, h⟩
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j)) = mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v j).2 := fun j ↦
    (ccp_mfderiv_snd P (AHEndFacts.coreYOfEnd AH) ⟨endCore AH w, h⟩ _).trans (endCore_snd AH w hR (v j))
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  have e' : (fun j => mfderiv 𝓘₇ 𝓘₄ (fun q : CoreCover P AH ↦ q.1.2) ⟨endCore AH w, h⟩
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w (v j))) =
      ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v 0).2, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (v 1).2] := by
    funext j; fin_cases j
    · exact e 0
    · exact e 1
  rw [e']
  have hA := Phi1RR2.alt2_expand AH w.2 (WT i (AH.endMap w.2)) (v 0).2 (v 1).2
  have hB : (fun a b : Fin 4 => WT i (AH.endMap w.2) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis a),
      mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis b)]) = fun a b => WTN i w.2 (basis a) (basis b) := by
    funext a b; exact hWT.2 i w.2 hw a b
  have hB' : ∀ a b : Fin 4, WT i (AH.endMap w.2) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis a),
      mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap w.2 (basis b)] = WTN i w.2 (basis a) (basis b) := fun a b => congrFun (congrFun hB a) b
  refine hA.trans ?_
  simp only [hB']
  rw [← Phi1RR2.WTN_expand]
  have h5 := ExtGammaMatch.endWTN_apply i w.2 (v 0) (v 1)
  rw [← h5]
  exact congrArg (fun u => endWTN i w.2 u) hv.symm

theorem phiProdTN_eq3 (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (q : CoreCover P AH) :
    (atPoint (phiProdTN P AH WT) q : Alt 3) =
      w12 (lam P AH 0 q) (w11 (lam P AH 1 q) (lam P AH 2 q)) +
        (w12 (lam P AH 0 q) (P.gs ^ 2 • yForm AH P (WT 0) q : Alt 2) +
          w12 (lam P AH 1 q) (P.gs ^ 2 • yForm AH P (WT 1) q : Alt 2) +
          w12 (lam P AH 2 q) (P.gs ^ 2 • yForm AH P (WT 2) q : Alt 2)) := by
  show (w12 (lam P AH 0 q) (w11 (lam P AH 1 q) (lam P AH 2 q)) +
    ∑ i : Fin 3, w12 (lam P AH i q) (P.gs ^ 2 • yForm AH P (WT i) q) : Alt 3) = _
  rw [Fin.sum_univ_three]

theorem phiCoreTN_pullsTo_X3 (I : ConstructionInput) (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) I.AH.Y ℝ 2)
    (hWT : IsTNTriple I.AH WT) (F : Fam) :
    PullsTo I.P I.AH (phiCoreTN I WT F)
      (fun w ↦ endPhiTN I.P w.1 w.2 + Scales.mt I.P • endCorePull I.AH (phi1X I.P I.AH) w +
        aCoreN I F w.1 • lam123W I.P w.1) (3 * I.P.gs * I.AH.R₁) := by
  intro w h h1 h2
  have hgs := I.P.gs_pos
  have hR2 : 2 * I.AH.R₁ < sqNorm w.2 := by
    have := I.AH.two_lt_R₁
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D : W →L[ℝ] E7, D = mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w := ⟨_, rfl⟩
  have hl : ∀ i, (lam I.P I.AH i ⟨endCore I.AH w, h⟩ : Alt 1).compContinuousLinearMap D = lamEnd I.P i w.1 :=
    fun i => hD ▸ lam_pull I.P I.AH i w (by linarith [I.AH.two_lt_R₁]) h
  have hy : ∀ i, (yForm I.AH I.P (WT i) ⟨endCore I.AH w, h⟩ : Alt 2).compContinuousLinearMap D = endWTN i w.2 :=
    fun i => hD ▸ yform_pull I.P I.AH WT hWT i w hR2 h
  have h123 : (w12 (lam I.P I.AH 0 ⟨endCore I.AH w, h⟩) (w11 (lam I.P I.AH 1 ⟨endCore I.AH w, h⟩)
      (lam I.P I.AH 2 ⟨endCore I.AH w, h⟩)) : Alt 3).compContinuousLinearMap D =
      w3 (lamEnd I.P 0 w.1) (lamEnd I.P 1 w.1) (lamEnd I.P 2 w.1) := by
    unfold w12 w11 w3
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      hl, hl, hl]
  have hprod : ∀ i, (w12 (lam I.P I.AH i ⟨endCore I.AH w, h⟩)
      (I.P.gs ^ 2 • yForm I.AH I.P (WT i) ⟨endCore I.AH w, h⟩ : Alt 2) : Alt 3).compContinuousLinearMap D =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd I.P i w.1) ((I.P.gs ^ 2) • endWTN i w.2) := by
    intro i
    unfold w12
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, hl, cl_smul7, hy]
  have hphi1 : (atPoint (phi1 I.AH I.P) ⟨endCore I.AH w, h⟩ : Alt 3) = phi1X I.P I.AH (endCore I.AH w) :=
    phi1_eq_X I.P I.AH ⟨endCore I.AH w, h⟩
  have hphi1' : (atPoint (phi1 I.AH I.P) ⟨endCore I.AH w, h⟩ : Alt 3).compContinuousLinearMap D =
      endCorePull I.AH (phi1X I.P I.AH) w := by
    rw [hphi1, hD]; rfl
  have hQ : phiCoreTN I WT F ⟨endCore I.AH w, h⟩ =
      ((atPoint (phiProdTN I.P I.AH WT) ⟨endCore I.AH w, h⟩ : Alt 3) +
        Scales.mt I.P • (atPoint (phi1 I.AH I.P) ⟨endCore I.AH w, h⟩ : Alt 3) +
        aCoreN I F w.1 • (w12 (lam I.P I.AH 0 ⟨endCore I.AH w, h⟩) (w11 (lam I.P I.AH 1 ⟨endCore I.AH w, h⟩)
          (lam I.P I.AH 2 ⟨endCore I.AH w, h⟩)) : Alt 3) : Alt 3) := rfl
  show (phiCoreTN I WT F ⟨endCore I.AH w, h⟩ : Alt 3).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w) = _
  rw [← hD, hQ]
  erw [cl_add7, cl_add7, cl_smul7, cl_smul7, h123, hphi1', phiProdTN_eq3, cl_add7, cl_add7, cl_add7, h123,
    hprod, hprod, hprod]
  show _ = endPhiTN I.P w.1 w.2 + Scales.mt I.P • endCorePull I.AH (phi1X I.P I.AH) w +
    aCoreN I F w.1 • lam123W I.P w.1
  rw [X3b.endPhiTN_eq, Fin.sum_univ_three]
  unfold lam123W
  abel

end X3d

end Approx
end EinsteinSmallDiameter
