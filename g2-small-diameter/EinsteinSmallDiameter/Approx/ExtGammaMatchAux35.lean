import EinsteinSmallDiameter.Approx.ExtGammaMatchAux34

/-!
# `ExtGammaMatchAux35`: chart reading of `m̃φ₁^TN(Ψ_P)`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- hat array of `μ_i`. -/
noncomputable def MuC (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (i : Fin 3) (v : E7) : Fin 7 → ℝ := fun k ↦
  (1 / 2 : ℝ) * IwC P north x₀ s (i + 1) (i + 2) v k + (-(1 / 2) : ℝ) * IwC P north x₀ s (i + 2) (i + 1) v k

theorem read_endIW (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (a b : Fin 3) :
    (endIW a b (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = ghκ P s • oc (IwC P north x₀ s a b v) := by
  rw [ExtGammaMatch.endIW_eq, sndForm_read, al7_iwL P AH north x₀ ψ₀ s hi h hv]

theorem read_endMuTN (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (i : Fin 3) :
    (endMuTN i (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = ghκ P s • oc (MuC P north x₀ s i v) := by
  have e : endMuTN i (ghF P north x₀ ψ₀ s (wProj v)) = (1 / 2 : ℝ) •
      (endIW (i + 1) (i + 2) (ghF P north x₀ ψ₀ s (wProj v)) - endIW (i + 2) (i + 1) (ghF P north x₀ ψ₀ s (wProj v))) := rfl
  rw [e, cclW_smul, cclW_sub, read_endIW P AH n₀ north x₀ ψ₀ s hi h hv, read_endIW P AH n₀ north x₀ ψ₀ s hi h hv]
  unfold MuC
  rw [oc_comb]
  module

theorem psiP2_eq (z : C2) :
    ExtGammaMatch.psiP2 z = (-9 : ℝ) • ExtGammaMatch.aC 0 z + (4 : ℝ) • ExtGammaMatch.aC 1 z + (4 : ℝ) • ExtGammaMatch.aC 2 z := by
  unfold ExtGammaMatch.psiP2
  ext v
  simp
  ring

theorem read_endPsiP (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (endPsiP (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      ghκ P s ^ 3 • ((-9 : ℝ) • aHat P north x₀ s 0 v + (4 : ℝ) • aHat P north x₀ s 1 v + (4 : ℝ) • aHat P north x₀ s 2 v) := by
  have hz := sq_gt_two P AH north x₀ ψ₀ s hi h hv
  rw [ExtGammaMatch.endPsiP_eq _ hz, compCLM_comp_X1, ContinuousLinearMap.snd_comp_prod, psiP2_eq, cclW_add, cclW_add,
    cclW_smul, cclW_smul, cclW_smul, aC_comp P AH north x₀ ψ₀ s hi h hv, aC_comp P AH north x₀ ψ₀ s hi h hv,
    aC_comp P AH north x₀ ψ₀ s hi h hv]
  module

/-- the hat form `s⁻³ φ₁^TN(Ψ_P)/(g_s) ∘ Dc` (so that `s⁻³ m̃ φ₁ ∘ Dc = m̃ g_s · Phi1hat`). -/
noncomputable def Phi1hat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 3 :=
  (-(1 / 4) : ℝ) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (MuC P north x₀ s 1 v))
      (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 2 v))
        (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))) +
    (-(1 / 4) : ℝ) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (MuC P north x₀ s 2 v))
      (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))
        (oc (LamC (s * P.LT / (P.L2 * P.L3)) 1 v))) +
    (1 / 512 : ℝ) • ((-9 : ℝ) • aHat P north x₀ s 0 v + (4 : ℝ) • aHat P north x₀ s 1 v + (4 : ℝ) • aHat P north x₀ s 2 v)

theorem read_phi1 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (Scales.mt P • endPhi1With P endPsiP (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 3 • ((Scales.mt P * P.gs) • Phi1hat P north x₀ s v) := by
  have rl := read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv
  have rm := read_endMuTN P AH n₀ north x₀ ψ₀ s hi h hv
  have rp := read_endPsiP P AH n₀ north x₀ ψ₀ s hi h hv
  have e1 : P.gs ^ 2 * ghκ P s = P.gs * s / 8 := by
    have := ghκ_rho P s; calc P.gs ^ 2 * ghκ P s = P.gs * (P.gs * ghκ P s) := by ring
      _ = _ := by rw [this]; ring
  have e3 : P.gs ^ 4 * ghκ P s ^ 3 = P.gs * s ^ 3 / 512 := by
    have := ghκ_rho P s; calc P.gs ^ 4 * ghκ P s ^ 3 = P.gs * (P.gs * ghκ P s) ^ 3 := by ring
      _ = _ := by rw [this]; ring
  have t1 : (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endMuTN 1 (ghF P north x₀ ψ₀ s (wProj v)))
      (w2 (lamEnd P 2 (n₀ + chartT P n₀ s v)) (lamEnd P 0 (n₀ + chartT P n₀ s v)))).compContinuousLinearMap
        ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      (ghκ P s * s ^ 2) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (MuC P north x₀ s 1 v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 2 v))
          (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))) := by
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, rm, read_w2 _ _ s (rl 2) (rl 0),
      ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  have t2 : (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endMuTN 2 (ghF P north x₀ ψ₀ s (wProj v)))
      (w2 (lamEnd P 0 (n₀ + chartT P n₀ s v)) (lamEnd P 1 (n₀ + chartT P n₀ s v)))).compContinuousLinearMap
        ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      (ghκ P s * s ^ 2) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (MuC P north x₀ s 2 v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))
          (oc (LamC (s * P.LT / (P.L2 * P.L3)) 1 v))) := by
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, rm, read_w2 _ _ s (rl 0) (rl 1),
      ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  unfold endPhi1With
  rw [cclW_smul, cclW_add, cclW_add, cclW_smul, cclW_smul, cclW_smul, t1, t2, rp]
  unfold Phi1hat
  simp only [smul_add, smul_smul]
  have a1 : Scales.mt P * (-2 * P.gs ^ 2 * (ghκ P s * s ^ 2)) = s ^ 3 * (Scales.mt P * P.gs * (-(1 / 4))) := by
    calc Scales.mt P * (-2 * P.gs ^ 2 * (ghκ P s * s ^ 2)) = -2 * Scales.mt P * s ^ 2 * (P.gs ^ 2 * ghκ P s) := by ring
      _ = _ := by rw [e1]; ring
  have a3 : ∀ c : ℝ, Scales.mt P * (P.gs ^ 4 * (ghκ P s ^ 3 * c)) = s ^ 3 * (Scales.mt P * P.gs * (1 / 512 * c)) := by
    intro c
    calc Scales.mt P * (P.gs ^ 4 * (ghκ P s ^ 3 * c)) = Scales.mt P * c * (P.gs ^ 4 * ghκ P s ^ 3) := by ring
      _ = _ := by rw [e3]; ring
  rw [a1, a3 (-9), a3 4]

end EGM9
end Approx
end EinsteinSmallDiameter
