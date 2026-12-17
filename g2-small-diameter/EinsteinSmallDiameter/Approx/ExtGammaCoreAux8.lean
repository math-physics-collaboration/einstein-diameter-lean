import EinsteinSmallDiameter.Approx.ExtGammaCoreAux7

/-!
# X3: the reading of the Taub–NUT model `φ₁^TN` in the end chart

`tn1 i`, `tn3` are the readings of `endMuTN i` and `endPsiL` through the differential `Dv` of the unwrapped chart `ghChartW`, divided by
`κ`, `κ³`; `read_phi1_tn`: `s⁻³ ghReadW (m̃ φ₁^TN) = (m̃ g_s) • QS c (1/8) (tn1 1) (tn1 2) tn3` (same polynomial `QS` as for the `Y` side,
`Phi1RefReadingEnd14.reading_phi1X_end`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace X3e

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EGM9 EndDefs

local notation "𝓘₄" => 𝓘(ℝ, E4)
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- the differential of the unwrapped chart at `q` (on the unit ball). -/
noncomputable def Dv (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) : E7 →L[ℝ] W :=
  (chartT P n₀ s).prod (Gm P north x₀ ψ₀ s q)

/-- `κ⁻¹ μ_i^TN` read in the chart. -/
noncomputable def tn1 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (i : Fin 3) (q : E7) : Alt 1 :=
  (ghκ P s)⁻¹ • (endMuTN i (ghF P north x₀ ψ₀ s (wProj q))).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s q)

/-- `κ⁻³ Ψ_L^TN` read in the chart. -/
noncomputable def tn3 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) : Alt 3 :=
  (ghκ P s)⁻¹ ^ 3 • (endPsiL (ghF P north x₀ ψ₀ s (wProj q))).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s q)

theorem Dv_eq (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) :
    Dv P n₀ north x₀ ψ₀ s q = (chartT P n₀ s).prod (Gm P north x₀ ψ₀ s q) := rfl

theorem read_phi1_tn (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ Scales.mt P • endPhi1With P endPsiL w.1 w.2) v =
      (Scales.mt P * P.gs) • QS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (tn1 P n₀ north x₀ ψ₀ s 1)
        (tn1 P n₀ north x₀ ψ₀ s 2) (tn3 P n₀ north x₀ ψ₀ s) v := by
  have hgs := P.gs_pos.ne'
  have hκ := (ghκ_pos P h.1).ne'
  have hs := h.1
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set κ := ghκ P s with hκdef
  unfold ghReadW
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
  show s⁻¹ ^ 3 • (Scales.mt P • endPhi1With P endPsiL (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
    (Dv P n₀ north x₀ ψ₀ s v) = _
  have hL : ∀ j, (lamEnd P j (n₀ + chartT P n₀ s v)).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s v) =
      s • lamS c j v := fun j ↦ by
    rw [Dv_eq, read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv j, lamS_eq_oc]
  have hM1 : (endMuTN 1 (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s v) =
      κ • tn1 P n₀ north x₀ ψ₀ s 1 v := by
    unfold tn1; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have hM2 : (endMuTN 2 (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s v) =
      κ • tn1 P n₀ north x₀ ψ₀ s 2 v := by
    unfold tn1; rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have hP : (endPsiL (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Dv P n₀ north x₀ ψ₀ s v) =
      κ ^ 3 • tn3 P n₀ north x₀ ψ₀ s v := by
    unfold tn3; rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hκ, one_pow, one_smul]
  have hw2 : ∀ a b : EndForm 1, w2 a b = ContinuousAlternatingMap.wedge a b := fun a b ↦ rfl
  have hsum : (Scales.mt P • endPhi1With P endPsiL (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      (Dv P n₀ north x₀ ψ₀ s v) =
      (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge (tn1 P n₀ north x₀ ψ₀ s 1 v)
            (ContinuousAlternatingMap.wedge (lamS c 2 v) (lamS c 0 v)) +
        (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge (tn1 P n₀ north x₀ ψ₀ s 2 v)
            (ContinuousAlternatingMap.wedge (lamS c 0 v) (lamS c 1 v)) +
        (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) • tn3 P n₀ north x₀ ψ₀ s v := by
    unfold endPhi1With
    rw [cclW_smul, cclW_add, cclW_add, cclW_smul, cclW_smul, cclW_smul, hw2, hw2,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      hM1, hM2, hP]
    simp only [hL]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right]
    module
  have hκρ : κ = (1 / 8) * s / P.gs := by
    have := ghκ_rho P s
    field_simp; linarith
  have e1 : s⁻¹ ^ 3 * (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) = (Scales.mt P * P.gs) * (-2 * (1 / 8)) := by
    rw [hκρ]; field_simp
  have e2 : s⁻¹ ^ 3 * (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) = (Scales.mt P * P.gs) * (1 / 8) ^ 3 := by
    rw [hκρ]; field_simp
  rw [hsum, smul_add, smul_add, smul_smul, smul_smul, smul_smul, e1, e2]
  simp only [QS, lamS, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
    ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left]
  module

end X3e
end Approx
end EinsteinSmallDiameter
