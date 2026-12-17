import EinsteinSmallDiameter.Approx.ExtGammaMatchAux35

/-!
# `ExtGammaMatchAux36`: the reading of `D_A = φ_A − φ_prod^TN − m̃φ₁^TN(Ψ_P) − dγ_A` in hat arrays
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- the hat form of `dγ_A`. -/
noncomputable def Phidhat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 3 :=
  Scales.mt P • (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 0 v)) (FA P north x₀ s 0 v) +
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 1 v)) (FA P north x₀ s 1 v) +
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dzc P x₀ s 2 v)) (FA P north x₀ s 2 v))

theorem read_matchA (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ endPhiA P w.1 w.2 - endPhiTN P w.1 w.2 - Scales.mt P • endPhi1With P endPsiP w.1 w.2 -
        extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) v =
      PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v := by
  have hd := read_dgamma P AH n₀ north x₀ ψ₀ s hi h hv
  have hs : s ≠ 0 := h.1.ne'
  have e3 : s ^ 3 * s⁻¹ ^ 3 = 1 := by field_simp
  have hd' : (extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) (ghChartW P n₀ north x₀ ψ₀ s v)).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 3 • Phidhat P north x₀ s v := by
    unfold ghReadW at hd
    beta_reduce at hd
    rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv] at hd
    unfold Phidhat
    rw [← hd, smul_smul, e3, one_smul]
  unfold ghReadW
  beta_reduce
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv, cclW_sub, cclW_sub, cclW_sub]
  have a1 := read_phiA P AH n₀ north x₀ ψ₀ s hi h hv
  have a2 := read_phiTN P AH n₀ north x₀ ψ₀ s hi h hv
  have a3 := read_phi1 P AH n₀ north x₀ ψ₀ s hi h hv
  show s⁻¹ ^ 3 • _ = _
  have b1 : (ghChartW P n₀ north x₀ ψ₀ s v).1 = n₀ + chartT P n₀ s v := rfl
  have b2 : (ghChartW P n₀ north x₀ ψ₀ s v).2 = ghF P north x₀ ψ₀ s (wProj v) := rfl
  rw [b1, b2] at *
  rw [a1, a2, a3, hd']
  have e3' : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  simp only [smul_sub, smul_smul, ← mul_assoc, e3', one_mul, one_smul]

end EGM9
end Approx
end EinsteinSmallDiameter
