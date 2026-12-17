import EinsteinSmallDiameter.Approx.ExtGammaMatchAux33

/-!
# `ExtGammaMatchAux34`: chart readings of `φ_prod^TN` and of `m̃φ₁^TN(Ψ_P)` (hat forms)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem read_endWTN (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    (P.gs ^ 2 • endWTN j (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 2 • ((1 / 64 : ℝ) • W2Hat P north x₀ s j v) := by
  rw [cclW_smul, ExtGammaMatch.endWTN_eq, compCLM_comp_X1, ContinuousLinearMap.snd_comp_prod,
    W2_comp P AH north x₀ ψ₀ s hi h hv]
  have e : P.gs ^ 2 * ghκ P s ^ 2 = (1 / 64 : ℝ) * s ^ 2 := by
    have := ghκ_rho P s
    have h2 : (P.gs * ghκ P s) ^ 2 = ((1 / 8) * s) ^ 2 := by rw [this]
    nlinarith [h2]
  rw [smul_smul, e]
  module

/-- the hat form `s⁻³ φ_prod^TN ∘ Dc`. -/
noncomputable def PhiPhat (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))
      (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 1 v))
        (oc (LamC (s * P.LT / (P.L2 * P.L3)) 2 v))) +
    (ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 0 v))
        ((1 / 64 : ℝ) • W2Hat P north x₀ s 0 v) +
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 1 v))
        ((1 / 64 : ℝ) • W2Hat P north x₀ s 1 v) +
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (LamC (s * P.LT / (P.L2 * P.L3)) 2 v))
        ((1 / 64 : ℝ) • W2Hat P north x₀ s 2 v))

/-- the summand `λ^i ∧ g_s²W_i` of `φ_prod^TN`. -/
noncomputable def Bterm (P : Params) (n : E3) (z : C2) (i : Fin 3) : EndForm 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamEnd P i n) (P.gs ^ 2 • endWTN i z)

theorem endPhiTN_eq (P : Params) (n : E3) (z : C2) :
    endPhiTN P n z = w3 (lamEnd P 0 n) (lamEnd P 1 n) (lamEnd P 2 n) + ∑ i : Fin 3, Bterm P n z i := rfl

theorem read_phiTN (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (endPhiTN P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 3 • PhiPhat P north x₀ s v := by
  have rl := read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv
  have rw3 := read_endWTN P AH n₀ north x₀ ψ₀ s hi h hv
  have term : ∀ i : Fin 3, (Bterm P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v)) i).compContinuousLinearMap
        ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      s ^ 3 • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (LamC (s * P.LT / (P.L2 * P.L3)) i v))
        ((1 / 64 : ℝ) • W2Hat P north x₀ s i v) := fun i ↦ by
    unfold Bterm
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, rl, rw3, ContinuousAlternatingMap.wedge_smul_left,
      ContinuousAlternatingMap.wedge_smul_right, smul_smul]
    congr 1; ring
  have r012 := read_w3 (a := lamEnd P 0 (n₀ + chartT P n₀ s v)) (b := lamEnd P 1 (n₀ + chartT P n₀ s v))
    (c := lamEnd P 2 (n₀ + chartT P n₀ s v)) ((chartT P n₀ s)) (Gm P north x₀ ψ₀ s v) s (rl 0) (rl 1) (rl 2)
  rw [endPhiTN_eq]
  simp only [Fin.sum_univ_three]
  rw [cclW_add, cclW_add, cclW_add, r012, term 0, term 1, term 2]
  unfold PhiPhat
  module

end EGM9
end Approx
end EinsteinSmallDiameter
