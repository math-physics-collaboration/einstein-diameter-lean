import EinsteinSmallDiameter.Approx.ExtGammaMatchAux20

/-!
# `ExtGammaMatchAux21`: readings of `λ^j`, `GamF`, and the coefficients `ζ_i` in the chart
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

section ccl
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem cclW_add {k : ℕ} (G : E7 →L[ℝ] F') (a b : F' [⋀^Fin k]→L[ℝ] ℝ) :
    (a + b).compContinuousLinearMap G = a.compContinuousLinearMap G + b.compContinuousLinearMap G := by
  ext v; simp

theorem cclW_sub {k : ℕ} (G : E7 →L[ℝ] F') (a b : F' [⋀^Fin k]→L[ℝ] ℝ) :
    (a - b).compContinuousLinearMap G = a.compContinuousLinearMap G - b.compContinuousLinearMap G := by
  ext v; simp

theorem cclW_smul {k : ℕ} (G : E7 →L[ℝ] F') (c : ℝ) (a : F' [⋀^Fin k]→L[ℝ] ℝ) :
    (c • a).compContinuousLinearMap G = c • a.compContinuousLinearMap G := by
  ext v; simp

end ccl

theorem lamEnd_comp (P : Params) (n : E3) (j : Fin 3) (T : E7 →L[ℝ] E3) (G : E7 →L[ℝ] C2) :
    (lamEnd P j n).compContinuousLinearMap (T.prod G) =
      (lamN P j n).compContinuousLinearMap (show E7 →L[ℝ] TangentSpace 𝓘(ℝ, E3) n from T) := by
  ext m
  obtain ⟨p, rfl⟩ : ∃ p, m = ![p] := ⟨m 0, by funext i; fin_cases i; rfl⟩
  have e1 : (fun i : Fin 1 ↦ (T.prod G) (![p] i)) = ![(T.prod G) p] := by funext i; fin_cases i; rfl
  show lamEnd P j n (fun i ↦ (T.prod G) (![p] i)) = lamN P j n (fun i ↦ T (![p] i))
  rw [e1]
  obtain ⟨l0, l1, l2⟩ := lamN_apply P n (fun i ↦ T (![p] i))
  fin_cases j
  · show lamEnd P 0 n ![(T.prod G) p] = lamN P 0 n (fun i ↦ T (![p] i))
    rw [l0]; simp [lamEnd_apply0]
  · show lamEnd P 1 n ![(T.prod G) p] = lamN P 1 n (fun i ↦ T (![p] i))
    rw [l1]; simp [lamEnd_apply1]
  · show lamEnd P 2 n ![(T.prod G) p] = lamN P 2 n (fun i ↦ T (![p] i))
    rw [l2]; simp [lamEnd_apply2]

/-- coefficient array of `lamS c j v`. -/
noncomputable def LamC (c : ℝ) (j : Fin 3) (v : E7) : Fin 7 → ℝ :=
  match j with
  | 0 => ![0, 1, 0, -(c * E7.coord 2 v), 0, 0, 0]
  | 1 => ![0, 0, 1, 0, 0, 0, 0]
  | 2 => ![0, 0, 0, 1, 0, 0, 0]

theorem lamS_eq_oc (c : ℝ) (j : Fin 3) (v : E7) : lamS c j v = oc (LamC c j v) := by
  fin_cases j <;> simp [lamS, LamC, oc, Fin.sum_univ_succ]

theorem read_lamEnd (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (j : Fin 3) :
    (lamEnd P j (n₀ + chartT P n₀ s v)).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) =
      s • oc (LamC (s * P.LT / (P.L2 * P.L3)) j v) := by
  rw [lamEnd_comp, ← lamS_eq_oc]
  exact reading_lam_cpt P n₀ s v j

/-- the chart reading of `λ^{i+1}∧λ^{i+2} + g_s² W_i` divided by `s²`. -/
noncomputable def FA (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (i : Fin 3) (v : E7) : Alt 2 :=
  ContinuousAlternatingMap.wedge (oc (LamC (s * P.LT / (P.L2 * P.L3)) (i + 1) v))
      (oc (LamC (s * P.LT / (P.L2 * P.L3)) (i + 2) v)) + (1 / 64 : ℝ) • W2Hat P north x₀ s i v

theorem GamF_read (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) (i : Fin 3) :
    (GamF P (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v)) i).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s ^ 2 • FA P north x₀ s i v := by
  unfold GamF FA
  rw [cclW_add, cclW_smul]
  have hw : w2 (lamEnd P (i + 1) (n₀ + chartT P n₀ s v)) (lamEnd P (i + 2) (n₀ + chartT P n₀ s v)) =
      ContinuousAlternatingMap.wedge (lamEnd P (i + 1) (n₀ + chartT P n₀ s v)) (lamEnd P (i + 2) (n₀ + chartT P n₀ s v)) := rfl
  rw [hw, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv,
    read_lamEnd P AH n₀ north x₀ ψ₀ s hi h hv, ExtGammaMatch.endWTN_eq, compCLM_comp_X1,
    ContinuousLinearMap.snd_comp_prod, W2_comp P AH north x₀ ψ₀ s hi h hv,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right]
  have e : P.gs ^ 2 * ghκ P s ^ 2 = (1 / 64 : ℝ) * s ^ 2 := by
    have := ghκ_rho P s
    have h2 : (P.gs * ghκ P s) ^ 2 = ((1 / 8) * s) ^ 2 := by rw [this]
    nlinarith [h2]
  simp only [smul_add, smul_smul]
  rw [e]
  module

end EGM9
end Approx
end EinsteinSmallDiameter
