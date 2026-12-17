import EinsteinSmallDiameter.Approx.ExtGammaMatchAux19
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# `ExtGammaMatchAux20`: `ι_Z φ_prod^TN` explicitly (`γ_A = m̃ Σ ζ_i (λ^{i+1,i+2} + g_s² W_i)`)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem wedge12_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin 2]→L[ℝ] ℝ) (v0 v1 v2 : E) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) φ ψ ![v0, v1, v2] =
      φ ![v0] * ψ ![v1, v2] - φ ![v1] * ψ ![v0, v2] + φ ![v2] * ψ ![v0, v1] := by
  obtain ⟨a, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).surjective φ
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge a ψ ![v0, v1, v2]
  have e : (![v0, v1, v2] ∘ Fin.cast (show 1 + 2 = 2 + 1 by omega)) = ![v0, v1, v2] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [← h]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have r1 : Fin.removeNth 1 ![v0, v1, v2] = ![v0, v2] := by funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![v0, v1, v2] = ![v0, v1] := by funext i; fin_cases i <;> rfl
  rw [r1, r2]; ring

theorem lamEnd_apply0 (P : Params) (n : E3) (p : W) : lamEnd P 0 n ![p] = P.LT * (p.1 0 - n 1 * p.1 2) := by
  simp [lamEnd, dnW, fstForm]

theorem lamEnd_apply1 (P : Params) (n : E3) (p : W) : lamEnd P 1 n ![p] = P.L2 * p.1 1 := by
  simp [lamEnd, dnW, fstForm]

theorem lamEnd_apply2 (P : Params) (n : E3) (p : W) : lamEnd P 2 n ![p] = P.L3 * p.1 2 := by
  simp [lamEnd, dnW, fstForm]

/-- the frame components `ζ_i = λ^i(Z)`: `(−X⁴X⁵, 4X⁵X⁶, 4X⁴X⁶)`. -/
noncomputable def zeta (P : Params) (z : C2) : Fin 3 → ℝ :=
  ![-(endX P z 0 * endX P z 1), 4 * (endX P z 1 * endX P z 2), 4 * (endX P z 0 * endX P z 2)]

/-- `λ^{i+1} ∧ λ^{i+2} + g_s² W_i`. -/
noncomputable def GamF (P : Params) (n : E3) (z : C2) (i : Fin 3) : EndForm 2 :=
  w2 (lamEnd P (i + 1) n) (lamEnd P (i + 2) n) + (P.gs ^ 2) • endWTN i z

theorem lamEnd_Z (P : Params) (n : E3) (z : C2) :
    lamEnd P 0 n ![endZ P n z] = zeta P z 0 ∧ lamEnd P 1 n ![endZ P n z] = zeta P z 1 ∧
      lamEnd P 2 n ![endZ P n z] = zeta P z 2 := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [lamEnd_apply0]; simp [endZ, zeta]; field_simp; ring
  · rw [lamEnd_apply1]; simp [endZ, zeta]; field_simp
  · rw [lamEnd_apply2]; simp [endZ, zeta]; field_simp

theorem endPhiTN_apply (P : Params) (n : E3) (z : C2) (a b c : W) :
    endPhiTN P n z ![a, b, c] =
      lamEnd P 0 n ![a] * (lamEnd P 1 n ![b] * lamEnd P 2 n ![c] - lamEnd P 1 n ![c] * lamEnd P 2 n ![b]) -
        lamEnd P 0 n ![b] * (lamEnd P 1 n ![a] * lamEnd P 2 n ![c] - lamEnd P 1 n ![c] * lamEnd P 2 n ![a]) +
        lamEnd P 0 n ![c] * (lamEnd P 1 n ![a] * lamEnd P 2 n ![b] - lamEnd P 1 n ![b] * lamEnd P 2 n ![a]) +
      ∑ i : Fin 3, (lamEnd P i n ![a] * (P.gs ^ 2 * endWTN i z ![b, c]) -
        lamEnd P i n ![b] * (P.gs ^ 2 * endWTN i z ![a, c]) +
        lamEnd P i n ![c] * (P.gs ^ 2 * endWTN i z ![a, b])) := by
  unfold endPhiTN w3
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply, wedge12_apply]
  simp only [wedge12_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have e : ∀ x y : W, (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (lamEnd P 1 n) (lamEnd P 2 n)) ![x, y] =
      lamEnd P 1 n ![x] * lamEnd P 2 n ![y] - lamEnd P 1 n ![y] * lamEnd P 2 n ![x] := fun x y ↦
    ExtGammaMatch.w2_apply _ _ x y
  rw [e, e, e]
  rfl

theorem endWTN_Z0 (P : Params) (n : E3) (z : C2) (j : Fin 3) (q : W) : endWTN j z ![endZ P n z, q] = 0 := by
  rw [ExtGammaMatch.endWTN_apply]
  simp [endZ, WTN, theta]

theorem endGammaA_eq (P : Params) (n : E3) (z : C2) :
    endGammaA P n z = Scales.mt P • (zeta P z 0 • GamF P n z 0 + zeta P z 1 • GamF P n z 1 + zeta P z 2 • GamF P n z 2) := by
  unfold endGammaA
  congr 1
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  obtain ⟨l0, l1, l2⟩ := lamEnd_Z P n z
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have e : (Matrix.vecCons (endZ P n z) ![v 0, v 1] : Fin 3 → W) = ![endZ P n z, v 0, v 1] := rfl
  rw [e, endPhiTN_apply]
  simp only [GamF, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ExtGammaMatch.w2_apply, Fin.sum_univ_three, l0, l1, l2, endWTN_Z0]
  have f1 : (0 : Fin 3) + 1 = 1 := rfl
  have f2 : (0 : Fin 3) + 2 = 2 := rfl
  have f3 : (1 : Fin 3) + 1 = 2 := rfl
  have f4 : (1 : Fin 3) + 2 = 0 := rfl
  have f5 : (2 : Fin 3) + 1 = 0 := rfl
  have f6 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [f1, f2, f3, f4, f5, f6]
  ring

end EGM9
end Approx
end EinsteinSmallDiameter
