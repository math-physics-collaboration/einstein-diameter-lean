import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvG

/-!
# Closed form of the model metric (helper file for `coordRm_model`)

`GTN z = 4(t-2) I + (8/(t-2) - 4) n nᵀ`, `n = i z` (`t = |z|²`, `t > 2`).
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- `J z = i z` in the real coordinates: `(-u1, u0, -u3, u2)`. -/
noncomputable def nv (z : C2) (a : Fin 4) : ℝ :=
  ![-(ucoord 1 z), ucoord 0 z, -(ucoord 3 z), ucoord 2 z] a

/-- closed form of the model metric: `4(t-2) δ + (8/(t-2) - 4) n nᵀ`. -/
noncomputable def Pc (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b =>
  (if a = b then 4 * (sqNorm z - 2) else 0) + (8 / (sqNorm z - 2) - 4) * nv z a * nv z b

theorem GTN_eq_Pc (z : C2) (hz : 2 < sqNorm z) (a b : Fin 4) : GTN z a b = Pc z a b := by
  have h := congrFun (congrFun (gTN_eq_TLT z) a) b
  simp only [Matrix.of_apply] at h
  unfold GTN
  rw [h]
  have hs := sqNorm_eq z
  have h0 : sqNorm z ≠ 0 := by linarith
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
  rw [jacTm_eq]
  unfold Pc nv ucoord
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, hV, jacTx]
  rw [hs] at h0 h2
  fin_cases a <;> fin_cases b <;>
  simp [hs] <;> field_simp <;> ring

end EinsteinSmallDiameter.Construction.AHEndAux
