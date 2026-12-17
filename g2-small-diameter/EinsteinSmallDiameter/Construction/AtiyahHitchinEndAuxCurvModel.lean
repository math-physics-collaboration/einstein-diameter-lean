import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvAlg
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModelPoly

open scoped ContDiff ComplexConjugate Matrix

/-!
# Lower bound for the Taub-NUT model metric (helper file for `coordRm_bound`)

`parseval`: the rows of the coframe `jacTm` are orthogonal, `|x|² = ∑ w_k (T x)_k²`; `QG_lower`: `g_TN ≥ (8/t) |·|²` for `t ≥ 4`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- Weights of Parseval's identity for the coframe `jacTm`. -/
noncomputable def wP (z : C2) (k : Fin 4) : ℝ := if k = 3 then sqNorm z / 16 else (4 * sqNorm z)⁻¹

theorem parseval (z : C2) (hz : 0 < sqNorm z) (x : Fin 4 → ℝ) :
    eNorm x = ∑ k, wP z k * (∑ a, jacTm z k a * x a) ^ 2 := by
  have hs := sqNorm_eq z
  rw [jacTm_eq]
  unfold eNorm wP
  simp only [Fin.sum_univ_four, jacTx]
  rw [hs] at hz ⊢
  set a := z.1.re; set b := z.1.im; set c := z.2.re; set d := z.2.im
  simp
  field_simp
  ring

theorem QG_eq (z : C2) (hz : 0 < sqNorm z) (x : Fin 4 → ℝ) :
    normSqP GTN z x = ∑ k, sfun k z * (∑ a, jacTm z k a * x a) ^ 2 := by
  have h : ∀ a b, GTN z a b = ∑ k : Fin 4, jacTm z k a * sfun k z * jacTm z k b := fun a b => by
    rw [GTN_eq_sum z hz a b]
    simp only [jacTm_eq_Tent z hz]
  unfold normSqP
  simp only [h, Fin.sum_univ_four]
  ring

theorem sfun_ge (z : C2) (hz : 4 ≤ sqNorm z) (k : Fin 4) : 1 / 2 ≤ sfun k z := by
  have ht : 0 < sqNorm z := by linarith
  have hV1 : Vfun z ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm z := by positivity
    linarith
  have hV2 : (1:ℝ)/2 ≤ Vfun z := by
    unfold Vfun
    have : 2 / sqNorm z ≤ 1/2 := by rw [div_le_iff₀ ht]; linarith
    linarith
  unfold sfun
  split_ifs
  · have : 1 ≤ (Vfun z)⁻¹ := one_le_inv_iff₀.2 ⟨by linarith, hV1⟩
    linarith
  · exact hV2

theorem wP_le (z : C2) (hz : 4 ≤ sqNorm z) (k : Fin 4) : wP z k ≤ sqNorm z / 16 := by
  have ht : 0 < sqNorm z := by linarith
  unfold wP
  split_ifs
  · exact le_refl _
  · rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [inv_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **Model lower bound**: `g_TN ≥ (8/t) |·|²` for `t ≥ 4`. -/
theorem QG_lower (z : C2) (hz : 4 ≤ sqNorm z) (x : Fin 4 → ℝ) :
    8 / sqNorm z * eNorm x ≤ normSqP GTN z x := by
  have ht : 0 < sqNorm z := by linarith
  rw [QG_eq z ht, parseval z ht x]
  have h1 : ∑ k, wP z k * (∑ a, jacTm z k a * x a) ^ 2 ≤ ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (wP_le z hz k) (sq_nonneg _)
  have h2 : ∑ k, (1 / 2 : ℝ) * (∑ a, jacTm z k a * x a) ^ 2 ≤ ∑ k, sfun k z * (∑ a, jacTm z k a * x a) ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (sfun_ge z hz k) (sq_nonneg _)
  have h3 : 8 / sqNorm z * ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 =
      ∑ k, (1 / 2 : ℝ) * (∑ a, jacTm z k a * x a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  calc 8 / sqNorm z * ∑ k, wP z k * (∑ a, jacTm z k a * x a) ^ 2
      ≤ 8 / sqNorm z * ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := h3
    _ ≤ _ := h2

end EinsteinSmallDiameter.Construction.AHEndAux
