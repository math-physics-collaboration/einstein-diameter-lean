import EinsteinSmallDiameter.Approx.ReducedFarAlg2
import EinsteinSmallDiameter.Existence.SymbolBridgeAux3
import EinsteinSmallDiameter.Models.Hypotheses

/-!
# Standard-frame algebra for `red_far`, part 3: the exact identity

`s8c_id a`: `∗₀(d k_a + 2 Θ'₀ k_a) + 2 Σ_b 𝖬_{ab} k_b = 0` in the standard frame with `m̃ = 1` (`d k_a = rfbS a (F0s 1) 1`),
i.e. `∗₀P₀ k_a = τ₀ Σ 𝖬_{ab} k_b` with `τ₀ = −2`, `𝖬 = s8cM`, `det 𝖬 = −15/4` (`s8cM_det`).
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion G2

/-- The matrix `𝖬 = −½𝖬₀` of the approximate-kernel lemma in the basis `k_a`. -/
noncomputable def s8cM : Matrix (Fin 7) (Fin 7) ℝ :=
  !![2/3, -11/6, 11/6, -2/3, -2/3, -2/3, -2/3;
     -11/6, 2/3, -13/6, 1/3, 1/3, 1/3, 1/3;
     11/6, -13/6, 2/3, -1/3, -1/3, -1/3, -1/3;
     -2/3, 1/3, -1/3, 2/3, -1/3, -1/3, -1/3;
     -2/3, 1/3, -1/3, -1/3, 2/3, -1/3, -1/3;
     -2/3, 1/3, -1/3, -1/3, -1/3, 2/3, -1/3;
     -2/3, 1/3, -1/3, -1/3, -1/3, -1/3, 2/3]

/-- The inverse of `s8cM`. -/
noncomputable def s8cMinv : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-11/15, -3/5, 3/5, 4/15, 4/15, 4/15, 4/15;
     -3/5, -11/15, 1/15, 2/5, 2/5, 2/5, 2/5;
     3/5, 1/15, -11/15, -2/5, -2/5, -2/5, -2/5;
     4/15, 2/5, -2/5, 4/15, -11/15, -11/15, -11/15;
     4/15, 2/5, -2/5, -11/15, 4/15, -11/15, -11/15;
     4/15, 2/5, -2/5, -11/15, -11/15, 4/15, -11/15;
     4/15, 2/5, -2/5, -11/15, -11/15, -11/15, 4/15]

theorem s8cM_mul_inv : s8cM * s8cMinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s8cM, s8cMinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem s8cM_isUnit : IsUnit s8cM.det := by
  have h := congrArg Matrix.det s8cM_mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- `∗₀` on the four-form `s8cK4 b`. -/
theorem s8c_star43_K4 (b : Fin 7) :
    o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (s8cK4 b) = (s8cSg b : ℝ) • s8cK b := by
  have h := o7.formHodgeStar_formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (deg7 (show 4 + 3 = 7 from rfl)) (s8cK b)
  rw [s8c_star_K b, map_smul, show ((-1 : ℝ)) ^ (3 * 4) = 1 by norm_num, one_smul] at h
  have hs : ((s8cSg b : ℝ)) * (s8cSg b : ℝ) = 1 := by
    fin_cases b <;> norm_num [s8cSg]
  calc o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (s8cK4 b)
      = ((s8cSg b : ℝ) * (s8cSg b : ℝ)) • o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (s8cK4 b) := by
        rw [hs, one_smul]
    _ = (s8cSg b : ℝ) • ((s8cSg b : ℝ) • o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (s8cK4 b)) := by
        rw [smul_smul]
    _ = _ := by rw [h]

/-- **The exact identity** `∗₀(d k_a + 2Θ'₀ k_a) + 2Σ_b 𝖬_{ab}k_b = 0`. -/
theorem s8c_id_aux (a : Fin 7) :
    o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (rfbS a (F0s 1) 1 +
      (2 : ℝ) • o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (s8cK a))) +
      (2 : ℝ) • ∑ b, s8cM a b • s8cK b = 0 := by
  have hss : o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl))
      (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (s8cK a))) = opS (s8cK a) := by
    have h := o7.formHodgeStar_formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (deg7 (show 4 + 3 = 7 from rfl))
      (opS (s8cK a))
    rw [show ((-1 : ℝ)) ^ (3 * 4) = 1 by norm_num, one_smul] at h
    exact h
  have k0 := s8c_star43_K4 0
  have k1 := s8c_star43_K4 1
  have k2 := s8c_star43_K4 2
  have k3 := s8c_star43_K4 3
  have k4 := s8c_star43_K4 4
  have k5 := s8c_star43_K4 5
  have k6 := s8c_star43_K4 6
  simp only [s8cK4, s8cK, s8cSg] at k0 k1 k2 k3 k4 k5 k6
  rw [map_add, map_smul, hss, s8c_opS a]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [s8c_Y0, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y1, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y2, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y3, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y4, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y5, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module
  · simp only [s8c_Y6, map_sub, map_add, map_smul, k0, k1, k2, k3, k4, k5, k6]
    simp only [Fin.sum_univ_seven, s8cM, s8cS, s8cK]
    norm_num
    module

end Approx
end EinsteinSmallDiameter
