import EinsteinSmallDiameter.Approx.VolumeCoreAux5
import EinsteinSmallDiameter.Approx.VolumeCoreAux6

/-! Helpers for `VolumeCore` (V4): the Gram determinant of `φ_prod` on the coordinate split. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.CoreFrame Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `D v` viewed as a tangent vector of `Y` at `y` (both are `E4`). -/
def vcaTan {AH : AtiyahHitchinData} (y : AH.Y) (D : E4 →L[ℝ] E4) (v : E4) : TangentSpace 𝓘₄ y := D v

theorem vcaTan_zero {AH : AtiyahHitchinData} (y : AH.Y) (D : E4 →L[ℝ] E4) : vcaTan y D 0 = 0 :=
  map_zero D

/-- The `3 × 3` matrix of `Λ_n` in the standard basis. -/
noncomputable def vcaLmat (P : Params) (n : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k i => dpaLam P n (EuclideanSpace.single i (1 : ℝ)) k

theorem vcaLmat_det (P : Params) (n : E3) : (vcaLmat P n).det = P.LT * P.L2 * P.L3 := by
  have : vcaLmat P n = !![P.LT, 0, -(P.LT * n 1); 0, P.L2, 0; 0, 0, P.L3] := by
    ext k i
    fin_cases k <;> fin_cases i <;> simp [vcaLmat, dpaLam_apply, Pi.single_apply]
  rw [this, Matrix.det_fin_three]
  simp


theorem vca_gram_det (P : Params) (Y : CoreY) (q : CoreCover P Y.ah) (y : Y.ah.Y) (hy : q.1.2 = y)
    (D : E4 →L[ℝ] E4) :
    (Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint (phiProd P Y.ah) q)
      (e37 (tProj (E7.e i), D (wProj (E7.e i)))) (e37 (tProj (E7.e j), D (wProj (E7.e j))))).det =
      (P.LT * P.L2 * P.L3) ^ 2 * (P.gs ^ 2) ^ 4 *
        (Matrix.gram ℝ (fun k : Fin 4 => vcaTan y D (EuclideanSpace.single k (1 : ℝ)))).det := by
  subst hy
  set M := Matrix.of fun i j : Fin 7 => Assembly.formInner (atPoint (phiProd P Y.ah) q)
      (e37 (tProj (E7.e i), D (wProj (E7.e i)))) (e37 (tProj (E7.e j), D (wProj (E7.e j)))) with hM
  rw [← Matrix.det_submatrix_equiv_self vcaσ M]
  have hblock : M.submatrix vcaσ vcaσ = Matrix.fromBlocks ((vcaLmat P q.1.1).transpose * vcaLmat P q.1.1) 0 0
      (P.gs ^ 2 • Matrix.gram ℝ (fun k : Fin 4 => vcaTan q.1.2 D (EuclideanSpace.single k (1 : ℝ)))) := by
    have hent : ∀ i j : Fin 7, M i j = ∑ k : Fin 3, dpaLam P q.1.1 (tProj (E7.e i)) k * dpaLam P q.1.1 (tProj (E7.e j)) k +
        P.gs ^ 2 * inner ℝ (vcaTan q.1.2 D (wProj (E7.e i))) (vcaTan q.1.2 D (wProj (E7.e j))) :=
      fun i j => vca_prod_bilin P Y q _ _ _ _
    have hD0 : vcaTan q.1.2 D 0 = 0 := vcaTan_zero _ _
    have hL0 : ∀ k, dpaLam P q.1.1 (0 : E3) k = 0 := fun k => by simp [dpaLam_apply]
    ext i j
    rcases i with a | b <;> rcases j with a' | b'
    · rw [Matrix.submatrix_apply, hent, vca_tProj_e_inl, vca_tProj_e_inl, vca_wProj_e_inl, hD0]
      simp [Matrix.mul_apply, vcaLmat, Matrix.transpose_apply]
    · rw [Matrix.submatrix_apply, hent, vca_tProj_e_inl, vca_tProj_e_inr, vca_wProj_e_inl, vca_wProj_e_inr, hD0]
      simp [hL0]
    · rw [Matrix.submatrix_apply, hent, vca_tProj_e_inr, vca_tProj_e_inl, vca_wProj_e_inr, vca_wProj_e_inl, hD0]
      simp [hL0]
    · rw [Matrix.submatrix_apply, hent, vca_tProj_e_inr, vca_tProj_e_inr, vca_wProj_e_inr, vca_wProj_e_inr]
      simp only [hL0, mul_zero, Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_transpose, vcaLmat_det,
    Matrix.det_smul, Fintype.card_fin]
  ring

end Approx
end EinsteinSmallDiameter
