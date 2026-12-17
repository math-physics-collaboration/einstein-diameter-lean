import EinsteinSmallDiameter.AHBuild.Space
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Frame
import EinsteinSmallDiameter.AHBuild.Landen

/-!
# L7, lemmas F0a-c, F1, F2 of `Fields.lean` (helpers)
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild
namespace FieldsF0Aux1

theorem mem_Yset_iff (y : E4) : y ∈ Yset ↔ -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := Iff.rfl

/-- `stereo S ∈ Yset` for `S ∈ S⁴` with `det S > −1/(3√6)`. -/
theorem stereo_mem {S : M3} (hS : OnS4 S) (hd : -1 / (3 * Real.sqrt 6) < mdet S) :
    stereo S ∈ Yset := by
  rw [mem_Yset_iff, Sinv_stereo_of_mdet_ne hS (ne_of_gt hd)]
  exact hd

theorem cjg_eq (A : SO3) (S : M3) :
    mmul (mmul (ofSO3 A) S) (mT (ofSO3 A)) = cjg (ofSO3 A) S := rfl

theorem rotE4_eq (A : SO3) (y : E4) : rotE4 A y = stereo (cjg (ofSO3 A) (Sinv y)) := by
  unfold rotE4; rfl

theorem ofM_ofSO3 (A : SO3) : ofM (ofSO3 A) = (A : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; rfl

theorem ofSO3_one : ofSO3 1 = mId := by
  apply ofM_inj
  rw [ofM_ofSO3, ofM_mId]; rfl

theorem ofSO3_mul (A B : SO3) : ofSO3 (A * B) = mmul (ofSO3 A) (ofSO3 B) := by
  apply ofM_inj
  rw [ofM_mmul, ofM_ofSO3, ofM_ofSO3, ofM_ofSO3]; rfl

theorem cjg_one (S : M3) : cjg (ofSO3 1) S = S := by
  apply ofM_inj
  rw [ofSO3_one, ofM_cjg, ofM_mId]
  simp

theorem cjg_mul (A B : SO3) (S : M3) :
    cjg (ofSO3 (A * B)) S = cjg (ofSO3 A) (cjg (ofSO3 B) S) := by
  apply ofM_inj
  rw [ofSO3_mul, ofM_cjg, ofM_cjg, ofM_cjg, ofM_mmul, Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

theorem mdet_cjg_so3 (A : SO3) (S : M3) : mdet (cjg (ofSO3 A) S) = mdet S :=
  mdet_cjg (isOrth_ofSO3 A) S

theorem onS4_cjg (A : SO3) {S : M3} (hS : OnS4 S) : OnS4 (cjg (ofSO3 A) S) :=
  onS4_conj A hS

/-- F0a. -/
theorem rotE4_mem (A : SO3) {y : E4} (hy : y ∈ Yset) : rotE4 A y ∈ Yset := by
  rw [rotE4_eq]
  apply stereo_mem (onS4_cjg A (onS4_Sinv y))
  rw [mdet_cjg_so3]
  exact hy

theorem mdet_LamK1_gt {k1 : ℝ} (hk : k1 ^ 2 < 1) :
    -1 / (3 * Real.sqrt 6) < mdet (LamK1 k1) := by
  rw [mdet_LamK1]
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hl := lamTop_gt hk
  set l := lamTop (k1 ^ 2)
  set s := Real.sqrt 6
  have hu : (1 / s) ^ 2 = 1 / 6 := by rw [div_pow, hs]; norm_num
  have hu0 : 0 < 1 / s := by positivity
  set u := 1 / s with hu_def
  have hmid : -1 / (3 * s) = -(u / 3) := by rw [hu_def]; field_simp
  rw [hmid]
  have h1 : 0 < l - u := by linarith
  have hl0 : 0 < l := lt_trans hu0 hl
  have key : l ^ 3 - l / 2 - (-(u / 3)) = (l - u) ^ 2 * (l + 2 * u) := by
    linear_combination (3 * l - 2 * u) * hu
  have : 0 < (l - u) ^ 2 * (l + 2 * u) := by positivity
  linarith

theorem PhiZ_eq (z : C2) (hz : z ≠ 0) :
    ∃ A : SO3, PhiZ z = cjg (ofSO3 A) (LamK1 (k1OfT (sqNorm z))) := by
  have hpos : 0 < sqNorm z :=
    lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (sqNorm_ne_zero_of_ne hz).symm
  refine ⟨⟨Rz z, ModelDaAux1.Rz_mem' hpos⟩, ?_⟩
  unfold PhiZ cjg
  rfl

/-- F0b. -/
theorem paramE4_mem {z : C2} (hz : Real.pi < sqNorm z) : paramE4 z ∈ Yset := by
  have hz0 : z ≠ 0 := by
    intro h
    have : sqNorm z = 0 := by rw [h]; simp [sqNorm]
    linarith [Real.pi_pos]
  obtain ⟨A, hA⟩ := PhiZ_eq z hz0
  have hk := k1OfT_mem hz
  have hk2 : k1OfT (sqNorm z) ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hk3 : k1OfT (sqNorm z) ^ 2 ≤ 4 / 3 := by linarith
  have hon : OnS4 (PhiZ z) := by
    rw [hA]; exact onS4_cjg A (onS4_LamK1 hk3)
  have hd : -1 / (3 * Real.sqrt 6) < mdet (PhiZ z) := by
    rw [hA, mdet_cjg_so3]; exact mdet_LamK1_gt hk2
  unfold paramE4
  exact stereo_mem hon hd

/-- F0c. -/
theorem base_mem : stereo (LamK1 0) ∈ Yset := by
  have h : (0 : ℝ) ^ 2 < 1 := by norm_num
  exact stereo_mem (onS4_LamK1 (by norm_num)) (mdet_LamK1_gt h)

/-- F1 on `E4`. -/
theorem rotE4_one (y : E4) : rotE4 1 y = y := by
  rw [rotE4_eq, cjg_one, stereo_Sinv]

/-- F2 on `E4` (for `y ∈ Yset`). -/
theorem rotE4_mul (A B : SO3) {y : E4} (hy : y ∈ Yset) :
    rotE4 (A * B) y = rotE4 A (rotE4 B y) := by
  rw [rotE4_eq, rotE4_eq, rotE4_eq, cjg_mul]
  have h : mdet (cjg (ofSO3 B) (Sinv y)) ≠ -1 / (3 * Real.sqrt 6) := by
    rw [mdet_cjg_so3]
    exact ne_of_gt hy
  rw [Sinv_stereo_of_mdet_ne (onS4_cjg B (onS4_Sinv y)) h]

end FieldsF0Aux1
end EinsteinSmallDiameter.AHBuild
