import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHBuild.Equivariance

/-!
# Lemmas F7, F8, F10: `r` is continuous, nonnegative and rotation invariant

All statements are about the `E4`-level function `y ↦ rOfMu (muOfS (Sinv y))` on `Yset`.
-/

open scoped ContDiff Manifold
open EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.FieldsF7

theorem mem_Yset_iff (y : E4) : y ∈ Yset ↔ -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := Iff.rfl

theorem mu_mem {y : E4} (hy : y ∈ Yset) : 0 ≤ muOfS (Sinv y) ∧ muOfS (Sinv y) < 1 :=
  ⟨muOfS_nonneg (Sinv_symm y) (Sinv_trace y) (Sinv_norm y), muOfS_lt_one hy⟩

/-- `rOfMu` is continuous at every `μ < 1`. -/
theorem rOfMu_continuousAt {μ : ℝ} (hμ : μ < 1) : ContinuousAt rOfMu μ := by
  have hK : ContinuousAt Kmu μ :=
    Kmu_contDiffOn.continuousOn.continuousAt (Iio_mem_nhds hμ)
  have : rOfMu = fun μ => 2 * (1 + Real.sqrt μ) * Kmu μ := by
    funext μ
    unfold rOfMu
    rfl
  rw [this]
  exact (continuousAt_const.mul (continuousAt_const.add Real.continuous_sqrt.continuousAt)).mul hK

theorem rE4_continuousAt {y : E4} (hy : y ∈ Yset) :
    ContinuousAt (fun y : E4 => rOfMu (muOfS (Sinv y))) y := by
  have h1 : ContinuousAt muOfS (Sinv y) := (muOfS_contDiffAt hy).continuousAt
  have h2 : ContinuousAt (fun y : E4 => muOfS (Sinv y)) y :=
    h1.comp (contDiff_Sinv.continuous.continuousAt)
  exact ContinuousAt.comp (g := rOfMu) (f := fun y : E4 => muOfS (Sinv y))
    (rOfMu_continuousAt (mu_mem hy).2) h2

/-- **F7.** -/
theorem r_continuous' : Continuous fun y : ↥Yset => rOfMu (muOfS (Sinv (y : E4))) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (g := fun y : E4 => rOfMu (muOfS (Sinv y))) (f := fun y : ↥Yset => (y : E4))
    (rE4_continuousAt y.2) continuous_subtypeVal.continuousAt

/-- **F8.** -/
theorem rE4_nonneg {y : E4} (hy : y ∈ Yset) : 0 ≤ rOfMu (muOfS (Sinv y)) := by
  obtain ⟨h0, h1⟩ := mu_mem hy
  have : rOfMu (muOfS (Sinv y)) = 2 * (1 + Real.sqrt (muOfS (Sinv y))) * Kmu (muOfS (Sinv y)) := by
    unfold rOfMu
    rfl
  rw [this]
  have := Kmu_pos h1
  positivity

/-- **F10.** -/
theorem rE4_rot (A : SO3) {y : E4} (hy : y ∈ Yset) :
    rOfMu (muOfS (Sinv (rotE4 A y))) = rOfMu (muOfS (Sinv y)) := by
  have hS := onS4_Sinv y
  have hc := onS4_conj A hS
  have hd : mdet (mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A))) ≠ -1 / (3 * Real.sqrt 6) := by
    have := mdet_cjg (isOrth_ofSO3 A) (Sinv y)
    unfold cjg at this
    rw [this]
    exact ne_of_gt hy
  have h := Sinv_stereo_of_mdet_ne hc hd
  have h2 : Sinv (rotE4 A y) = mmul (mmul (ofSO3 A) (Sinv y)) (mT (ofSO3 A)) := by
    unfold rotE4
    exact h
  rw [h2]
  have := muOfS_cjg (isOrth_ofSO3 A) (Sinv y)
  unfold cjg at this
  rw [this]

end EinsteinSmallDiameter.AHBuild.FieldsF7
