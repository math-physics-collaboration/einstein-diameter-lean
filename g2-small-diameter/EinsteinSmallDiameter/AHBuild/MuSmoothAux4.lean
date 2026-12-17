import EinsteinSmallDiameter.AHBuild.MuSmoothAux2

/-!
# Helpers for `MuSmooth.lean`, file 4: `P_c`, `Δ`, `ℓ`, `u`, `v` and the coefficient functions `cNu, c8, c3, c6`

Positivity of `P_c` on `(−1, 1)` and of `Δ` on `(−∞, 1)`; smoothness of all coefficient functions on
`(−1, 1)`. Helpers in the namespace `MuSmoothAux4`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHBuild.MuSmoothAux4

open MuSmoothAux2

theorem Pc_eq {μ : ℝ} (hμ : μ < 1) :
    Pc μ = 4 * Kmu μ * ((1 + μ) * Bmu μ + (1 - μ) * Dmu μ) := by
  have h2 := Emu_sub_mul_Kmu hμ
  have h3 := Kmu_eq_Dmu_add_Bmu hμ
  unfold Pc
  linear_combination (8 * Kmu μ) * h2 + (4 * Kmu μ * (1 - μ)) * h3

theorem Pc_pos {μ : ℝ} (hμ₁ : -1 < μ) (hμ : μ < 1) : 0 < Pc μ := by
  rw [Pc_eq hμ]
  have hK := Kmu_pos hμ
  have hB := Bmu_pos hμ
  have hD := Dmu_pos hμ
  have h1 : 0 < 1 + μ := by linarith
  have h2 : 0 < 1 - μ := by linarith
  positivity

theorem Dl_pos {μ : ℝ} (hμ : μ < 1) : 0 < Dl μ := by
  have hK := Kmu_pos hμ
  have hB := Bmu_pos hμ
  have hD := Dmu_pos hμ
  have h3 := Kmu_eq_Dmu_add_Bmu hμ
  unfold Dl
  have hDK : Dmu μ < Kmu μ := by linarith
  have hsq : Dmu μ ^ 2 < Kmu μ ^ 2 := by nlinarith
  rcases le_or_gt μ 0 with h | h
  · nlinarith [sq_nonneg (Dmu μ)]
  · nlinarith [sq_nonneg (Dmu μ)]

theorem alphaC_pos : 0 < alphaC := by
  unfold alphaC
  exact Real.sqrt_pos.2 (by norm_num)

theorem ellC_sq_sub {μ : ℝ} (hμ : μ ≤ 4 / 3) :
    ellC μ ^ 2 - alphaC ^ 2 * μ = 3 / 2 * (1 - μ) := by
  unfold ellC lamTop alphaC
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
  ring

theorem Pc_contDiffOn : ContDiffOn ℝ ∞ Pc (Set.Iio 1) := by
  have : Pc = fun μ => 4 * Kmu μ * (2 * Emu μ - (1 - μ) * Kmu μ) := rfl
  rw [this]
  exact (contDiffOn_const.mul Kmu_contDiffOn).mul
    ((contDiffOn_const.mul Emu_contDiffOn).sub
      ((contDiffOn_const.sub contDiffOn_id).mul Kmu_contDiffOn))

theorem Dl_contDiffOn : ContDiffOn ℝ ∞ Dl (Set.Iio 1) := by
  have : Dl = fun μ => Kmu μ ^ 2 - μ * Dmu μ ^ 2 := rfl
  rw [this]
  exact (Kmu_contDiffOn.pow 2).sub (contDiffOn_id.mul (Dmu_contDiffOn.pow 2))

theorem ellC_contDiffOn : ContDiffOn ℝ ∞ ellC (Set.Iio (4 / 3)) := by
  have : ellC = fun μ => 3 / 2 * Real.sqrt (2 / 3 - μ / 2) := rfl
  rw [this]
  intro μ hμ
  have hμ' : (0 : ℝ) < 2 / 3 - μ / 2 := by
    have : μ < 4 / 3 := hμ
    linarith
  have h : ContDiffAt ℝ ∞ (fun μ : ℝ => 2 / 3 - μ / 2) μ :=
    contDiffAt_const.sub (contDiffAt_id.div_const 2)
  exact (contDiffAt_const.mul (h.sqrt hμ'.ne')).contDiffWithinAt

theorem Iio_one_sub : Set.Iio (1 : ℝ) ⊆ Set.Iio (4 / 3) := fun x hx => by
  have : x < 1 := hx
  show x < 4 / 3
  linarith

theorem uC_contDiffOn : ContDiffOn ℝ ∞ uC (Set.Iio 1) := by
  have : uC = fun μ => Kmu μ * ellC μ - alphaC * μ * Dmu μ := rfl
  rw [this]
  exact (Kmu_contDiffOn.mul (ellC_contDiffOn.mono Iio_one_sub)).sub
    ((contDiffOn_const.mul contDiffOn_id).mul Dmu_contDiffOn)

theorem vC_contDiffOn : ContDiffOn ℝ ∞ vC (Set.Iio 1) := by
  have : vC = fun μ => alphaC * Kmu μ - Dmu μ * ellC μ := rfl
  rw [this]
  exact (contDiffOn_const.mul Kmu_contDiffOn).sub
    (Dmu_contDiffOn.mul (ellC_contDiffOn.mono Iio_one_sub))

theorem Ioo_sub : Set.Ioo (-1 : ℝ) 1 ⊆ Set.Iio 1 := fun _ hx => hx.2

theorem cNu_contDiffOn : ContDiffOn ℝ ∞ cNu (Set.Ioo (-1) 1) := by
  have : cNu = fun μ => 64 / 3 * Kmu μ ^ 2 * Dl μ / Pc μ := by
    funext μ; simp only [cNu]
  rw [this]
  exact ((contDiffOn_const.mul ((Kmu_contDiffOn.mono Ioo_sub).pow 2)).mul
    (Dl_contDiffOn.mono Ioo_sub)).div (Pc_contDiffOn.mono Ioo_sub)
    fun μ hμ => (Pc_pos hμ.1 hμ.2).ne'

theorem c8_contDiffOn : ContDiffOn ℝ ∞ c8 (Set.Ioo (-1) 1) := by
  have : c8 = fun μ => 128 / 9 * Bmu μ * Dl μ * (Pc μ + 4 * (1 - μ) * Kmu μ ^ 2) /
      ((1 - μ) ^ 2 * Kmu μ * Pc μ) := by
    funext μ; simp only [c8]
  rw [this]
  have hK := Kmu_contDiffOn.mono Ioo_sub
  have hP := Pc_contDiffOn.mono Ioo_sub
  have h1 : ContDiffOn ℝ ∞ (fun μ : ℝ => 1 - μ) (Set.Ioo (-1) 1) := contDiffOn_const.sub contDiffOn_id
  refine ((((contDiffOn_const.mul (Bmu_contDiffOn.mono Ioo_sub)).mul (Dl_contDiffOn.mono Ioo_sub)).mul
    (hP.add ((contDiffOn_const.mul h1).mul (hK.pow 2)))).div (((h1.pow 2).mul hK).mul hP) ?_)
  intro μ hμ
  have := Kmu_pos hμ.2
  have := Pc_pos hμ.1 hμ.2
  have : 0 < 1 - μ := by linarith [hμ.2]
  positivity

theorem denom_pos {μ : ℝ} (hμ : μ < 1) : 0 < Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2 := by
  rw [ellC_sq_sub (by linarith)]
  have := Dl_pos hμ
  have : 0 < 1 - μ := by linarith
  positivity

theorem denomC_contDiffOn :
    ContDiffOn ℝ ∞ (fun μ => Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2) (Set.Iio 1) :=
  Dl_contDiffOn.mul ((((ellC_contDiffOn.mono Iio_one_sub).pow 2).sub
    (contDiffOn_const.mul contDiffOn_id)).pow 2)

theorem c3_contDiffOn : ContDiffOn ℝ ∞ c3 (Set.Ioo (-1) 1) := by
  have : c3 = fun μ => Pc μ * (uC μ ^ 2 + μ * vC μ ^ 2) / (Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2) := by
    funext μ; simp only [c3]
  rw [this]
  exact ((Pc_contDiffOn.mul ((uC_contDiffOn.pow 2).add (contDiffOn_id.mul (vC_contDiffOn.pow 2)))).div
    denomC_contDiffOn fun μ hμ => (denom_pos hμ).ne').mono Ioo_sub

theorem c6_contDiffOn : ContDiffOn ℝ ∞ c6 (Set.Ioo (-1) 1) := by
  have : c6 = fun μ => 2 * Pc μ * uC μ * vC μ /
      (alphaC * Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2) := by
    funext μ; simp only [c6]
  rw [this]
  have hd : ContDiffOn ℝ ∞ (fun μ => alphaC * Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2) (Set.Iio 1) := by
    have := contDiffOn_const (c := alphaC) (𝕜 := ℝ) (n := ∞) (s := Set.Iio (1 : ℝ)) |>.mul denomC_contDiffOn
    refine this.congr fun μ _ => ?_
    ring
  exact ((((contDiffOn_const.mul Pc_contDiffOn).mul uC_contDiffOn).mul vC_contDiffOn).div hd
    fun μ hμ => by
      have := denom_pos hμ
      have := alphaC_pos
      have : 0 < alphaC * Dl μ * (ellC μ ^ 2 - alphaC ^ 2 * μ) ^ 2 := by
        rw [mul_assoc]; positivity
      exact this.ne').mono Ioo_sub

end EinsteinSmallDiameter.AHBuild.MuSmoothAux4
