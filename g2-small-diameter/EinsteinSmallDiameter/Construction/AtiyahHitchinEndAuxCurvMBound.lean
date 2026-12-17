import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMR
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMFrame

/-!
# The curvature bound at `(s, 0)` (helper file for `coordRm_model`)

`bound_z0`: `|R(x,y)w|²_G ≤ 96 (s²-2)⁻⁶ |x|²_G |y|²_G |w|²_G` at the point `(s,0)` (the model value `|Rm|² = 96/(t-2)⁶`), from the exact components `Rz_lkij` and the frame Cauchy-Schwarz inequality `frame_cs`.
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The diagonal of the model metric at `(s,0)`. -/
noncomputable def Gd (s : ℝ) : Fin 4 → ℝ := ![4 * (s ^ 2 - 2), 16 / (s ^ 2 - 2), 4 * (s ^ 2 - 2), 4 * (s ^ 2 - 2)]

theorem Gd_pos (s : ℝ) (hs : 2 < s ^ 2) (a : Fin 4) : 0 < Gd s a := by
  have : 0 < s ^ 2 - 2 := by linarith
  fin_cases a
  · show 0 < 4 * (s ^ 2 - 2); linarith
  · show 0 < 16 / (s ^ 2 - 2); exact div_pos (by norm_num) this
  · show 0 < 4 * (s ^ 2 - 2); linarith
  · show 0 < 4 * (s ^ 2 - 2); linarith

theorem normSqP_z0 (s : ℝ) (hs : 2 < s ^ 2) (x : Fin 4 → ℝ) : normSqP Pc (z0 s) x = ∑ a, Gd s a * x a ^ 2 := by
  have h := Pc_z0_diag s hs
  have e : ∀ a b, Pc (z0 s) a b = if a = b then Gd s a else 0 := by
    intro a b
    have := congrFun (congrFun h a) b
    simp only [Matrix.of_apply, Matrix.diagonal_apply] at this
    rw [this]
    split_ifs with hab
    · subst hab; rfl
    · rfl
  simp only [normSqP, Fin.sum_univ_four, e]
  simp
  ring

theorem Sz_00 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 0 * (coordRiem Pc (z0 s) 0 0 i j ^ 2 / (Gd s i * Gd s j * Gd s 0)) = 0 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_01 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 0 * (coordRiem Pc (z0 s) 0 1 i j ^ 2 / (Gd s i * Gd s j * Gd s 1)) = 16 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_02 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 0 * (coordRiem Pc (z0 s) 0 2 i j ^ 2 / (Gd s i * Gd s j * Gd s 2)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_03 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 0 * (coordRiem Pc (z0 s) 0 3 i j ^ 2 / (Gd s i * Gd s j * Gd s 3)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_10 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 1 * (coordRiem Pc (z0 s) 1 0 i j ^ 2 / (Gd s i * Gd s j * Gd s 0)) = 16 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_11 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 1 * (coordRiem Pc (z0 s) 1 1 i j ^ 2 / (Gd s i * Gd s j * Gd s 1)) = 0 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_12 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 1 * (coordRiem Pc (z0 s) 1 2 i j ^ 2 / (Gd s i * Gd s j * Gd s 2)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_13 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 1 * (coordRiem Pc (z0 s) 1 3 i j ^ 2 / (Gd s i * Gd s j * Gd s 3)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_20 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 2 * (coordRiem Pc (z0 s) 2 0 i j ^ 2 / (Gd s i * Gd s j * Gd s 0)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_21 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 2 * (coordRiem Pc (z0 s) 2 1 i j ^ 2 / (Gd s i * Gd s j * Gd s 1)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_22 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 2 * (coordRiem Pc (z0 s) 2 2 i j ^ 2 / (Gd s i * Gd s j * Gd s 2)) = 0 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_23 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 2 * (coordRiem Pc (z0 s) 2 3 i j ^ 2 / (Gd s i * Gd s j * Gd s 3)) = 16 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_30 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 3 * (coordRiem Pc (z0 s) 3 0 i j ^ 2 / (Gd s i * Gd s j * Gd s 0)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_31 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 3 * (coordRiem Pc (z0 s) 3 1 i j ^ 2 / (Gd s i * Gd s j * Gd s 1)) = 4 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_32 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 3 * (coordRiem Pc (z0 s) 3 2 i j ^ 2 / (Gd s i * Gd s j * Gd s 2)) = 16 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

theorem Sz_33 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ i, ∑ j, Gd s 3 * (coordRiem Pc (z0 s) 3 3 i j ^ 2 / (Gd s i * Gd s j * Gd s 3)) = 0 / (s ^ 2 - 2) ^ 6 := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_four]
  simp [hs, Gd]
  first | done | (field_simp; done) | (field_simp; ring)

/-- Table of the numerators of the frame sums. -/
noncomputable def qtab : Fin 4 → Fin 4 → ℝ :=
  ![![0, 16, 4, 4], ![16, 0, 4, 4], ![4, 4, 0, 16], ![4, 4, 16, 0]]

theorem Sz_all (s : ℝ) (hs : 2 < s ^ 2) (l k : Fin 4) :
    ∑ i, ∑ j, Gd s l * (coordRiem Pc (z0 s) l k i j ^ 2 / (Gd s i * Gd s j * Gd s k)) =
      qtab l k / (s ^ 2 - 2) ^ 6 := by
  fin_cases l <;> fin_cases k
  · simpa [qtab] using Sz_00 s hs
  · simpa [qtab] using Sz_01 s hs
  · simpa [qtab] using Sz_02 s hs
  · simpa [qtab] using Sz_03 s hs
  · simpa [qtab] using Sz_10 s hs
  · simpa [qtab] using Sz_11 s hs
  · simpa [qtab] using Sz_12 s hs
  · simpa [qtab] using Sz_13 s hs
  · simpa [qtab] using Sz_20 s hs
  · simpa [qtab] using Sz_21 s hs
  · simpa [qtab] using Sz_22 s hs
  · simpa [qtab] using Sz_23 s hs
  · simpa [qtab] using Sz_30 s hs
  · simpa [qtab] using Sz_31 s hs
  · simpa [qtab] using Sz_32 s hs
  · simpa [qtab] using Sz_33 s hs

theorem S_z0 (s : ℝ) (hs : 2 < s ^ 2) :
    ∑ l, ∑ k, ∑ i, ∑ j, Gd s l * (coordRiem Pc (z0 s) l k i j ^ 2 / (Gd s i * Gd s j * Gd s k)) =
      96 / (s ^ 2 - 2) ^ 6 := by
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Sz_all s hs l k]
  norm_num [Fin.sum_univ_four, qtab]
  try ring

/-- Curvature bound at `(s,0)` in the model norm (squared form). -/
theorem bound_z0 (s : ℝ) (hs : 2 < s ^ 2) (x y w : Fin 4 → ℝ) :
    normSqP Pc (z0 s) (coordRm Pc (z0 s) x y w) ≤
      96 / (s ^ 2 - 2) ^ 6 * (normSqP Pc (z0 s) x * normSqP Pc (z0 s) y * normSqP Pc (z0 s) w) := by
  have h := frame_cs (Gd s) (Gd_pos s hs) (fun l k i j => coordRiem Pc (z0 s) l k i j) x y w
  rw [S_z0 s hs] at h
  rw [normSqP_z0 s hs, normSqP_z0 s hs, normSqP_z0 s hs, normSqP_z0 s hs]
  exact h

end EinsteinSmallDiameter.Construction.AHEndAux
