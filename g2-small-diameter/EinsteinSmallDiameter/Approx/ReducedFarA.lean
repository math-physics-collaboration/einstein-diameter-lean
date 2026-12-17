import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.BulkTorsionReduce

/-!
# `kd_far`, `kd_mid`, `red_far`: proved sub-lemmas, part A

`rfa_formNorm_add` (= `ReducedFarSkel.kdf_formNorm_add`): `|cofr^* t|_{φ_add} ≤ C‖t‖` on `{r_min ≥ L_T/4}`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- `|cofr^* t|_{φ_add} ≤ C‖t‖` on `{r_min ≥ L_T/4}`, large `N`. -/
theorem rfa_formNorm_add (hI : FamilyScales Is) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : BulkCover (Is N).D,
      (Is N).P.LT / 4 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      ∀ t : Alt 4, formNorm (atPoint (phiAdd (Is N)) p) (pullAlt (cofr (Is N) p) t) ≤ C * ‖t‖ := by
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  obtain ⟨δ₂, K₂, hδ₂, hK₂0, hK₂⟩ := bt_stdForm_formNorm_le
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨Nc, hNc⟩ := bt_cvec_near hI hδ
  refine ⟨K₂, Nc, hK₂0, fun N hN p hp t ↦ ?_⟩
  have hLT := (Is N).P.LT_pos
  set y := bulkProj (Is N).D p with hy
  have hy64 : (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := by
    refine le_trans ?_ hp
    linarith
  obtain ⟨hnear, -⟩ := hNc N hN y hy64
  have hb1 : cvec (Is N).P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
    rw [mem_ball_iff_norm]; exact lt_of_lt_of_le hnear (min_le_left _ _)
  have hb2 : cvec (Is N).P y ∈ Metric.ball (1 : Fin 4 → ℝ) δ₂ := by
    rw [mem_ball_iff_norm]; exact lt_of_lt_of_le hnear (min_le_right _ _)
  have hposc : IsPositive (stdForm (cvec (Is N).P y)) := (hK₁ _ hb1).1
  obtain ⟨-, hnorm⟩ := bt_phiAdd_pos_norm (Is N) p hposc
  rw [hnorm]
  exact hK₂ _ hb2 t

end Approx
end EinsteinSmallDiameter
