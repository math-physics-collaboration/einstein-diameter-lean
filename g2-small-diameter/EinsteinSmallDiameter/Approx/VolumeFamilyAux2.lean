import EinsteinSmallDiameter.Approx.VolumeFamilyAux1
import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Approx.VolumeBase
import EinsteinSmallDiameter.Approx.VolumeDefs

/-!
# Helpers for `VolumeFamily`: the lower bound of `Vol(M)`
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- `Vol(M) ≥ c g_s L_T² L_b⁴` for large `k` (proof of `vol_lower'`). -/
theorem vfa_vol_lower (hI : FamilyScales Is) (Sf : SolFamily Is) : VolLowerSpec hI Sf := by
  obtain ⟨W, hWm, hW0, hWt, hWr, hwand⟩ := vb_far_wandering
  obtain ⟨k₀, hk₀⟩ := vfa_bulk_speed_far_lower hI Sf
  set vW : ℝ := (volume W).toReal with hvW
  have hvW0 : 0 < vW := ENNReal.toReal_pos hW0.ne' hWt.ne
  refine ⟨Real.sqrt (1 / 2) ^ 7 * (2 * Real.pi) * vW, k₀, by positivity, fun k hk => ?_⟩
  set I := Is (k + Sf.N₀) with hIdef
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hLb := fam_LT_lt hI (k + Sf.N₀)
  have hτ := fam_τ₀_ne (Is := Is) (k + Sf.N₀)
  have hLT := I.P.LT_pos
  have hmin : ∀ z ∈ W, I.P.LT ≤ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) := fun z hz =>
    le_trans (by have := I.P.L2_ge; have := I.P.L3_ge; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
                 exact le_min (by linarith) (by linarith))
      (hWr z hz I.P.L2 I.P.L3 I.P.LT I.P.L2_pos I.P.L3_pos I.P.LT_pos)
  have hR : ∀ z ∈ W, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) := fun z hz => by
    have := I.P.R_lt_LT; have := hmin z hz; linarith
  have h1 := bulkVol_lower (Sf.S k) hgs hLb hτ W hWm hR hwand (1 / 2) (by norm_num)
    (fun p hp v => hk₀ k hk p (by
      have := hmin _ hp
      simp only [Scales.rc]
      rw [toE6.symm_apply_apply] at this
      linarith) v)
  have h2 : rvol (Sf.datum hI k) {z | z.ofWithMetric ∈ bulkOver I W} ≤ rvol (Sf.datum hI k) Set.univ :=
    measure_mono (subset_univ _)
  refine le_trans ?_ (h1.trans h2)
  have hLbD : (Sf.datum hI k).Lb ^ 4 = (I.P.L2 * I.P.L3) ^ 2 := by
    show (Scales.Lb I.P) ^ 4 = _
    have : Scales.Lb I.P ^ 2 = I.P.L2 * I.P.L3 := Real.sq_sqrt (by have := I.P.L2_pos; have := I.P.L3_pos; positivity)
    calc Scales.Lb I.P ^ 4 = (Scales.Lb I.P ^ 2) ^ 2 := by ring
      _ = _ := by rw [this]
  have hvr : volRef (Sf.datum hI k) = I.P.gs * I.P.LT ^ 2 * (I.P.L2 * I.P.L3) ^ 2 := by
    unfold volRef; rw [hLbD]; rfl
  have hvol : volume W = ENNReal.ofReal vW := (ENNReal.ofReal_toReal hWt.ne).symm
  rw [hvol, ← ENNReal.ofReal_mul (by
    have := I.P.gs_pos; have := I.P.LT_pos; have := I.P.L2_pos; have := I.P.L3_pos; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hvr]
  apply le_of_eq
  ring

end Approx
end EinsteinSmallDiameter
