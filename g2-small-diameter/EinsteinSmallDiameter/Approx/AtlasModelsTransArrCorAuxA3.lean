import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxA2
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK1

/-! Helpers for `AtlasModelsTransArrCor.lean`: arithmetic of the deviation bounds for K1, K3. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem traC_dev_arith (m s Lb Rm nv nw nxv ngx : ℝ) (hm : 0 ≤ m) (hs : 0 < s) (hLb : 0 ≤ Lb) (hR : 2 ≤ Rm)
    (hv0 : 0 ≤ nv) (hv : nv ≤ Rm) (hw0 : 0 ≤ nw) (hw : nw ≤ Rm) (hxv0 : 0 ≤ nxv) (hxv : nxv ≤ 1) (hg0 : 0 ≤ ngx)
    (hg : ngx ≤ Rm + 1) :
    16 * m * s * ((2 * Lb / s + nv) * nxv + 2 * Lb / s * ngx + nw * (2 * Lb / s) + nw * ngx) ≤
      32 * (m * (2 * Lb + s * (Rm + 2)) * (Rm + 2)) := by
  have hR0 : 0 ≤ Rm := by linarith
  have hM : s * (2 * Lb / s) = 2 * Lb := by field_simp
  have e : 16 * m * s * ((2 * Lb / s + nv) * nxv + 2 * Lb / s * ngx + nw * (2 * Lb / s) + nw * ngx) =
      16 * m * ((2 * Lb + s * nv) * nxv + 2 * Lb * ngx + nw * (2 * Lb) + s * (nw * ngx)) := by
    have : ∀ a : ℝ, s * (2 * Lb / s * a) = 2 * Lb * a := fun a => by field_simp
    calc _ = 16 * m * (s * (2 * Lb / s) * nxv + s * nv * nxv + s * (2 * Lb / s * ngx) +
          nw * (s * (2 * Lb / s)) + s * (nw * ngx)) := by ring
      _ = _ := by rw [hM, this]; ring
  rw [e]
  have h1 : (2 * Lb + s * nv) * nxv ≤ 2 * Lb + s * Rm := by
    have : (2 * Lb + s * nv) * nxv ≤ (2 * Lb + s * nv) * 1 :=
      mul_le_mul_of_nonneg_left hxv (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv hs.le]
  have h2 : 2 * Lb * ngx ≤ 2 * Lb * (Rm + 1) := mul_le_mul_of_nonneg_left hg (by positivity)
  have h3 : nw * (2 * Lb) ≤ Rm * (2 * Lb) := mul_le_mul_of_nonneg_right hw (by positivity)
  have h4 : s * (nw * ngx) ≤ s * (Rm * (Rm + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hw hg hg0 (by linarith)) hs.le
  have h5 : (2 * Lb + s * nv) * nxv + 2 * Lb * ngx + nw * (2 * Lb) + s * (nw * ngx) ≤
      2 * (2 * Lb + s * (Rm + 2)) * (Rm + 2) := by
    nlinarith [mul_nonneg hs.le hR0, mul_nonneg hLb hs.le, mul_nonneg hLb hR0]
  rcases hm.eq_or_lt with h0 | hpos
  · subst h0; simp
  · calc _ ≤ 16 * m * (2 * (2 * Lb + s * (Rm + 2)) * (Rm + 2)) := by
          apply mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring

theorem traC_L_arith (m s Lb Rm nv nw : ℝ) (hm : 0 ≤ m) (hs : 0 < s) (hLb : 0 ≤ Lb) (hR : 2 ≤ Rm)
    (hv0 : 0 ≤ nv) (hv : nv ≤ Rm) (hw0 : 0 ≤ nw) (hw : nw ≤ Rm) :
    16 * m * s * (2 * (2 * Lb / s) + nv + nw) ≤ 8 * (m * (2 * Lb + s * (Rm + 2)) * (Rm + 2)) := by
  have hR0 : 0 ≤ Rm := by linarith
  have e : 16 * m * s * (2 * (2 * Lb / s) + nv + nw) = 16 * m * (4 * Lb + s * (nv + nw)) := by
    field_simp; ring
  rw [e]
  have h1 : 16 * m * (4 * Lb + s * (nv + nw)) ≤ 16 * m * (4 * Lb + 2 * s * Rm) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv hs.le, mul_le_mul_of_nonneg_left hw hs.le]
  refine h1.trans ?_
  have h2 : 4 * Lb + 2 * s * Rm ≤ (2 * Lb + s * (Rm + 2)) * (Rm + 2) / 2 := by
    nlinarith [mul_nonneg hs.le hR0, mul_nonneg hLb hs.le, mul_nonneg hLb hR0]
  nlinarith [mul_le_mul_of_nonneg_left h2 hm]

end Approx
end EinsteinSmallDiameter
