import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1

/-! Helpers for CA1a, CA1c. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW1

open Construction Existence Nil CoreReadingA1

/-- Exponent count. -/
theorem crW1_final_arith {ε R : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR1 : 1 ≤ R)
    (hRX : R ≤ ε⁻¹ ^ (1 / 8 : ℝ)) :
    (R + 1) ^ 5 * (ε * Real.log (1 / ε)) ≤ 256 * ε ^ (1 / 4 : ℝ) := by
  set u : ℝ := ε⁻¹ with hu
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_inv₀ hε0 |>.2 hε1
  have hu0 : 0 < u := by linarith
  set t : ℝ := u ^ (1 / 8 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hu0 _
  have ht8 : t ^ 8 = u := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have ht1 : 1 ≤ t := by
    rw [ht]; exact Real.one_le_rpow hu1 (by norm_num)
  have hε : ε = (t ^ 8)⁻¹ := by rw [ht8, hu]; simp
  have hε4 : ε ^ (1 / 4 : ℝ) = (t ^ 2)⁻¹ := by
    rw [hε, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hlog : Real.log (1 / ε) ≤ 8 * t := by
    have : 1 / ε = t ^ 8 := by rw [hε]; simp
    rw [this, Real.log_pow]
    have := Real.log_le_sub_one_of_pos ht0
    push_cast; linarith
  have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hR : (R + 1) ^ 5 ≤ (2 * t) ^ 5 := by
    gcongr; linarith
  have hε0' : 0 ≤ ε := hε0.le
  calc (R + 1) ^ 5 * (ε * Real.log (1 / ε)) ≤ (2 * t) ^ 5 * (ε * (8 * t)) := by
        gcongr
    _ = 256 * ε ^ (1 / 4 : ℝ) := by
        rw [hε4, hε]; field_simp; ring

/-- Trilinear evaluation. -/
noncomputable def T3 (om : Alt 3) (x y z : E7) : ℝ := om ![x, y, z]


theorem upd3 (a b c : E7) (i : Fin 3) (w : E7) :
    Function.update ![a, b, c] i w = if i = 0 then ![w, b, c] else if i = 1 then ![a, w, c] else ![a, b, w] := by
  fin_cases i <;> (simp; ext j; fin_cases j <;> simp [Function.update])

theorem T3_add1 (om : Alt 3) (x x' y z : E7) : T3 om (x + x') y z = T3 om x y z + T3 om x' y z := by
  have := om.map_update_add ![0, y, z] 0 x x'
  simpa [T3, upd3] using this

theorem T3_add2 (om : Alt 3) (x y y' z : E7) : T3 om x (y + y') z = T3 om x y z + T3 om x y' z := by
  have := om.map_update_add ![x, 0, z] 1 y y'
  simpa [T3, upd3] using this

theorem T3_add3 (om : Alt 3) (x y z z' : E7) : T3 om x y (z + z') = T3 om x y z + T3 om x y z' := by
  have := om.map_update_add ![x, y, 0] 2 z z'
  simpa [T3, upd3] using this

theorem T3_smul1 (om : Alt 3) (c : ℝ) (x y z : E7) : T3 om (c • x) y z = c * T3 om x y z := by
  have := om.map_update_smul ![0, y, z] 0 c x
  simpa [T3, upd3] using this

theorem T3_smul2 (om : Alt 3) (c : ℝ) (x y z : E7) : T3 om x (c • y) z = c * T3 om x y z := by
  have := om.map_update_smul ![x, 0, z] 1 c y
  simpa [T3, upd3] using this

theorem T3_smul3 (om : Alt 3) (c : ℝ) (x y z : E7) : T3 om x y (c • z) = c * T3 om x y z := by
  have := om.map_update_smul ![x, y, 0] 2 c z
  simpa [T3, upd3] using this

theorem T3_bound (om : Alt 3) (x y z : E7) : |T3 om x y z| ≤ ‖om‖ * (‖x‖ * ‖y‖ * ‖z‖) := by
  have := om.le_opNorm ![x, y, z]
  simpa [T3, Fin.prod_univ_three, mul_assoc] using this

theorem T3_eq12 (om : Alt 3) (n z : E7) : T3 om n n z = 0 := by
  have := om.map_eq_zero_of_eq ![n, n, z] (i := 0) (j := 1) (by simp) (by decide)
  simpa [T3] using this

theorem T3_eq13 (om : Alt 3) (n y : E7) : T3 om n y n = 0 := by
  have := om.map_eq_zero_of_eq ![n, y, n] (i := 0) (j := 2) (by simp) (by decide)
  simpa [T3] using this

theorem T3_eq23 (om : Alt 3) (x n : E7) : T3 om x n n = 0 := by
  have := om.map_eq_zero_of_eq ![x, n, n] (i := 1) (j := 2) (by simp) (by decide)
  simpa [T3] using this

theorem crW1_pullAlt_rankOne (D : E7 →L[ℝ] E7) (hD : ‖D‖ ≤ 1) (a : E7 →L[ℝ] ℝ) (n : E7) (om : Alt 3) :
    ‖pullAlt (D + a.smulRight n) om‖ ≤ (1 + 3 * (‖a‖ * ‖n‖)) * ‖om‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ i, ‖v i‖ ≤ ‖v i‖ := fun _ => le_rfl
  have e : pullAlt (D + a.smulRight n) om v =
      T3 om (D (v 0) + a (v 0) • n) (D (v 1) + a (v 1) • n) (D (v 2) + a (v 2) • n) := by
    simp [pullAlt, T3]
    congr 1
    ext i; fin_cases i <;> simp
  rw [e]
  set x1 := D (v 0); set x2 := D (v 1); set x3 := D (v 2)
  set s1 := a (v 0); set s2 := a (v 1); set s3 := a (v 2)
  have e2 : T3 om (x1 + s1 • n) (x2 + s2 • n) (x3 + s3 • n) =
      T3 om x1 x2 x3 + s1 * T3 om n x2 x3 + s2 * T3 om x1 n x3 + s3 * T3 om x1 x2 n := by
    simp only [T3_add1, T3_add2, T3_add3, T3_smul1, T3_smul2, T3_smul3, T3_eq12, T3_eq13, T3_eq23]
    ring
  rw [e2]
  have hx : ∀ i, ‖D (v i)‖ ≤ ‖v i‖ := fun i =>
    (D.le_opNorm _).trans (by nlinarith [norm_nonneg (v i)])
  have hs : ∀ i, |a (v i)| ≤ ‖a‖ * ‖v i‖ := fun i => by
    have := a.le_opNorm (v i); rwa [Real.norm_eq_abs] at this
  have hn := norm_nonneg n
  have ha := norm_nonneg a
  have hom := norm_nonneg om
  have p0 := norm_nonneg (v 0); have p1 := norm_nonneg (v 1); have p2 := norm_nonneg (v 2)
  have b0 := T3_bound om x1 x2 x3
  have b1 := T3_bound om n x2 x3
  have b2 := T3_bound om x1 n x3
  have b3 := T3_bound om x1 x2 n
  have h0 : |T3 om x1 x2 x3| ≤ ‖om‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) :=
    b0.trans (by gcongr <;> exact hx _)
  have h1 : |s1 * T3 om n x2 x3| ≤ ‖om‖ * (‖a‖ * ‖n‖) * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
    rw [abs_mul]
    calc |s1| * |T3 om n x2 x3| ≤ (‖a‖ * ‖v 0‖) * (‖om‖ * (‖n‖ * ‖x2‖ * ‖x3‖)) := by
          gcongr; exact hs 0
      _ ≤ (‖a‖ * ‖v 0‖) * (‖om‖ * (‖n‖ * ‖v 1‖ * ‖v 2‖)) := by
          gcongr <;> exact hx _
      _ = _ := by ring
  have h2 : |s2 * T3 om x1 n x3| ≤ ‖om‖ * (‖a‖ * ‖n‖) * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
    rw [abs_mul]
    calc |s2| * |T3 om x1 n x3| ≤ (‖a‖ * ‖v 1‖) * (‖om‖ * (‖x1‖ * ‖n‖ * ‖x3‖)) := by
          gcongr; exact hs 1
      _ ≤ (‖a‖ * ‖v 1‖) * (‖om‖ * (‖v 0‖ * ‖n‖ * ‖v 2‖)) := by
          gcongr <;> exact hx _
      _ = _ := by ring
  have h3 : |s3 * T3 om x1 x2 n| ≤ ‖om‖ * (‖a‖ * ‖n‖) * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
    rw [abs_mul]
    calc |s3| * |T3 om x1 x2 n| ≤ (‖a‖ * ‖v 2‖) * (‖om‖ * (‖x1‖ * ‖x2‖ * ‖n‖)) := by
          gcongr; exact hs 2
      _ ≤ (‖a‖ * ‖v 2‖) * (‖om‖ * (‖v 0‖ * ‖v 1‖ * ‖n‖)) := by
          gcongr <;> exact hx _
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  calc _ ≤ |T3 om x1 x2 x3| + |s1 * T3 om n x2 x3| + |s2 * T3 om x1 n x3| + |s3 * T3 om x1 x2 n| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by
        simp only [Fin.prod_univ_three]
        nlinarith [h0, h1, h2, h3]

end CrudeW1
end Approx
end EinsteinSmallDiameter
