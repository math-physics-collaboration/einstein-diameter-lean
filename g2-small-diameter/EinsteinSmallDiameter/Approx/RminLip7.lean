import EinsteinSmallDiameter.Approx.RminLip6

/-!
# `r_min` is bounded, so `m̃ r_min ≤ 9/32`

`rml_rmin_le`: `r_min(y) ≤ √(L₂² + L₃² + L_T²)` (the plane `Φ_{F0}(plane σ a b c)` with even labels nearest to `y`).
`rml_mt_rmin_le`: `m̃ r_min ≤ 9/32`.  `rml_rmin_lip_free`: the `2`-Lipschitz estimate of `RminLip6` with the only
remaining hypothesis `m̃ L ≤ 1/10` on the coframe length `L`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

theorem rml_even_near (x : ℝ) : ∃ k : ℤ, |x - 2 * k| ≤ 1 := by
  refine ⟨round (x / 2), ?_⟩
  have h := abs_sub_round (x / 2)
  have : x - 2 * (round (x / 2) : ℝ) = 2 * (x / 2 - round (x / 2)) := by ring
  rw [this, abs_mul]
  norm_num
  linarith

theorem rml_rmin_le (P : Params) (y : H) :
    rmin P.L2 P.L3 P.LT y ≤ Real.sqrt (P.L2 ^ 2 + P.L3 ^ 2 + P.LT ^ 2) := by
  obtain ⟨ka, hka⟩ := rml_even_near y.y4
  obtain ⟨kb, hkb⟩ := rml_even_near y.y5
  obtain ⟨kc, hkc⟩ := rml_even_near (y.y6 - y.y2 * (y.y5 - 2 * kb) - y.y3 * (y.y4 - 2 * ka))
  have hp : Fam.F0.par (2 * ka) (2 * kb) (2 * kc) := ⟨by omega, by omega, by omega⟩
  let q : PlaneIdx := ⟨Fam.F0, 2 * ka, 2 * kb, 2 * kc, hp⟩
  refine (rmin_le_rPlane P.L2 P.L3 P.LT q y).trans ?_
  unfold rPlane
  rw [Xpl_fst, Xpl_snd, Xpl_thd]
  apply Real.sqrt_le_sqrt
  have hF : (Phi q.F)⁻¹ y = y := by simp [q, Phi]
  rw [hF]
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hLT := P.LT_pos
  push_cast [q]
  have e1 : (P.L2 * (y.y4 - 2 * ka)) ^ 2 ≤ P.L2 ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hka)
  have e2 : (P.L3 * (y.y5 - 2 * kb)) ^ 2 ≤ P.L3 ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hkb)
  have e3 : (P.LT * (y.y6 - 2 * kc - y.y2 * (y.y5 - 2 * kb) - y.y3 * (y.y4 - 2 * ka))) ^ 2 ≤ P.LT ^ 2 := by
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 ?_)
    convert hkc using 2; ring
  have e1' : (P.L2 * y.y4 - P.L2 * (2 * ka)) ^ 2 = (P.L2 * (y.y4 - 2 * ka)) ^ 2 := by ring
  have e2' : (P.L3 * y.y5 - P.L3 * (2 * kb)) ^ 2 = (P.L3 * (y.y5 - 2 * kb)) ^ 2 := by ring
  simp only [e1', e2']
  linarith

theorem rml_mt_rmin_le (P : Params) (y : H) : Scales.mt P * rmin P.L2 P.L3 P.LT y ≤ 9 / 32 := by
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hLT := P.LT_pos
  have hmt : 0 ≤ Scales.mt P := by unfold Scales.mt; positivity
  have h1 := rml_rmin_le P y
  have h2 : Real.sqrt (P.L2 ^ 2 + P.L3 ^ 2 + P.LT ^ 2) ≤ P.L2 + P.L3 + P.LT := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_pos hL2 hL3, mul_pos hL2 hLT, mul_pos hL3 hLT]
  have h3 : Scales.mt P * rmin P.L2 P.L3 P.LT y ≤ Scales.mt P * (P.L2 + P.L3 + P.LT) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hmt
  refine h3.trans ?_
  unfold Scales.mt
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have a1 := P.L2_ge
  have a2 := P.L3_ge
  nlinarith [mul_le_mul_of_nonneg_left a1 hL3.le, mul_le_mul_of_nonneg_left a2 hL2.le,
    mul_le_mul a1 a2 (by positivity) hL2.le, mul_pos hL2 hL3]

/-- **`r_min` is `2`-Lipschitz for the coframe length**, unconditionally (apart from `m̃ L ≤ 1/10`). -/
theorem rml_rmin_lip_free (P : Params) (γ : ℝ → E6) (hγ : ContDiff ℝ ∞ γ) (L : ℝ) (hL : 0 ≤ L)
    (hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, rmlSpeed P (γ t) (deriv γ t) ≤ L) (hmL : Scales.mt P * L ≤ 1 / 10) :
    |rmin P.L2 P.L3 P.LT (toE6.symm (γ 1)) - rmin P.L2 P.L3 P.LT (toE6.symm (γ 0))| ≤ 2 * L :=
  rml_rmin_lip P γ hγ L hL hsp (by linarith [rml_mt_rmin_le P (toE6.symm (γ 0))])
    (by linarith [rml_mt_rmin_le P (toE6.symm (γ 1))]) hmL

end EinsteinSmallDiameter.Approx.RminLip
