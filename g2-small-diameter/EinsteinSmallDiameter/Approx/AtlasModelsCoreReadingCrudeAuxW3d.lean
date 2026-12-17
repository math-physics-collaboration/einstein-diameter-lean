import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3c
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux1

/-!
# AtlasModelsCoreReadingCrudeAuxW3d: the `Y`-part, the `N`-part and the linear algebra of `crC_factor`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW3

open Construction Existence Nil Models Construction.AHEndModel CoreReadingA2 CoreReadingA1

/-- **`Y`-part.** With `x₀ = (λ h_p/|z|²) x(z)`, `κ A = λ`: the end chart at `w = A (h' − h_p) x̂` is the ray point at `λ h'`. -/
theorem crC_Ypart (P : Params) (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) (lam hp h' A se : ℝ)
    (hlam : 0 < lam) (hhp : 0 < hp) (hh' : 0 < h') (hκA : ghκ P se * A = lam) :
    AH.endMap (ghF P (ghN0 z) ((lam * hp / sqNorm z) • ghX0 z) (ghψ0 z) se
      ((A * (h' - hp)) • embX3 ((sqNorm z)⁻¹ • ghX0 z))) = yRay AH z (lam * h') := by
  unfold yRay
  congr 1
  unfold ghF
  have h0 : ((A * (h' - hp)) • embX3 ((sqNorm z)⁻¹ • ghX0 z)).ofLp 0 = 0 := by
    rw [prc_E4_smul, embX3_zero, mul_zero]
  rw [h0, mul_zero, add_zero, map_smul, ghX3_embX3]
  have hc : lam * hp / sqNorm z + ghκ P se * (A * (h' - hp) * (sqNorm z)⁻¹) = lam * h' / sqNorm z := by
    have : ghκ P se * (A * (h' - hp) * (sqNorm z)⁻¹) = (ghκ P se * A) * (h' - hp) * (sqNorm z)⁻¹ := by ring
    rw [this, hκA]
    field_simp
    ring
  have hx : (lam * hp / sqNorm z) • ghX0 z + ghκ P se • ((A * (h' - hp)) • (sqNorm z)⁻¹ • ghX0 z) =
      (lam * h' / sqNorm z) • ghX0 z := by
    rw [smul_smul, smul_smul, ← add_smul, ← hc]
    congr 1
    ring
  rw [hx]
  have hcpos : 0 < lam * h' / sqNorm z := by positivity
  rw [ghZ_ray z hz hcpos]

/-- **`N`-part** (from `coRA_factor`): `nMul n (nScale s (t₀ + tProj q')) = n₀ + chartT n₀ s_e (L (q' − emb τ))`. -/
theorem crC_Npart (P : Params) (AH : AtiyahHitchinData) (y0 : AH.Y) (n : E3) (s se : ℝ) (hse : se ≠ 0) (t₀ τ : EuclideanSpace ℝ (Fin 3)) (q' : E7) :
    nMul n (nScale P s (t₀ + tProj q')) =
      nMul n (nScale P s (t₀ + τ)) + chartT P (nMul n (nScale P s (t₀ + τ))) se
        (coRA_lin (s / se) 1 (s * (t₀ + τ) 1 * P.LT / (P.L2 * P.L3)) (q' - coRA_emb τ)) := by
  have hg := P.gs_pos.ne'
  have ha : P.gs / se ≠ 0 := div_ne_zero hg hse
  have h := congrArg Prod.fst (coRA_factor P AH n s (P.gs / se) ha t₀ τ (fun _ => y0) 1 q')
  have e1 : P.gs / (P.gs / se) = se := by field_simp
  have e2 : P.gs / se * s / P.gs = s / se := by field_simp
  rw [e1, e2] at h
  have h' : nMul n (nScale P s (t₀ + tProj q')) = nMul n (nScale P s (t₀ + τ)) +
      chartT P (nMul n (nScale P s (t₀ + τ))) se
        (coRA_lin (s / se) 1 (s * (t₀ + τ) 1 * P.LT / (P.L2 * P.L3)) (q' - coRA_emb τ)) := h
  exact h'

theorem crw_norm_coord_le (i : Fin 7) : ‖(E7.coord i : E7 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, E7.norm_sq_eq]
  have : E7.coord i u * E7.coord i u ≤ ∑ j, E7.coord j u * E7.coord j u :=
    Finset.single_le_sum (f := fun j => E7.coord j u * E7.coord j u) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem crw_norm_e (i : Fin 7) : ‖E7.e i‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [E7.norm_sq_eq]
  simp only [E7.coord_e]
  have : ∑ j : Fin 7, (if j = i then (1:ℝ) else 0) * (if j = i then (1:ℝ) else 0) = 1 := by
    simp
  rw [this]; norm_num

theorem crC_lin_decomp (μt σ e : ℝ) (h : σ * μt = 1) :
    σ • coRA_lin μt 1 e = coRA_lin 1 σ 0 + (E7.coord 3).smulRight ((-e) • E7.e 1) := by
  refine ContinuousLinearMap.ext fun p => E7.ext fun i => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt 1 e p
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := coRA_lin_coord 1 σ 0 p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    E7.coord_add, E7.coord_smul, E7.coord_e]
  fin_cases i <;> simp [c0, c1, c2, c3, c4, c5, c6, d0, d1, d2, d3, d4, d5, d6] <;>
    first
      | ring1
      | (linear_combination (E7.coord 1 p - e * E7.coord 3 p) * h)
      | (linear_combination (E7.coord 2 p) * h)
      | (linear_combination (E7.coord 3 p) * h)

/-- **The pull-back bound** `‖pullCLM((s_e/s) L)‖ ≤ 1 + 3|e|`, by the rank-one lemma. -/
theorem crC_pull_bound (μt σ e : ℝ) (h : σ * μt = 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖(pullCLM (σ • coRA_lin μt 1 e) : Alt 3 →L[ℝ] Alt 3)‖ ≤ 1 + 3 * |e| := by
  rw [crC_lin_decomp μt σ e h]
  have hD : ‖coRA_lin 1 σ 0‖ ≤ 1 := by
    refine (coRA_lin_norm 1 σ 0).trans ?_
    simp [abs_of_nonneg hσ0, hσ1]
  have hn : ‖(E7.coord 3 : E7 →L[ℝ] ℝ)‖ * ‖(-e) • E7.e 1‖ ≤ |e| := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    calc _ ≤ 1 * (|e| * 1) := by
          gcongr
          · exact crw_norm_coord_le 3
          · exact crw_norm_e 1
      _ = |e| := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun om => ?_
  rw [pullCLM_apply]
  refine (CrudeA1.crA_pullAlt_rankOne _ hD _ _ om).trans ?_
  gcongr

theorem crC_e_bound (P : Params) {s c Rr : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ P.LT / 32) (hc : |c| ≤ Rr) :
    |s * c * P.LT / (P.L2 * P.L3)| ≤ Rr / 512 := by
  have hT := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hR0 : 0 ≤ Rr := (abs_nonneg _).trans hc
  have hpos : 0 < P.L2 * P.L3 := by nlinarith
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos hT]
  have h4 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  calc s * |c| * P.LT ≤ (P.LT / 32) * Rr * P.LT := by gcongr
    _ = Rr / 512 * (16 * P.LT ^ 2) := by ring
    _ ≤ Rr / 512 * (P.L2 * P.L3) := by gcongr

end CrudeW3
end Approx
end EinsteinSmallDiameter
