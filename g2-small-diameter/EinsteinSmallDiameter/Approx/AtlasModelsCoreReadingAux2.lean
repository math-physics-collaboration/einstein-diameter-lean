import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasCptAux27

/-!
# AtlasModelsCoreReadingAux2: the re-centred unit charts `Φ̂` and the factorisation

Notation: member `I`, scale `s = ρ(x)`, `κ = g_s/s`, `Y`-chart `gY : E4 → Y`, constant `a ≥ 1` (`coRA_a Cy = |Cy| + 1`; it
makes the metric of `w ↦ gY(a·w)` at least `1/2`, as `refPhi_gen` requires).
* `coRA_hat I d n₀ gY a` — the UNSHEARED unit chart at scale `g_s/a`:
  `v ↦ (nMul n₀ (lamScale (g_s/a) (tProj v)), gY (wProj v))` (= `gChart … n₀ (gY ∘ (a·)) 0 a⁻¹ (g_s/a)`), into the core cover.
* `coRA_lin μt μw e` — the linear map `p ↦ (μw p⁰, μt (p¹ − e p³), μt p², μt p³, μw p⁴, μw p⁵, μw p⁶)` (the dilation `D` of
  the hand-over composed with the unipotent shear `M`), `coRA_emb τ` — `τ` in the `t`-coordinates `1, 2, 3` of `E7`.
* `coRA_factor` — the group law: with `n₀ = nMul n (nScale s (t₀ + τ))`, `μt = a s/g_s` and the shear coefficient
  `e = s (t₀ + τ)₁ L_T/(L₂L₃)` (the COORDINATE `(t₀ + τ)₁`, a first power):
  `(nMul n (nScale s (t₀ + tProj p)), gY (μw wProj p)) = gChart … n₀ … (coRA_lin μt μw e (p − coRA_emb τ))`.
  For every `τ`; `coH_reading` uses `μw = 1`, `coH_reading_c3` uses `μw = κ⁻¹`.
* `coRA_lin_norm`, `coRA_lin_anchor` — `‖coRA_lin μt μw e‖ ≤ max |μw| (|μt|(1 + |e|))`, and at the re-centred
  point `τ = tProj p`: `‖coRA_lin μt μw e (p − coRA_emb (tProj p))‖ ≤ |μw| ‖p‖`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA2

open Construction Existence Nil Models Construction.AHEndModel AtlasCpt15

/-- The `Y`-dilation constant of the re-centred charts. -/
noncomputable def coRA_a (Cy : ℝ) : ℝ := |Cy| + 1

theorem coRA_a_ge (Cy : ℝ) : 1 ≤ coRA_a Cy := by unfold coRA_a; linarith [abs_nonneg Cy]

theorem coRA_a_pos (Cy : ℝ) : 0 < coRA_a Cy := lt_of_lt_of_le one_pos (coRA_a_ge Cy)

/-- **The re-centred unsheared unit chart** `v ↦ (nMul n₀ (lamScale (g_s/a) (tProj v)), gY (wProj v))` (junk `d`). -/
noncomputable def coRA_hat (I : ConstructionInput) (d : CoreCover I.P I.AH) (n₀ : E3) (gY : E4 → I.AH.Y) (a : ℝ) :
    E7 → CoreCover I.P I.AH :=
  fun v ↦ toCoreCover I d (gChart I.P I.AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (I.P.gs / a) v)

/-- The dilation-and-shear linear map `p ↦ (μw p⁰, μt (p¹ − e p³), μt p², μt p³, μw p⁴, μw p⁵, μw p⁶)`. -/
noncomputable def coRA_lin (μt μw e : ℝ) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ E7.ofFun ![μw * E7.coord 0 p, μt * (E7.coord 1 p - e * E7.coord 3 p), μt * E7.coord 2 p,
        μt * E7.coord 3 p, μw * E7.coord 4 p, μw * E7.coord 5 p, μw * E7.coord 6 p]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [E7.coord_add] <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp <;> ring }

/-- `τ ∈ ℝ³` in the `t`-coordinates `1, 2, 3` of `E7`. -/
noncomputable def coRA_emb (τ : EuclideanSpace ℝ (Fin 3)) : E7 := E7.ofFun ![0, τ 0, τ 1, τ 2, 0, 0, 0]

theorem coRA_lin_coord (μt μw e : ℝ) (p : E7) :
    E7.coord 0 (coRA_lin μt μw e p) = μw * E7.coord 0 p ∧
    E7.coord 1 (coRA_lin μt μw e p) = μt * (E7.coord 1 p - e * E7.coord 3 p) ∧
    E7.coord 2 (coRA_lin μt μw e p) = μt * E7.coord 2 p ∧ E7.coord 3 (coRA_lin μt μw e p) = μt * E7.coord 3 p ∧
    E7.coord 4 (coRA_lin μt μw e p) = μw * E7.coord 4 p ∧ E7.coord 5 (coRA_lin μt μw e p) = μw * E7.coord 5 p ∧
    E7.coord 6 (coRA_lin μt μw e p) = μw * E7.coord 6 p := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem coRA_tProj_apply (p : E7) (i : Fin 3) : (tProj p) i = E7.coord (![1, 2, 3] i) p := rfl

theorem coRA_wProj_apply (p : E7) (i : Fin 4) : (wProj p).ofLp i = E7.coord (![0, 4, 5, 6] i) p := rfl

theorem coRA_wProj_lin (μt μw e : ℝ) (q : E7) : wProj (coRA_lin μt μw e q) = μw • wProj q :=
  e4_ext fun j => by rw [prc_E4_smul]; fin_cases j <;> rfl

theorem coRA_wProj_emb (τ : EuclideanSpace ℝ (Fin 3)) : wProj (coRA_emb τ) = 0 :=
  e4_ext fun j => by fin_cases j <;> rfl

/-- **Factorisation of the model chart through the re-centred unit chart** (group law of `N`). -/
theorem coRA_factor (P : Params) (AH : AtiyahHitchinData) (n : E3) (s a : ℝ) (ha : a ≠ 0)
    (t₀ τ : EuclideanSpace ℝ (Fin 3)) (gY : E4 → AH.Y) (μw : ℝ) (p : E7) :
    ((nMul n (nScale P s (t₀ + tProj p)), gY (μw • wProj p)) : E3 × AH.Y) =
      gChart P AH (nMul n (nScale P s (t₀ + τ))) (fun w ↦ gY (a • w)) 0 a⁻¹ (P.gs / a)
        (coRA_lin (a * s / P.gs) μw (s * (t₀ + τ) 1 * P.LT / (P.L2 * P.L3)) (p - coRA_emb τ)) := by
  have hg := P.gs_pos.ne'
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  unfold gChart rawChart affF
  refine Prod.ext ?_ ?_
  · show nMul n (nScale P s (t₀ + tProj p)) = nMul n (nScale P s (t₀ + τ)) +
      chartT P (nMul n (nScale P s (t₀ + τ))) (P.gs / a) (coRA_lin (a * s / P.gs) μw (s * (t₀ + τ) 1 * P.LT / (P.L2 * P.L3)) (p - coRA_emb τ))
    ext i
    fin_cases i <;>
    simp [nMul, nScale, chartT, nMulL, lamScale, coRA_tProj_apply, coRA_lin, coRA_emb] <;>
    field_simp <;> ring
  · show gY (μw • wProj p) = gY (a • (0 + a⁻¹ • wProj (coRA_lin (a * s / P.gs) μw (s * (t₀ + τ) 1 * P.LT / (P.L2 * P.L3)) (p - coRA_emb τ))))
    congr 1
    rw [map_sub, map_sub, coRA_wProj_lin, coRA_wProj_lin, coRA_wProj_emb, smul_zero, sub_zero, zero_add,
      smul_smul, smul_smul, mul_inv_cancel₀ ha, one_mul]

theorem coRA_lin_norm (μt μw e : ℝ) : ‖coRA_lin μt μw e‖ ≤ max |μw| (|μt| * (1 + |e|)) := by
  set m := max |μw| (|μt| * (1 + |e|)) with hm
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hm0 fun p => ?_
  have hw : μw ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs μw]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have ht : μt ^ 2 * (1 + |e|) ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs μt, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  have hsq : ‖coRA_lin μt μw e p‖ ^ 2 ≤ (m * ‖p‖) ^ 2 := by
    rw [E7.norm_sq_eq, mul_pow, E7.norm_sq_eq]
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt μw e p
    simp only [Fin.sum_univ_seven, c0, c1, c2, c3, c4, c5, c6]
    set x0 := E7.coord 0 p; set x1 := E7.coord 1 p; set x2 := E7.coord 2 p; set x3 := E7.coord 3 p
    set x4 := E7.coord 4 p; set x5 := E7.coord 5 p; set x6 := E7.coord 6 p
    have hex : |e * x1 * x3| ≤ |e| * (x1 * x1 + x3 * x3) / 2 := by
      rw [abs_mul, abs_mul, mul_assoc]
      have : |x1| * |x3| ≤ (x1 * x1 + x3 * x3) / 2 := by
        nlinarith [sq_nonneg (|x1| - |x3|), abs_mul_abs_self x1, abs_mul_abs_self x3]
      calc |e| * (|x1| * |x3|) ≤ |e| * ((x1 * x1 + x3 * x3) / 2) := by gcongr
        _ = _ := by ring
    have hshear : (x1 - e * x3) * (x1 - e * x3) + x3 * x3 ≤ (1 + |e|) ^ 2 * (x1 * x1 + x3 * x3) := by
      have he2 : e * e = |e| * |e| := (abs_mul_abs_self e).symm
      have h1 : -(e * x1 * x3) ≤ |e * x1 * x3| := neg_le_abs _
      have h3 : e * e * (x3 * x3) ≤ |e| * |e| * (x1 * x1 + x3 * x3) := by
        rw [he2]; nlinarith [mul_self_nonneg x1, mul_self_nonneg (|e|)]
      nlinarith [mul_self_nonneg x1, mul_self_nonneg x3, abs_nonneg e]
    have h1e : 1 ≤ (1 + |e|) ^ 2 := by nlinarith [abs_nonneg e]
    have hT : μt * (x1 - e * x3) * (μt * (x1 - e * x3)) + μt * x2 * (μt * x2) + μt * x3 * (μt * x3) ≤
        m ^ 2 * (x1 * x1 + x2 * x2 + x3 * x3) := by
      have e1 : μt * (x1 - e * x3) * (μt * (x1 - e * x3)) + μt * x2 * (μt * x2) + μt * x3 * (μt * x3) =
          μt ^ 2 * (((x1 - e * x3) * (x1 - e * x3) + x3 * x3) + x2 * x2) := by ring
      have e2 : μt ^ 2 * (((1 + |e|) ^ 2 * (x1 * x1 + x3 * x3)) + (1 + |e|) ^ 2 * (x2 * x2)) =
          μt ^ 2 * (1 + |e|) ^ 2 * (x1 * x1 + x2 * x2 + x3 * x3) := by ring
      rw [e1]
      calc μt ^ 2 * (((x1 - e * x3) * (x1 - e * x3) + x3 * x3) + x2 * x2) ≤
          μt ^ 2 * (((1 + |e|) ^ 2 * (x1 * x1 + x3 * x3)) + (1 + |e|) ^ 2 * (x2 * x2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hshear ?_) (sq_nonneg μt)
            nlinarith [mul_self_nonneg x2]
        _ = μt ^ 2 * (1 + |e|) ^ 2 * (x1 * x1 + x2 * x2 + x3 * x3) := e2
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (by nlinarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3])
    have hW : ∀ x : ℝ, μw * x * (μw * x) ≤ m ^ 2 * (x * x) := fun x => by
      have : μw * x * (μw * x) = μw ^ 2 * (x * x) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hw (mul_self_nonneg x)
    linarith [hW x0, hW x4, hW x5, hW x6]
  have hmp : 0 ≤ m * ‖p‖ := mul_nonneg hm0 (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hmp (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

/-- The model chart into the core cover: `p ↦ (nMul n (nScale s (t₀ + tProj p)), gY (wProj p))` (junk `d`); the lemma's chart is
`coreMap F ∘ coRA_chart I q n_x s t₀ (ycast ∘ chartY y)` by definition. -/
noncomputable def coRA_chart (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) (s : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (gY : E4 → I.AH.Y) : E7 → CoreCover I.P I.AH :=
  fun p ↦ toCoreCover I d (nMul n (nScale I.P s (t₀ + tProj p)), gY (wProj p))

/-- The model chart is the re-centred chart composed with the affine map `p ↦ coRA_lin … p − coRA_lin … (coRA_emb τ)`. -/
theorem coRA_chart_eq (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) (s a : ℝ) (ha : a ≠ 0)
    (t₀ τ : EuclideanSpace ℝ (Fin 3)) (gY : E4 → I.AH.Y) :
    coRA_chart I d n s t₀ gY = fun p ↦ coRA_hat I d (nMul n (nScale I.P s (t₀ + τ))) gY a
      (coRA_lin (a * s / I.P.gs) 1 (s * (t₀ + τ) 1 * I.P.LT / (I.P.L2 * I.P.L3)) p +
        -(coRA_lin (a * s / I.P.gs) 1 (s * (t₀ + τ) 1 * I.P.LT / (I.P.L2 * I.P.L3)) (coRA_emb τ))) := by
  funext p
  unfold coRA_chart coRA_hat
  congr 1
  have h := coRA_factor I.P I.AH n s a ha t₀ τ gY 1 p
  rw [one_smul] at h
  rw [h, ← sub_eq_add_neg, ← map_sub]

theorem coRA_tProj_norm_le (p : E7) : ‖tProj p‖ ≤ ‖p‖ := by
  have h1 : ‖tProj p‖ ^ 2 = E7.coord 1 p * E7.coord 1 p + E7.coord 2 p * E7.coord 2 p + E7.coord 3 p * E7.coord 3 p := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    show E7.coord 1 p ^ 2 + E7.coord 2 p ^ 2 + E7.coord 3 p ^ 2 = _
    ring
  have h2 : ‖tProj p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [h1, E7.norm_sq_eq]
    simp only [Fin.sum_univ_seven]
    nlinarith [mul_self_nonneg (E7.coord 0 p), mul_self_nonneg (E7.coord 4 p), mul_self_nonneg (E7.coord 5 p),
      mul_self_nonneg (E7.coord 6 p)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 h2

/-- At the re-centred point `τ = tProj p` the affine image lies in the ball of radius `|μw| ‖p‖`. -/
theorem coRA_lin_anchor (μt μw e : ℝ) (p : E7) :
    ‖coRA_lin μt μw e (p - coRA_emb (tProj p))‖ ≤ |μw| * ‖p‖ := by
  have hsq : ‖coRA_lin μt μw e (p - coRA_emb (tProj p))‖ ^ 2 ≤ (|μw| * ‖p‖) ^ 2 := by
    rw [E7.norm_sq_eq, mul_pow, E7.norm_sq_eq, sq_abs]
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt μw e (p - coRA_emb (tProj p))
    simp only [Fin.sum_univ_seven, c0, c1, c2, c3, c4, c5, c6]
    have e0 : E7.coord 0 (p - coRA_emb (tProj p)) = E7.coord 0 p := by
      simp [coRA_emb]
    have e1 : E7.coord 1 (p - coRA_emb (tProj p)) = 0 := by
      simp [coRA_emb, coRA_tProj_apply]
    have e2 : E7.coord 2 (p - coRA_emb (tProj p)) = 0 := by
      simp [coRA_emb, coRA_tProj_apply]
    have e3 : E7.coord 3 (p - coRA_emb (tProj p)) = 0 := by
      simp [coRA_emb, coRA_tProj_apply]
    have e4 : E7.coord 4 (p - coRA_emb (tProj p)) = E7.coord 4 p := by
      simp [coRA_emb]
    have e5 : E7.coord 5 (p - coRA_emb (tProj p)) = E7.coord 5 p := by
      simp [coRA_emb]
    have e6 : E7.coord 6 (p - coRA_emb (tProj p)) = E7.coord 6 p := by
      simp [coRA_emb]
    rw [e0, e1, e2, e3, e4, e5, e6]
    nlinarith [mul_self_nonneg (E7.coord 1 p), mul_self_nonneg (E7.coord 2 p), mul_self_nonneg (E7.coord 3 p),
      sq_nonneg μw]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

end CoreReadingA2
end Approx
end EinsteinSmallDiameter
