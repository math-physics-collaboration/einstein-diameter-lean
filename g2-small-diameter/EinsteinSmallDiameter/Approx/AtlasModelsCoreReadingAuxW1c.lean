import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1b

/-!
# AtlasModelsCoreReadingAuxW1c: generic helpers for `coH_reading_c3'`

`μw`-version of `coRA_chart_eq`; the anchor lemma with `‖wProj p‖`; norm and lower bound of the linear map `B = c • coRA_lin`;
smallness of `M ε log(1/ε)`; frames of pulled-back positive forms.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW1

open Construction Existence Nil Models Construction.AHEndModel AtlasCpt15 Phi1RR2 CoreReadingA1 CoreReadingA2 Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `μw`-version of `coRA_chart_eq`. -/
theorem coRA_chart_eq' (I : ConstructionInput) (d : CoreCover I.P I.AH) (n : E3) (s a : ℝ) (ha : a ≠ 0)
    (t₀ τ : EuclideanSpace ℝ (Fin 3)) (gY : E4 → I.AH.Y) (μw : ℝ) :
    coRA_chart I d n s t₀ (fun w ↦ gY (μw • w)) = fun p ↦ coRA_hat I d (nMul n (nScale I.P s (t₀ + τ))) gY a
      (coRA_lin (a * s / I.P.gs) μw (s * (t₀ + τ) 1 * I.P.LT / (I.P.L2 * I.P.L3)) p +
        -(coRA_lin (a * s / I.P.gs) μw (s * (t₀ + τ) 1 * I.P.LT / (I.P.L2 * I.P.L3)) (coRA_emb τ))) := by
  funext p
  unfold coRA_chart coRA_hat
  congr 1
  have h := coRA_factor I.P I.AH n s a ha t₀ τ gY μw p
  rw [h, ← sub_eq_add_neg, ← map_sub]

/-- The anchor in the `wProj`-form. -/
theorem w4_anchor (μt μw e : ℝ) (p : E7) :
    ‖coRA_lin μt μw e (p - coRA_emb (tProj p))‖ ≤ |μw| * ‖wProj p‖ := by
  have hsq : ‖coRA_lin μt μw e (p - coRA_emb (tProj p))‖ ^ 2 ≤ (|μw| * ‖wProj p‖) ^ 2 := by
    rw [E7.norm_sq_eq, mul_pow, sq_abs, prc_E4_norm_sq]
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt μw e (p - coRA_emb (tProj p))
    simp only [Fin.sum_univ_seven, c0, c1, c2, c3, c4, c5, c6]
    have e0 : E7.coord 0 (p - coRA_emb (tProj p)) = E7.coord 0 p := by simp [coRA_emb]
    have e1 : E7.coord 1 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
    have e2 : E7.coord 2 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
    have e3 : E7.coord 3 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
    have e4 : E7.coord 4 (p - coRA_emb (tProj p)) = E7.coord 4 p := by simp [coRA_emb]
    have e5 : E7.coord 5 (p - coRA_emb (tProj p)) = E7.coord 5 p := by simp [coRA_emb]
    have e6 : E7.coord 6 (p - coRA_emb (tProj p)) = E7.coord 6 p := by simp [coRA_emb]
    have f0 : (wProj p).ofLp 0 = E7.coord 0 p := rfl
    have f1 : (wProj p).ofLp 1 = E7.coord 4 p := rfl
    have f2 : (wProj p).ofLp 2 = E7.coord 5 p := rfl
    have f3 : (wProj p).ofLp 3 = E7.coord 6 p := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, f0, f1, f2, f3]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

/-- Norm of `B = c • coRA_lin`. -/
theorem w4_B_norm {c μt μw e a : ℝ} (ha : 1 ≤ a) (he : |e| ≤ 1) (h1 : c * μt = 1) (h2 : c * μw = a⁻¹) :
    ‖c • coRA_lin μt μw e‖ ≤ 2 := by
  have hn := coRA_lin_norm μt μw e
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hc : ‖c • coRA_lin μt μw e‖ ≤ |c| * ‖coRA_lin μt μw e‖ := by
    have := norm_smul_le c (coRA_lin μt μw e)
    rwa [Real.norm_eq_abs] at this
  have h2' : |c| * |μw| = a⁻¹ := by rw [← abs_mul, h2, abs_of_pos (inv_pos.2 ha0)]
  have h1' : |c| * (|μt| * (1 + |e|)) = 1 + |e| := by
    rw [← mul_assoc, ← abs_mul, h1, abs_one, one_mul]
  refine hc.trans ((mul_le_mul_of_nonneg_left hn (abs_nonneg c)).trans ?_)
  rw [mul_max_of_nonneg _ _ (abs_nonneg c), h2', h1']
  refine max_le ?_ ?_
  · calc a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      _ ≤ 2 := by norm_num
  · linarith

/-- Lower bound of `B = c • coRA_lin` (`‖B⁻¹‖ ≤ 2a`). -/
theorem w4_B_lower {c μt μw e a : ℝ} (ha : 1 ≤ a) (he : |e| ≤ 1) (h1 : c * μt = 1) (h2 : c * μw = a⁻¹) (v : E7) :
    ‖v‖ ^ 2 ≤ 4 * a ^ 2 * ‖(c • coRA_lin μt μw e) v‖ ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hcoord : ∀ i, E7.coord i ((c • coRA_lin μt μw e) v) = c * E7.coord i (coRA_lin μt μw e v) := fun i => by
    simp
  rw [E7.norm_sq_eq, E7.norm_sq_eq]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt μw e v
  simp only [Fin.sum_univ_seven, hcoord, c0, c1, c2, c3, c4, c5, c6]
  set x0 := E7.coord 0 v; set x1 := E7.coord 1 v; set x2 := E7.coord 2 v; set x3 := E7.coord 3 v
  set x4 := E7.coord 4 v; set x5 := E7.coord 5 v; set x6 := E7.coord 6 v
  have e0 : ∀ x : ℝ, c * (μw * x) = a⁻¹ * x := fun x => by rw [← mul_assoc, h2]
  have et : ∀ x : ℝ, c * (μt * x) = x := fun x => by rw [← mul_assoc, h1, one_mul]
  rw [e0, e0, e0, e0, et, et, et]
  have hee : e * e ≤ 1 := by
    have : e * e = |e| * |e| := (abs_mul_abs_self e).symm
    rw [this]; nlinarith [abs_nonneg e]
  have hx1 : x1 * x1 ≤ 2 * ((x1 - e * x3) * (x1 - e * x3)) + 2 * x3 * x3 := by
    nlinarith [sq_nonneg (x1 - e * x3 - e * x3), mul_self_nonneg x3, mul_nonneg (sub_nonneg.2 hee) (mul_self_nonneg x3)]
  have hinv : ∀ x : ℝ, 4 * a ^ 2 * (a⁻¹ * x * (a⁻¹ * x)) = 4 * (x * x) := fun x => by field_simp
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hy := mul_self_nonneg (x1 - e * x3)
  have hx2 := mul_self_nonneg x2
  have hx3 := mul_self_nonneg x3
  have hT : 0 ≤ (x1 - e * x3) * (x1 - e * x3) + x2 * x2 + x3 * x3 := by linarith
  have h4 : 4 * a ^ 2 * ((x1 - e * x3) * (x1 - e * x3) + x2 * x2 + x3 * x3) ≥
      4 * ((x1 - e * x3) * (x1 - e * x3) + x2 * x2 + x3 * x3) := by nlinarith
  have e4 : 4 * a ^ 2 * (a⁻¹ * x0 * (a⁻¹ * x0) + (x1 - e * x3) * (x1 - e * x3) + x2 * x2 + x3 * x3 +
      a⁻¹ * x4 * (a⁻¹ * x4) + a⁻¹ * x5 * (a⁻¹ * x5) + a⁻¹ * x6 * (a⁻¹ * x6)) =
      4 * a ^ 2 * (a⁻¹ * x0 * (a⁻¹ * x0)) + 4 * a ^ 2 * ((x1 - e * x3) * (x1 - e * x3) + x2 * x2 + x3 * x3) +
        4 * a ^ 2 * (a⁻¹ * x4 * (a⁻¹ * x4)) + 4 * a ^ 2 * (a⁻¹ * x5 * (a⁻¹ * x5)) +
        4 * a ^ 2 * (a⁻¹ * x6 * (a⁻¹ * x6)) := by ring
  rw [e4, hinv, hinv, hinv, hinv]
  nlinarith [mul_self_nonneg x0, mul_self_nonneg x4, mul_self_nonneg x5, mul_self_nonneg x6]

/-- `x log (1/x)` is small for small `x`. -/
theorem w4_small (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x : ℝ, 0 < x → x ≤ ε₀ → M * (x * Real.log (1 / x)) ≤ 1 := by
  refine ⟨min (1 / 2) ((1 / (2 * (M + 1))) ^ 2), lt_min (by norm_num) (by positivity), fun x hx hxe => ?_⟩
  set r := Real.sqrt x with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hxr : x = r ^ 2 := (Real.sq_sqrt hx.le).symm
  have hx1 : x ≤ (1 / (2 * (M + 1))) ^ 2 := hxe.trans (min_le_right _ _)
  have hr1 : r ≤ 1 / (2 * (M + 1)) := by
    rw [hr]
    calc Real.sqrt x ≤ Real.sqrt ((1 / (2 * (M + 1))) ^ 2) := Real.sqrt_le_sqrt hx1
      _ = 1 / (2 * (M + 1)) := Real.sqrt_sq (by positivity)
  have hlog : Real.log (1 / x) ≤ 2 / r := by
    have h1 : Real.log (1 / x) = 2 * Real.log (1 / r) := by
      rw [hxr, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 hr0)
    rw [h1]
    have : 1 / r - 1 ≤ 1 / r := by linarith
    calc 2 * Real.log (1 / r) ≤ 2 * (1 / r) := by linarith
      _ = 2 / r := by ring
  have hxl : x * Real.log (1 / x) ≤ 2 * r := by
    calc x * Real.log (1 / x) ≤ x * (2 / r) := mul_le_mul_of_nonneg_left hlog hx.le
      _ = 2 * r := by rw [hxr]; field_simp
  calc M * (x * Real.log (1 / x)) ≤ M * (2 * r) := mul_le_mul_of_nonneg_left hxl hM
    _ ≤ M * (2 * (1 / (2 * (M + 1)))) := by gcongr
    _ = M / (M + 1) := by field_simp
    _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith

theorem w4_frame_pull {w : Alt 3} (hw : IsPositive w) (M : E7 →L[ℝ] E7) (hM : Function.Injective M) (v : E7) :
    ‖frame (pullAlt M w) v‖ ^ 2 = ‖frame w (M v)‖ ^ 2 := by
  obtain ⟨B0, hB⟩ := isInv_of_inj M hM
  let B : E7 ≃L[ℝ] E7 := B0
  have hBM : (B : E7 →L[ℝ] E7) = M := hB
  have h := formInner_pullAlt hw B v v
  rw [hBM, formInner_apply, real_inner_self_eq_norm_sq] at h
  have e : M v = B v := by rw [← hBM]; rfl
  rw [h, e, formInner_apply, real_inner_self_eq_norm_sq]

theorem w4_pos_pull {w : Alt 3} (hw : IsPositive w) (M : E7 →L[ℝ] E7) (hM : Function.Injective M) :
    IsPositive (pullAlt M w) := by
  obtain ⟨B0, hB⟩ := isInv_of_inj M hM
  let B : E7 ≃L[ℝ] E7 := B0
  have hBM : (B : E7 →L[ℝ] E7) = M := hB
  rw [← hBM]
  exact csAux_isPositive_pullAlt hw B

/-- Rescaling of a transferred form (copy of `CoreReadingA7.coRA_rescale` with `Y = 0`):
`s⁻³ pullAlt B X = pullAlt ((s'/s) B) (s'⁻³ X)`. -/
theorem w4_rescale (B : E7 →L[ℝ] E7) (X : Alt 3) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    s⁻¹ ^ 3 • pullAlt B X = pullAlt ((s' / s) • B) (s'⁻¹ ^ 3 • X) := by
  have hlin : pullAlt B (s'⁻¹ ^ 3 • X) = s'⁻¹ ^ 3 • pullAlt B X := by
    rw [← pullCLM_apply, map_smul, pullCLM_apply]
  rw [pullAlt_smul', hlin, smul_smul]
  congr 1
  field_simp

end CoreReadingW1
end Approx
end EinsteinSmallDiameter
