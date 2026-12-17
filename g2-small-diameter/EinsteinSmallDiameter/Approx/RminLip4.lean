import EinsteinSmallDiameter.Approx.RminLip3

/-!
# `d(cutoff(r_min/2R))` in the coframe

* `rml_single`: if `r_min y < L_T/4` there is exactly one plane `q` within `L_T/4` of `y`, and `r_min = r_q` on
  the open tube `{r_q < L_T/4}` (from `tubes_disjoint`).
* `rml_cutoff_deriv_bound`: `|cutoff'| ≤ K`.
* `rml_mt_r_le`: `m̃ r ≤ 1/128` for `r ≤ L_T/4`.
* `rml_cutoff_frame_pt`: for every `p` of the bulk cover, `d(cutoff(r_min∘π/2R))_p = s ∘ cofr_p` with `‖s‖ ≤ K/R`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

/-- On `{r_min < L_T/4}` exactly one plane is within `L_T/4`; `r_min` equals its radius on its tube. -/
theorem rml_single (P : Params) (y : H) (hy : rmin P.L2 P.L3 P.LT y < P.LT / 4) :
    ∃ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q y < P.LT / 4 ∧
      ∀ y' : H, rPlane P.L2 P.L3 P.LT q y' < P.LT / 4 →
        rmin P.L2 P.L3 P.LT y' = rPlane P.L2 P.L3 P.LT q y' := by
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (f := fun q : PlaneIdx => rPlane P.L2 P.L3 P.LT q y) hy
  refine ⟨q, hq, fun y' hy' => le_antisymm (rmin_le_rPlane _ _ _ q y') ?_⟩
  refine le_ciInf (fun q' => ?_)
  by_cases h : q' = q
  · subst h; exact le_rfl
  · by_contra hlt
    push_neg at hlt
    exact tubes_disjoint P.LT_pos P.L2_ge P.L3_ge h y' (hlt.trans hy') hy'

theorem rml_cutoff_deriv_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv cutoff t| ≤ K := by
  have hc : Continuous (deriv cutoff) := cutoff_contDiff.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  by_cases h1 : t ∈ Set.Icc (1 : ℝ) 2
  · have h := hK t h1
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have h0 : deriv cutoff t = 0 := by
      rw [Set.mem_Icc, not_and_or] at h1
      rcases h1 with h | h
      · have hev : cutoff =ᶠ[nhds t] fun _ => (1 : ℝ) :=
          (eventually_lt_nhds (not_le.1 h)).mono (fun x hx => cutoff_of_le (le_of_lt hx))
        rw [hev.deriv_eq, deriv_const]
      · have hev : cutoff =ᶠ[nhds t] fun _ => (0 : ℝ) :=
          (eventually_gt_nhds (not_le.1 h)).mono (fun x hx => cutoff_of_ge (le_of_lt hx))
        rw [hev.deriv_eq, deriv_const]
    rw [h0]; simp

theorem rml_mt_r_le (P : Params) (r : ℝ) (hr : r < P.LT / 4) : Scales.mt P * r ≤ 1 := by
  have hLT := P.LT_pos
  have h23 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by
    nlinarith [P.L2_ge, P.L3_ge, mul_le_mul P.L2_ge P.L3_ge (by positivity) (by linarith [P.L2_pos])]
  have hmt : 0 ≤ Scales.mt P := by
    unfold Scales.mt; have := P.L2_pos; have := P.L3_pos; positivity
  have h1 : Scales.mt P * P.LT ≤ 1 / 32 := by
    unfold Scales.mt
    rw [div_mul_eq_mul_div, div_le_iff₀ (by have := P.L2_pos; have := P.L3_pos; positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hr.le hmt]


/-- Norm of a rescaled covector: pure algebra. -/
theorem rml_norm_scaled (d : Fin 6 → ℝ) (κ K R : ℝ) (hR : 0 < R) (hK0 : 0 ≤ K) (hd : ∑ a, d a ^ 2 ≤ 2)
    (hκ : |κ| ≤ K / (2 * R)) : ‖rmlCov (fun a => κ * d a)‖ ≤ K / R := by
  refine rml_covec_norm _ _ (div_nonneg hK0 hR.le) ?_
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  have hk2 : κ ^ 2 ≤ (K / (2 * R)) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hκ]) (abs_le.1 hκ).2
  have h3 : (K / (2 * R)) ^ 2 * 2 ≤ (K / R) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg K, mul_nonneg (sq_nonneg K) (sq_nonneg R)]
  calc κ ^ 2 * ∑ i : Fin 6, d i ^ 2 ≤ (K / (2 * R)) ^ 2 * 2 :=
        mul_le_mul hk2 hd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ (K / R) ^ 2 := h3

/-- The flat part of the single-plane case: in the chart, away from the plane, `cutoff(‖Y‖/2R)` is smooth and its frame
derivatives are `κ` times those of `‖Y‖` with `|κ| ≤ K/(2R)`. -/
theorem rml_flat_part (P : Params) (q : PlaneIdx) (R K : ℝ) (hR : 0 < R) (hK : ∀ t, |deriv cutoff t| ≤ K)
    (w0 : E6) (hpos : 0 < ‖rmlY P q w0‖) :
    ContDiffAt ℝ ∞ (fun w : E6 => cutoff (‖rmlY P q w‖ / (2 * R))) w0 ∧
      ∃ κ : ℝ, |κ| ≤ K / (2 * R) ∧ ∀ a : Fin 6,
        fderiv ℝ (fun w : E6 => cutoff (‖rmlY P q w‖ / (2 * R))) w0 (Xf P a w0) =
          κ * fderiv ℝ (fun w : E6 => rPlane P.L2 P.L3 P.LT q (toE6.symm w)) w0 (Xf P a w0) := by
  have hYne : rmlY P q w0 ≠ 0 := norm_pos_iff.1 hpos
  have hg : ContDiffAt ℝ ∞ (fun w : E6 => ‖rmlY P q w‖) w0 :=
    (contDiffAt_norm ℝ hYne).comp w0 (rml_contDiff_Y P q).contDiffAt
  have e1 : (fun w : E6 => rPlane P.L2 P.L3 P.LT q (toE6.symm w)) = fun w => ‖rmlY P q w‖ := by
    funext w; exact rml_r_eq _ _ _
  refine ⟨(cutoff_contDiff.contDiffAt).comp w0 (hg.div_const _), ?_⟩
  have hgd : HasFDerivAt (fun w : E6 => ‖rmlY P q w‖) (fderiv ℝ (fun w : E6 => ‖rmlY P q w‖) w0) w0 :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hg2 : HasFDerivAt (fun w : E6 => (2 * R)⁻¹ * ‖rmlY P q w‖)
      ((2 * R)⁻¹ • fderiv ℝ (fun w : E6 => ‖rmlY P q w‖) w0) w0 := hgd.const_mul _
  have hc0 : HasDerivAt cutoff (deriv cutoff ((2 * R)⁻¹ * ‖rmlY P q w0‖)) ((2 * R)⁻¹ * ‖rmlY P q w0‖) :=
    ((cutoff_contDiff.differentiable (by simp)) _).hasDerivAt
  have hfd := hc0.comp_hasFDerivAt w0 hg2
  have hfun : (fun w : E6 => cutoff (‖rmlY P q w‖ / (2 * R))) =
      cutoff ∘ (fun w : E6 => (2 * R)⁻¹ * ‖rmlY P q w‖) := by
    funext w; simp [div_eq_inv_mul]
  have hq0 : ‖rmlY P q w0‖ / (2 * R) = (2 * R)⁻¹ * ‖rmlY P q w0‖ := div_eq_inv_mul _ _
  refine ⟨deriv cutoff ((2 * R)⁻¹ * ‖rmlY P q w0‖) * (2 * R)⁻¹, ?_, fun a => ?_⟩
  · rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * R), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
  · rw [e1, hfun, hfd.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

/-- The single-plane case: at `p` with `2R ≤ r_q(π p) ≤ 4R`. -/
theorem rml_single_case (I : ConstructionInput) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ t, |deriv cutoff t| ≤ K)
    (p : BulkCover I.D) (q : PlaneIdx) (h1 : 2 * I.P.R ≤ rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p))
    (h2 : rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p) ≤ 4 * I.P.R) :
    ∃ s : E7 →L[ℝ] ℝ,
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q' : BulkCover I.D =>
        cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q') / (2 * I.P.R))) p : E7 →L[ℝ] ℝ) =
        s.comp (cofr I p) ∧ ‖s‖ ≤ K / I.P.R := by
  have hR := I.P.R_pos
  have hnorm : ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ = rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p) := by
    rw [← rml_r_eq, Equiv.symm_apply_apply]
  have hrpos : 0 < ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ := by rw [hnorm]; linarith
  obtain ⟨hsm, κ, hκ, hcoef⟩ := rml_flat_part I.P q I.P.R K hR hK _ hrpos
  have hfsm : ContDiffAt ℝ ∞ ((fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) ∘ toE6.symm)
      (toE6 (bulkProj I.D p)) := by
    have e : ((fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) ∘ toE6.symm) =
        fun w : E6 => cutoff (‖rmlY I.P q w‖ / (2 * I.P.R)) := by
      funext w; simp only [Function.comp, rml_r_eq]
    rw [e]; exact hsm
  have hmain := rml_mfderiv_frame I p _ hfsm
  have hc : (fun a : Fin 6 => dH (fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R)))
      (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a)) = fun a =>
      κ * fderiv ℝ (fun w : E6 => rPlane I.P.L2 I.P.L3 I.P.LT q (toE6.symm w)) (toE6 (bulkProj I.D p))
        (Xf I.P a (toE6 (bulkProj I.D p))) := by
    funext a
    have e : (fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) ∘ toE6.symm =
        fun w : E6 => cutoff (‖rmlY I.P q w‖ / (2 * I.P.R)) := by
      funext w; simp only [Function.comp, rml_r_eq]
    have e2 : dH (fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) (bulkProj I.D p)
        (frameVec I.P (bulkProj I.D p) a) = fderiv ℝ ((fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' /
          (2 * I.P.R))) ∘ toE6.symm) (toE6 (bulkProj I.D p)) (Xf I.P a (toE6 (bulkProj I.D p))) := by
      simp only [dH, Xf, Equiv.symm_apply_apply]
    rw [e2, e]
    exact hcoef a
  have hmt : Scales.mt I.P * ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ ≤ 1 := by
    refine rml_mt_r_le I.P _ ?_
    have := I.P.R_lt_LT
    rw [hnorm]
    linarith
  have hmt0 : 0 ≤ Scales.mt I.P := by
    unfold Scales.mt; have := I.P.L2_pos; have := I.P.L3_pos; have := I.P.LT_pos; positivity
  have hsum := rml_frame_sum_sq I.P q (toE6 (bulkProj I.D p)) hrpos
  have hsum2 : ∑ i : Fin 6, (fderiv ℝ (fun w : E6 => rPlane I.P.L2 I.P.L3 I.P.LT q (toE6.symm w))
      (toE6 (bulkProj I.D p)) (Xf I.P i (toE6 (bulkProj I.D p)))) ^ 2 ≤ 2 := by
    refine hsum.trans ?_
    have h0 : 0 ≤ Scales.mt I.P * ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ := mul_nonneg hmt0 (norm_nonneg _)
    have h5 : (Scales.mt I.P * ‖rmlY I.P q (toE6 (bulkProj I.D p))‖) ^ 2 ≤ 1 := pow_le_one₀ h0 hmt
    have h6 : Scales.mt I.P ^ 2 * ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ ^ 2 =
        (Scales.mt I.P * ‖rmlY I.P q (toE6 (bulkProj I.D p))‖) ^ 2 := by ring
    linarith
  have hn := rml_norm_scaled _ κ K I.P.R hR hK0 hsum2 hκ
  exact ⟨_, hmain, by rw [hc]; exact hn⟩

/-- **Pointwise statement of `kdm_cutoff_frame`.** -/
theorem rml_cutoff_frame_pt (I : ConstructionInput) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ t, |deriv cutoff t| ≤ K)
    (p : BulkCover I.D) :
    ∃ s : E7 →L[ℝ] ℝ,
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D =>
        cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) p : E7 →L[ℝ] ℝ) =
        s.comp (cofr I p) ∧ ‖s‖ ≤ K / I.P.R := by
  have hR := I.P.R_pos
  have hKR : 0 ≤ K / I.P.R := div_nonneg hK0 hR.le
  have hcont : Continuous (fun q : BulkCover I.D => rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q)) :=
    (continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp (bt_bulkProj_smooth I.D).continuous
  have hconst : ∀ c : ℝ, (∀ᶠ q in nhds p, cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R)) = c) →
      ∃ s : E7 →L[ℝ] ℝ,
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D =>
          cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) p : E7 →L[ℝ] ℝ) =
          s.comp (cofr I p) ∧ ‖s‖ ≤ K / I.P.R := by
    intro c hev
    refine ⟨0, ?_, by simpa using hKR⟩
    have h : (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) =ᶠ[nhds p]
        fun _ => c := hev
    exact (h.mfderiv_eq).trans (by rw [mfderiv_const]; rfl)
  rcases lt_or_ge (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) (2 * I.P.R) with h1 | h1
  · refine hconst 1 ?_
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h1] with q hq
    exact cutoff_of_le ((div_le_one (by positivity)).2 hq.le)
  rcases lt_or_ge (4 * I.P.R) (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) with h2 | h2
  · refine hconst 0 ?_
    filter_upwards [(continuousAt_const (y := 4 * I.P.R)).eventually_lt hcont.continuousAt h2] with q hq
    exact cutoff_of_ge ((le_div_iff₀ (by positivity)).2 (by linarith))
  -- the single-plane region
  have hlt : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) < I.P.LT / 4 := by have := I.P.R_lt_LT; linarith
  obtain ⟨q, hq, hqr⟩ := rml_single I.P (bulkProj I.D p) hlt
  have hcq : Continuous (fun q' : BulkCover I.D => rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q')) :=
    (continuous_rPlane _ _ _ q).comp (bt_bulkProj_smooth I.D).continuous
  have hev : ∀ᶠ q' in nhds p, rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q') =
      rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q') := by
    filter_upwards [hcq.continuousAt.eventually_lt continuousAt_const hq] with q' h using hqr _ h
  have hh : (fun q' : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q') / (2 * I.P.R))) =ᶠ[nhds p]
      fun q' => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q') / (2 * I.P.R)) := by
    filter_upwards [hev] with q' h
    rw [h]
  have hrq : rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) :=
    (hqr _ hq).symm
  obtain ⟨s, hs1, hs2⟩ := rml_single_case I K hK0 hK p q (by rw [hrq]; exact h1) (by rw [hrq]; exact h2)
  exact ⟨s, (hh.mfderiv_eq).trans hs1, hs2⟩

end EinsteinSmallDiameter.Approx.RminLip
