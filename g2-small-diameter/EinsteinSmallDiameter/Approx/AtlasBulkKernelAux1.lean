import EinsteinSmallDiameter.Approx.ChartNormR

/-!
# Bulk kernel clause, auxiliary 1: `cn_R_bounds` for forms of any degree `k`
(verbatim copy of `ChartNorm.cn_R_bounds` with `Alt 4` replaced by `Alt k`).
-/

open scoped ContDiff Manifold InnerProductSpace
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem abk_R_bounds (k : ℕ) (M K1' K2' Dt : ℝ) (hM : 0 < M) (hK1 : 0 ≤ K1') (hK2 : 0 ≤ K2') (hDt : 0 ≤ Dt) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P : Params} {ρ : ℝ}, 0 < ρ → ∀ {U : Set E7}, IsOpen U →
      ∀ {Λ : E7 → E7 →L[ℝ] E7}, ContDiff ℝ ∞ Λ → ∀ {Y : E7 → E6}, ContDiff ℝ ∞ Y →
      FrameRel P ρ Λ Y U →
      (∀ q ∈ U, ‖Λ q‖ ≤ M ∧ ‖fderiv ℝ Λ q‖ ≤ K1' ∧
        ∀ e a b, ‖fderiv ℝ (fderiv ℝ Λ) q e a b‖ ≤ K2' * ‖e‖ * ‖a‖ * ‖b‖) →
      ∀ {t6 : E6 → Alt k} {B : ℝ}, 0 ≤ B → (∀ q ∈ U, ContDiffAt ℝ ∞ t6 (Y q)) →
      (∀ q ∈ U, ‖t6 (Y q)‖ ≤ B) → (∀ q ∈ U, ∀ i, ‖DIter P [i] t6 (Y q)‖ ≤ Dt * B / ρ) →
      (∀ q ∈ U, ∀ i j, ‖DIter P [j] (DIter P [i] t6) (Y q)‖ ≤ Dt * B / ρ ^ 2) →
      ∀ q ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun p => pullAlt (Λ p) (t6 (Y p))) q‖ ≤ K * B := by
  have hPj := csn_contDiff_pullAlt_joint k
  have hKc : IsCompact (Metric.closedBall (0 : E7 →L[ℝ] E7) M ×ˢ Metric.closedBall (0 : Alt k) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M0, M1, M2, hM0, hM1, hM2, hj⟩ := cn_comp_jets (E := E7) (P := Set.univ) isOpen_univ
    (hPj.contDiffOn.of_le (by norm_cast)) hKc (Set.subset_univ _)
  set Dm : ℝ := max K1' (6 * Dt * M) with hDm
  set D2a : ℝ := max K2' (6 * Dt * K1' + 36 * Dt * M ^ 2) with hD2a
  refine ⟨3 + M0 + M1 * Dm + M1 * D2a + M2 * Dm ^ 2, by positivity, ?_⟩
  intro P ρ hρ U hU Λ hΛ Y hY hrel hΛb t6 B hB ht6 htB htD1 htD2 q hq j hj'
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hρabs : |ρ| = ρ := abs_of_pos hρ
  by_cases hB0 : B = 0
  · subst hB0
    have hz : ∀ p ∈ U, t6 (Y p) = 0 := fun p hp => norm_le_zero_iff.1 (htB p hp)
    have hev : (fun p => pullAlt (Λ p) (t6 (Y p))) =ᶠ[nhds q] fun _ => (0 : Alt k) := by
      filter_upwards [hU.mem_nhds hq] with p hp
      rw [hz p hp]; ext v; simp [pullAlt_apply]
    have := (hev.iteratedFDeriv ℝ j).self_of_nhds
    rw [this]
    simp
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hBpos
  set g : E7 → Alt k := fun p => t6 (Y p) with hg
  set t' : E7 → Alt k := fun p => B⁻¹ • g p with ht'
  have hgU : ContDiffOn ℝ ∞ g U := fun q' hq' => ((ht6 q' hq').comp q' hY.contDiffAt).contDiffWithinAt
  have ht'U : ContDiffOn ℝ ∞ t' U := hgU.const_smul B⁻¹
  have hgd : ∀ p ∈ U, DifferentiableAt ℝ g p := fun p hp =>
    ((hgU.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  have ht'd : ∀ p ∈ U, DifferentiableAt ℝ t' p := fun p hp =>
    ((ht'U.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  have hΛd : ∀ p, DifferentiableAt ℝ Λ p := fun p => hΛ.differentiable (by simp) p
  -- first derivative of t'
  have hdt1 : ∀ p ∈ U, ∀ v, ‖fderiv ℝ t' p v‖ ≤ (6 * Dt * M) * ‖v‖ := by
    intro p hp v
    have e : fderiv ℝ t' p = B⁻¹ • fderiv ℝ g p := fderiv_const_smul (hgd p hp) B⁻¹
    rw [e]
    simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hBinv]
    have h := fc1_bound hrel hYd (g := t6) hp ((ht6 p hp).differentiableAt (by simp))
      (b1 := Dt * B / ρ) (htD1 p hp) v
    have e2 : 6 * (|ρ| * ‖Λ p‖ * ‖v‖) * (Dt * B / ρ) = B * (6 * Dt * ‖Λ p‖ * ‖v‖) := by
      rw [hρabs]; field_simp
    rw [e2] at h
    have hΛp := (hΛb p hp).1
    calc B⁻¹ * ‖fderiv ℝ g p v‖ ≤ B⁻¹ * (B * (6 * Dt * ‖Λ p‖ * ‖v‖)) := by gcongr
      _ = 6 * Dt * ‖Λ p‖ * ‖v‖ := by field_simp
      _ ≤ (6 * Dt * M) * ‖v‖ := by gcongr
  have hdt2 : ∀ p ∈ U, ∀ e e', ‖fderiv ℝ (fderiv ℝ t') p e e'‖ ≤
      (6 * Dt * K1' + 36 * Dt * M ^ 2) * ‖e‖ * ‖e'‖ := by
    intro p hp e e'
    have hgdd : DifferentiableAt ℝ (fderiv ℝ g) p :=
      ((hgU.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have e0 : fderiv ℝ (fderiv ℝ t') p = B⁻¹ • fderiv ℝ (fderiv ℝ g) p := by
      have h1 : fderiv ℝ t' =ᶠ[nhds p] fun x => B⁻¹ • fderiv ℝ g x := by
        filter_upwards [hU.mem_nhds hp] with x hx
        exact fderiv_const_smul (hgd x hx) B⁻¹
      rw [h1.fderiv_eq]
      exact fderiv_const_smul hgdd B⁻¹
    rw [e0]
    simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hBinv]
    have h := fc2_bound hrel hU hY hΛ (g := t6) ht6 hp (b1 := Dt * B / ρ) (b2 := Dt * B / ρ ^ 2)
      (htD1 p hp) (htD2 p hp) e e'
    have e1 : 6 * (|ρ| * ‖fderiv ℝ Λ p‖ * ‖e‖ * ‖e'‖) * (Dt * B / ρ) =
        B * (6 * Dt * ‖fderiv ℝ Λ p‖ * ‖e‖ * ‖e'‖) := by rw [hρabs]; field_simp
    have e2 : 36 * (|ρ| * ‖Λ p‖ * ‖e'‖) * (|ρ| * ‖Λ p‖ * ‖e‖) * (Dt * B / ρ ^ 2) =
        B * (36 * Dt * ‖Λ p‖ ^ 2 * ‖e‖ * ‖e'‖) := by rw [hρabs]; field_simp
    rw [e1, e2] at h
    obtain ⟨hΛp, hDΛp, -⟩ := hΛb p hp
    have h0 : ‖Λ p‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΛp 2
    have hnn : 0 ≤ ‖e‖ * ‖e'‖ := by positivity
    have h5 : 6 * Dt * ‖fderiv ℝ Λ p‖ * ‖e‖ * ‖e'‖ + 36 * Dt * ‖Λ p‖ ^ 2 * ‖e‖ * ‖e'‖ ≤
        (6 * Dt * K1' + 36 * Dt * M ^ 2) * ‖e‖ * ‖e'‖ := by
      have a1 : 6 * Dt * ‖fderiv ℝ Λ p‖ ≤ 6 * Dt * K1' := by gcongr
      have a2 : 36 * Dt * ‖Λ p‖ ^ 2 ≤ 36 * Dt * M ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right (add_le_add a1 a2) hnn]
    calc B⁻¹ * ‖fderiv ℝ (fderiv ℝ g) p e e'‖ ≤
          B⁻¹ * (B * (6 * Dt * ‖fderiv ℝ Λ p‖ * ‖e‖ * ‖e'‖) + B * (36 * Dt * ‖Λ p‖ ^ 2 * ‖e‖ * ‖e'‖)) := by
          gcongr
      _ = (6 * Dt * ‖fderiv ℝ Λ p‖ * ‖e‖ * ‖e'‖ + 36 * Dt * ‖Λ p‖ ^ 2 * ‖e‖ * ‖e'‖) := by
          field_simp
      _ ≤ _ := h5
  -- the pair a = (Λ, t')
  set a : E7 → (E7 →L[ℝ] E7) × Alt k := fun p => (Λ p, t' p) with ha
  have haU' : ContDiffOn ℝ ∞ a U := hΛ.contDiffOn.prodMk ht'U
  have haU : ContDiffOn ℝ 2 a U := haU'.of_le (by norm_cast)
  have haK : ∀ y ∈ U, a y ∈ Metric.closedBall (0 : E7 →L[ℝ] E7) M ×ˢ Metric.closedBall (0 : Alt k) 1 := by
    intro y hy
    refine ⟨mem_closedBall_zero_iff.2 (hΛb y hy).1, mem_closedBall_zero_iff.2 ?_⟩
    show ‖B⁻¹ • t6 (Y y)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hBinv]
    calc B⁻¹ * ‖t6 (Y y)‖ ≤ B⁻¹ * B := by gcongr; exact htB y hy
      _ = 1 := inv_mul_cancel₀ hBpos.ne'
  have hda : ∀ p ∈ U, ∀ e, fderiv ℝ a p e = (fderiv ℝ Λ p e, fderiv ℝ t' p e) := by
    intro p hp e
    rw [DifferentiableAt.fderiv_prodMk (hΛd p) (ht'd p hp)]; rfl
  have hK1m : 0 ≤ Dm := le_max_of_le_left hK1
  have hda1 : ∀ p ∈ U, ∀ e, ‖fderiv ℝ a p e‖ ≤ Dm * ‖e‖ := by
    intro p hp e
    rw [hda p hp e, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖fderiv ℝ Λ p e‖ ≤ ‖fderiv ℝ Λ p‖ * ‖e‖ := (fderiv ℝ Λ p).le_opNorm e
        _ ≤ Dm * ‖e‖ := by
          have := ((hΛb p hp).2.1).trans (le_max_left K1' (6 * Dt * M))
          gcongr
    · exact (hdt1 p hp e).trans (by gcongr; exact le_max_right _ _)
  have hda1op : ∀ p ∈ U, ‖fderiv ℝ a p‖ ≤ Dm := fun p hp => cn_opNorm_le _ hK1m (hda1 p hp)
  have hda2 : ∀ p ∈ U, ∀ e e', ‖fderiv ℝ (fderiv ℝ a) p e e'‖ ≤ D2a * ‖e‖ * ‖e'‖ := by
    intro p hp e e'
    have hcd : ContDiffAt ℝ 2 a p := haU.contDiffAt (hU.mem_nhds hp)
    have hfa : DifferentiableAt ℝ (fderiv ℝ a) p :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hΛdd : DifferentiableAt ℝ (fderiv ℝ Λ) p :=
      (hΛ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have ht'c : ContDiffAt ℝ 2 t' p := (ht'U.contDiffAt (hU.mem_nhds hp)).of_le (by norm_cast)
    have ht'dd : DifferentiableAt ℝ (fderiv ℝ t') p :=
      (ht'c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc1 : DifferentiableAt ℝ (fun x => fderiv ℝ Λ x e') p := hΛdd.clm_apply (differentiableAt_const e')
    have hc2 : DifferentiableAt ℝ (fun x => fderiv ℝ t' x e') p := ht'dd.clm_apply (differentiableAt_const e')
    have hev : (fun x => fderiv ℝ a x e') =ᶠ[nhds p] fun x => (fderiv ℝ Λ x e', fderiv ℝ t' x e') := by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact hda x hx e'
    have e0 : fderiv ℝ (fderiv ℝ a) p e e' = (fderiv ℝ (fderiv ℝ Λ) p e e', fderiv ℝ (fderiv ℝ t') p e e') := by
      rw [← cn_fd_apply hfa e' e, hev.fderiv_eq, DifferentiableAt.fderiv_prodMk hc1 hc2]
      simp only [ContinuousLinearMap.prod_apply]
      rw [cn_fd_apply hΛdd e' e, cn_fd_apply ht'dd e' e]
    rw [e0, Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : ‖fderiv ℝ (fderiv ℝ Λ) p e e'‖ ≤ K2' * ‖e‖ * ‖e'‖ := by
        refine cn_opNorm_le _ (by positivity) fun b => ?_
        have := (hΛb p hp).2.2 e e' b
        nlinarith [this]
      refine h1.trans ?_
      have : K2' ≤ D2a := le_max_left _ _
      have hnn : 0 ≤ ‖e‖ * ‖e'‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hnn]
    · refine (hdt2 p hp e e').trans ?_
      have : 6 * Dt * K1' + 36 * Dt * M ^ 2 ≤ D2a := le_max_right _ _
      have hnn : 0 ≤ ‖e‖ * ‖e'‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hnn]
  obtain ⟨hR0, hR1, hR2⟩ := hj hU haU haK q hq
  set R' : E7 → Alt k := fun z => pullAlt (Λ z) (t' z) with hR'
  have hcdR : ContDiffAt ℝ ∞ R' q :=
    (hPj.contDiffAt (x := a q)).comp q (haU'.contDiffAt (hU.mem_nhds hq))
  have hRfun : (fun p => pullAlt (Λ p) (t6 (Y p))) = fun p => B • R' p := by
    funext p
    show pullAlt (Λ p) (t6 (Y p)) = B • pullAlt (Λ p) (B⁻¹ • t6 (Y p))
    have : ∀ (c : ℝ) (x : Alt k), pullAlt (Λ p) (c • x) = c • pullAlt (Λ p) x := fun c x => by ext v; rfl
    rw [this, smul_smul, mul_inv_cancel₀ hBpos.ne', one_smul]
  have hbd : ‖iteratedFDeriv ℝ j R' q‖ ≤ 3 + M0 + M1 * Dm + M1 * D2a + M2 * Dm ^ 2 := by
    have hD2a0 : 0 ≤ D2a := le_max_of_le_left hK2
    have hq0 : 0 ≤ M1 * Dm := by positivity
    have hq1 : 0 ≤ M1 * D2a := by positivity
    have hq2 : 0 ≤ M2 * Dm ^ 2 := by positivity
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      linarith [hR0]
    · rw [AtlasPartsAux4.apa4_it1]
      have := hda1op q hq
      have h2 : M1 * ‖fderiv ℝ a q‖ ≤ M1 * Dm := by gcongr
      linarith [hR1]
    · have hC0 : 0 ≤ M1 * D2a + M2 * Dm ^ 2 := by positivity
      have : ‖iteratedFDeriv ℝ 2 R' q‖ ≤ M1 * D2a + M2 * Dm ^ 2 := by
        refine ContinuousMultilinearMap.opNorm_le_bound hC0 fun m => ?_
        rw [iteratedFDeriv_two_apply]
        simp only [Fin.prod_univ_two]
        have h1 := hR2 (m 0) (m 1)
        have h3 := hda2 q hq (m 0) (m 1)
        have h4 := hda1 q hq (m 0)
        have h5 := hda1 q hq (m 1)
        have hn0 := norm_nonneg (m 0)
        have hn1 := norm_nonneg (m 1)
        have h6 : ‖fderiv ℝ a q (m 0)‖ * ‖fderiv ℝ a q (m 1)‖ ≤ (Dm * ‖m 0‖) * (Dm * ‖m 1‖) :=
          mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
        refine h1.trans ?_
        nlinarith [mul_le_mul_of_nonneg_left h3 hM1, mul_le_mul_of_nonneg_left h6 hM2, mul_nonneg hn0 hn1]
      linarith
  rw [hRfun, iteratedFDeriv_const_smul_apply' (hcdR.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_pos hBpos]
  nlinarith [mul_le_mul_of_nonneg_left hbd hBpos.le]


end ChartNorm
end Approx
end EinsteinSmallDiameter
