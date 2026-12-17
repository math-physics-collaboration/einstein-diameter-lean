import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1a

/-!
# AtlasModelsCoreReadingAuxW1b: `coRA_hat_props'`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW1

open Construction Existence Nil Models Construction.AHEndModel AtlasCpt15 AtlasCpt22 CoreReadingA2

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem w1_gChart_snd (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (gY : E4 → AH.Y) {a : ℝ} (ha : a ≠ 0) (v : E7) :
    (gChart P AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (P.gs / a) v).2 = gY (wProj v) := by
  show gY (a • ((0 : E4) + (a⁻¹ • ContinuousLinearMap.id ℝ E4) (wProj v))) = _
  simp [smul_smul, mul_inv_cancel₀ ha]

theorem w1_hat_val (I : ConstructionInput) (d : CoreCover I.P I.AH) (n₀ : E3) (gY : E4 → I.AH.Y) {a : ℝ} (ha : a ≠ 0)
    (hr : ∀ w, I.P.gs * I.AH.r (gY w) < I.P.r1) (v : E7) :
    (coRA_hat I d n₀ gY a v).1 = gChart I.P I.AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (I.P.gs / a) v := by
  have hin : gChart I.P I.AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (I.P.gs / a) v ∈ coreCoverOpens I.P I.AH := by
    show I.P.gs * I.AH.r (gChart I.P I.AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (I.P.gs / a) v).2 < I.P.r1
    rw [w1_gChart_snd I.P I.AH n₀ gY ha]
    exact hr _
  unfold coRA_hat toCoreCover
  rw [dif_pos hin]

theorem w1_hat_smooth (I : ConstructionInput) (d : CoreCover I.P I.AH) (n₀ : E3) (gY : E4 → I.AH.Y) {a : ℝ}
    (ha : a ≠ 0) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ gY) (hr : ∀ w, I.P.gs * I.AH.r (gY w) < I.P.r1) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coRA_hat I d n₀ gY a) := by
  have hgd : ContMDiff 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ gY (a • w)) :=
    hg.comp (contDiff_id.const_smul a).contMDiff
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v ↦ (coRA_hat I d n₀ gY a v).1) := by
    have e : (fun v ↦ (coRA_hat I d n₀ gY a v).1) =
        gChart I.P I.AH n₀ (fun w ↦ gY (a • w)) 0 a⁻¹ (I.P.gs / a) := funext (w1_hat_val I d n₀ gY ha hr)
    rw [e]
    intro p
    refine rawChart_contMDiffAt I.AH _ _ _ p ?_
    have := affF_contMDiffAt (fun w : E4 ↦ gY (a • w)) 0 (a⁻¹ • ContinuousLinearMap.id ℝ E4) (wProj p) (by
      simpa using (hgd (0 + (a⁻¹ • ContinuousLinearMap.id ℝ E4) (wProj p))))
    exact this
  exact (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) (coRA_hat I d n₀ gY a)).1 hy

theorem coRA_hat_props' (Cy : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : ConstructionInput) (chartY : I.AH.Y → E4 → I.AH.Y), GoodChartY I.AH Cy chartY →
      ∀ (d : CoreCover I.P I.AH) (n₀ : E3) (y : I.AH.Y) (R : ℝ), I.AH.r y ≤ R →
        I.P.gs * (R + 1) < Scales.rc I.P → I.P.gs * (R + 1) < I.P.r1 → I.P.gs ≤ I.P.LT →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (coRA_hat I d n₀ (chartY y) (coRA_a Cy)) ∧
        (∀ p, I.P.gs * I.AH.r (coRA_hat I d n₀ (chartY y) (coRA_a Cy) p).1.2 < Scales.rc I.P) ∧
        RefPhi (phiProd I.P I.AH) (coRA_hat I d n₀ (chartY y) (coRA_a Cy)) (I.P.gs / coRA_a Cy) A := by
  obtain ⟨CY, hCY0, hCY⟩ := jb_ycg_W (max Cy 0) 1 (le_max_right _ _) zero_le_one
  have ha1 := coRA_a_ge Cy
  have hapos := coRA_a_pos Cy
  set a := coRA_a Cy with hadef
  obtain ⟨A₀, hA₀, hA⟩ := refPhi_gen 1 (a ^ 2 * CY) zero_le_one (by positivity)
  refine ⟨A₀, hA₀, fun I chartY hc d n₀ y R hyR h1 h2 h3 => ?_⟩
  obtain ⟨hsm, -, -, hmet, hrr, -⟩ := w1_good_proj hc
  have hCy := w1_Cy_pos hc y
  have hgs := I.P.gs_pos
  have ha0 : a ≠ 0 := hapos.ne'
  have hr : ∀ w, I.P.gs * I.AH.r (chartY y w) < I.P.r1 := fun w => by
    have h4 := (abs_le.1 (hrr y w)).2
    have : I.AH.r (chartY y w) ≤ R + 1 := by linarith
    nlinarith
  have hsmooth := w1_hat_smooth I d n₀ (chartY y) ha0 (hsm y) hr
  have hval := w1_hat_val I d n₀ (chartY y) ha0 hr
  have hgd : ContMDiff 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ chartY y (a • w)) :=
    (hsm y).comp (contDiff_id.const_smul a).contMDiff
  refine ⟨hsmooth, fun p => ?_, ?_⟩
  · rw [hval, w1_gChart_snd I.P I.AH n₀ (chartY y) ha0]
    have h4 := (abs_le.1 (hrr y (wProj p))).2
    have : I.AH.r (chartY y (wProj p)) ≤ R + 1 := by linarith
    nlinarith
  · have hs0 : 0 < I.P.gs / a := div_pos hgs hapos
    have hτ0 : 0 < a⁻¹ := inv_pos.2 hapos
    have hρ : I.P.gs * a⁻¹ = I.P.gs / a := by rw [div_eq_mul_inv]
    have hbd : |I.P.gs / a * I.P.LT / (I.P.L2 * I.P.L3)| ≤ 1 := by
      have hT := I.P.LT_pos
      have hL2 := I.P.L2_ge
      have hL3 := I.P.L3_ge
      have hsle : I.P.gs / a ≤ I.P.LT := (div_le_self hgs.le ha1).trans h3
      have h2p := I.P.L2_pos
      have h3p := I.P.L3_pos
      have hL23 : 0 < I.P.L2 * I.P.L3 := mul_pos h2p h3p
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hs0.le hT.le) hL23.le), div_le_one hL23]
      nlinarith [mul_le_mul hsle (le_refl I.P.LT) hT.le hT.le, mul_le_mul hL2 hL3 (by linarith) h2p.le]
    have hwp : ∀ p ∈ ball (0 : E7) 1, wProj p ∈ ball (0 : E4) 1 := fun p hp => by
      rw [mem_ball_zero_iff] at hp ⊢
      exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
    have hmet' : ∀ p ∈ ball (0 : E7) 1, ∀ u : E4, (1 / 2) * ‖u‖ ^ 2 ≤
        ‖(mfderiv 𝓘₄ 𝓘₄ (fun w : E4 ↦ chartY y (a • w)) ((0 : E4) + a⁻¹ • wProj p)) u‖ ^ 2 := by
      intro p hp u
      have e1 : a • ((0 : E4) + a⁻¹ • wProj p) = wProj p := by
        rw [zero_add, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      rw [w1_mfderiv_dil _ (hsm y) a, e1]
      have h5 := (hmet y (wProj p) (hwp p hp) (a • u)).1
      have h6 : (mfderiv 𝓘₄ 𝓘₄ (chartY y) (wProj p)).comp (a • ContinuousLinearMap.id ℝ E4) u =
          mfderiv 𝓘₄ 𝓘₄ (chartY y) (wProj p) (a • u) := rfl
      refine le_trans ?_ h5
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_mul_eq_div, le_div_iff₀ hCy, hadef, coRA_a, abs_of_pos hCy]
      nlinarith
    have hJB : ∀ j : Fin 3, ShellReduceAux.JB 3 (ball (0 : E7) 1)
        (fun p ↦ ycg I.AH (fun w : E4 ↦ chartY y (a • w)) 0 a⁻¹ (I.AH.W j).val p) (a ^ 2 * CY) := by
      intro j
      have h0 := hCY I.AH (chartY y) 0 1 1 Set.univ isOpen_univ (hsm y).contMDiffOn (Set.subset_univ _) one_pos le_rfl
        (by simp) (fun i z hz j' hj' => (w1_wread_closed hc y i z hz j' hj').trans (le_max_left _ _)) j
      have h7 := h0.smul_const isOpen_ball (a ^ 2)
      rw [abs_of_nonneg (by positivity)] at h7
      have e : (fun p ↦ ycg I.AH (fun w : E4 ↦ chartY y (a • w)) 0 a⁻¹ (I.AH.W j).val p) =
          fun p ↦ a ^ 2 • ycg I.AH (chartY y) 0 1 (I.AH.W j).val p :=
        funext fun p => w1_ycg_dil I.AH (chartY y) (hsm y) ha0 j p
      rw [e]
      exact h7
    have key := hA I.P I.AH n₀ (fun w : E4 ↦ chartY y (a • w)) 0 a⁻¹ (I.P.gs / a) hs0 hτ0 hρ hbd
      (fun p _ => hgd.contMDiffAt) hmet' hJB
    have e : (fun v ↦ (coRA_hat I d n₀ (chartY y) a v).1) =
        gChart I.P I.AH n₀ (fun w ↦ chartY y (a • w)) 0 a⁻¹ (I.P.gs / a) := funext hval
    have hread : ∀ y' : E7, chartReading (coRA_hat I d n₀ (chartY y) a) (phiProd I.P I.AH) y' =
        chartReading (gChart I.P I.AH n₀ (fun w ↦ chartY y (a • w)) 0 a⁻¹ (I.P.gs / a)) (phiProdX I.P I.AH) y' := by
      intro y'
      rw [reading_val_phiProd _ _ _ y' (hsmooth.mdifferentiable (by simp) y'), e]
    simpa only [RefPhi, hread] using key

end CoreReadingW1
end Approx
end EinsteinSmallDiameter
