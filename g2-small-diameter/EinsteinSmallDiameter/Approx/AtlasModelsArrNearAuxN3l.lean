import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3j
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3k

/-!
# Near-plane coframe, file l: the lower bound of the end coframe (explicit `T³`-part, split of `E7`, `ghκ`-part)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs PcbPlus ExtX4 Phi1RR2 ShellReduceAux BulkTorsion

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem n3_tProj_apply (ξ : E7) (j : Fin 3) : tProj ξ j = E7.coord (![1, 2, 3] j) ξ := rfl

theorem n3_wProj_apply (ξ : E7) (j : Fin 4) : (wProj ξ).ofLp j = E7.coord (![0, 4, 5, 6] j) ξ := rfl

theorem n3_E7_split (ξ : E7) : ‖ξ‖ ^ 2 = ‖tProj ξ‖ ^ 2 + ‖wProj ξ‖ ^ 2 := by
  rw [E7.norm_sq_eq, prc_E4_norm_sq, u1_normsqG]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, n3_wProj_apply]
  have h0 := n3_tProj_apply ξ 0
  have h1 := n3_tProj_apply ξ 1
  have h2 := n3_tProj_apply ξ 2
  simp at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  ring

theorem n3_chartT_apply (P : Params) (n₀ : E3) (s : ℝ) (ξ : E7) :
    (chartT P n₀ s ξ 0 = s / P.LT * tProj ξ 0 + n₀ 1 * (s / P.L3 * tProj ξ 2)) ∧
    chartT P n₀ s ξ 1 = s / P.L2 * tProj ξ 1 ∧ chartT P n₀ s ξ 2 = s / P.L3 * tProj ξ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [chartT, nMulL, lamScale]

theorem n3_dpaLam_lower (P : Params) (n₀ : E3) {s : ℝ} (hs : 0 < s) (hκ : s * P.LT / (P.L2 * P.L3) ≤ 1 / 8)
    {w : E7} (hw : ‖tProj w‖ ≤ 1) (ξ : E7) :
    s ^ 2 / 2 * ‖tProj ξ‖ ^ 2 ≤ ‖dpaLam P (n₀ + chartT P n₀ s w) (chartT P n₀ s ξ)‖ ^ 2 := by
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  obtain ⟨a0, a1, a2⟩ := n3_chartT_apply P n₀ s ξ
  obtain ⟨-, b1, -⟩ := n3_chartT_apply P n₀ s w
  have e1 : (n₀ + chartT P n₀ s w) 1 = n₀ 1 + s / P.L2 * tProj w 1 := by
    simp [b1]
  have hΛ : ‖dpaLam P (n₀ + chartT P n₀ s w) (chartT P n₀ s ξ)‖ ^ 2 =
      (P.LT * (chartT P n₀ s ξ 0 - (n₀ + chartT P n₀ s w) 1 * chartT P n₀ s ξ 2)) ^ 2 +
      (P.L2 * chartT P n₀ s ξ 1) ^ 2 + (P.L3 * chartT P n₀ s ξ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, dpaLam_apply]
  rw [hΛ, e1, a0, a2, a1]
  rw [u1_normsqG]
  set t0 := tProj ξ 0
  set t1 := tProj ξ 1
  set t2 := tProj ξ 2
  set u1 := tProj w 1
  have hu : |u1| ≤ 1 := (u1_abs_leG _ 1).trans hw
  have hu2 : u1 ^ 2 ≤ 1 := by nlinarith [abs_nonneg u1, sq_abs u1]
  set κ := s * P.LT / (P.L2 * P.L3) with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hA : P.LT * (s / P.LT * t0 + n₀ 1 * (s / P.L3 * t2) - (n₀ 1 + s / P.L2 * u1) * (s / P.L3 * t2)) =
      s * (t0 - κ * u1 * t2) := by
    rw [hκdef]; field_simp; ring
  have hB : P.L2 * (s / P.L2 * t1) = s * t1 := by field_simp
  have hC : P.L3 * (s / P.L3 * t2) = s * t2 := by field_simp
  rw [hA, hB, hC]
  have hk2 : (κ * u1 * t2) ^ 2 ≤ 1 / 64 * t2 ^ 2 := by
    have : (κ * u1) ^ 2 ≤ 1 / 64 := by
      rw [mul_pow]
      have : κ ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith [sq_nonneg κ, sq_nonneg u1]
    nlinarith [sq_nonneg t2]
  have hq : (t0 - κ * u1 * t2) ^ 2 ≥ t0 ^ 2 / 2 - (κ * u1 * t2) ^ 2 := by
    nlinarith [sq_nonneg (t0 - 2 * (κ * u1 * t2))]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have key : (t0 - κ * u1 * t2) ^ 2 + t1 ^ 2 + t2 ^ 2 ≥ (t0 ^ 2 + t1 ^ 2 + t2 ^ 2) / 2 := by
    linarith [hq, hk2, sq_nonneg t1, sq_nonneg t2]
  calc s ^ 2 / 2 * (t0 ^ 2 + t1 ^ 2 + t2 ^ 2) = s ^ 2 * ((t0 ^ 2 + t1 ^ 2 + t2 ^ 2) / 2) := by ring
    _ ≤ s ^ 2 * ((t0 - κ * u1 * t2) ^ 2 + t1 ^ 2 + t2 ^ 2) := mul_le_mul_of_nonneg_left key hs2
    _ = _ := by ring

theorem n3_cofr_sq (I : ConstructionInput) (Λ : E7 → BulkCover I.D) (w ξ : E7) :
    ‖cofrMap I Λ w ξ‖ ^ 2 = coframeSq (Λ w) (mfderiv 𝓘₇ 𝓘₇ Λ w ξ) := by
  have hc : ∀ k, E7.coord k (cofrMap I Λ w ξ) = chartReading Λ (n3_row I k) w ![ξ] := by
    intro k
    rw [n3_cofrMap_rows, n3_mat_coord]
  rw [E7.norm_sq_eq, Fin.sum_univ_succ]
  simp only [hc]
  have h0 : chartReading Λ (n3_row I 0) w ![ξ] = Existence.atPoint (thetaCover I.D).val (Λ w) ![mfderiv 𝓘₇ 𝓘₇ Λ w ξ] := by
    have : n3_row I 0 = (thetaCover I.D).val := by simp [n3_row]
    rw [this]
    show ((thetaCover I.D).val (Λ w)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Λ w) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  have hj : ∀ i : Fin 6, chartReading Λ (n3_row I i.succ) w ![ξ] = eC i (Λ w) ![mfderiv 𝓘₇ 𝓘₇ Λ w ξ] := by
    intro i
    have : n3_row I i.succ = coframeCover I.D i := by simp [n3_row]
    rw [this]
    show (coframeCover I.D i (Λ w)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Λ w) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  rw [h0]
  simp only [hj]
  unfold coframeSq
  ring_nf

set_option maxHeartbeats 1600000 in
/-- **(E) lower bound**: `‖(s'⁻¹ cofrMap Λ w) ξ‖ ≥ ‖ξ‖/B` on the unit ball. -/
theorem n3_end_lower (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (B : ℝ) (N₀ : ℕ), 1 ≤ B ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
    (Λ : E7 → BulkCover (Is N).D),
    GHPtG (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
    (∀ w ∈ ball (0 : E7) 1, ghChartW (Is N).P n₀ north x₀ ψ₀ s' w ∈ tubeDom (Is N).P) →
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) →
    (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is N).N.lift Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)) →
    ∀ w ∈ ball (0 : E7) 1, ∀ ξ : E7, B⁻¹ * ‖ξ‖ ≤ ‖(s'⁻¹ • cofrMap (Is N) Λ w) ξ‖ := by
  obtain ⟨C, N₁, hC1, hband⟩ := n3_end_band hI hF Yc hY
  obtain ⟨m, hm0, hm⟩ := end_metric_lowerG Yc.ah
  set c : ℝ := min (1 / 2) (m / 64) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 / 2 := min_le_left _ _
  have hc2 : c ≤ m / 64 := min_le_right _ _
  refine ⟨max 1 (C / c), N₁, le_max_left _ _, fun N hN Fm n₀ north x₀ ψ₀ s' Λ hG htube hΛ hΛl w hw ξ => ?_⟩
  have hAH : (Is N).AH = Yc.ah := hY N
  have hs : 0 < s' := hG.1
  have hss : s' ≤ (Is N).P.gs * ‖x₀‖ := hG.2.2.1
  have hhi : (Is N).P.gs * ‖x₀‖ ≤ 2 * Scales.rc (Is N).P := hG.2.2.2.1
  have hrc2 : 2 * Scales.rc (Is N).P = (Is N).P.LT / 4 := by unfold Scales.rc; ring
  have hLT := (Is N).P.LT_pos
  have hgs := (Is N).P.gs_pos
  have hL2 := (Is N).P.L2_pos
  have hL3 := (Is N).P.L3_pos
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hwP : ‖wProj w‖ ≤ 1 := (prc_wProj_norm_le w).trans hw1.le
  -- tube data
  have ht := htube w hw
  have hb := ghF_sqNorm_boundsG (Is N).P (Is N).AH north x₀ ψ₀ s' _ hG hwP
  have hR := (Is N).AH.two_lt_R₁
  have hx1 := hG.2.1
  have hz35 : 35 * Yc.ah.R₁ / 32 ≤ sqNorm (ghF (Is N).P north x₀ ψ₀ s' (wProj w)) := by
    rw [← hAH]; have := hb.1; nlinarith
  have hgz : (Is N).P.gs * sqNorm (ghF (Is N).P north x₀ ψ₀ s' (wProj w)) < 2 * Scales.rc (Is N).P := by
    rw [hrc2, ← hI.r1_eq N]; exact ht.2
  -- step A, B, C
  have hA := n3_cofr_sq (Is N) Λ w ξ
  have hΛv : mfderiv 𝓘₇ 𝓘₇ Λ w ξ = mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ ((Is N).N.lift Fm) (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)
      (fderiv ℝ (ghChartW (Is N).P n₀ north x₀ ψ₀ s') w ξ) :=
    n3_mfderiv_lift_local (Is N) Fm _ (n3_ghChartW_contDiffAt (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' _ hG hw) ht Λ
      ((hΛ w hw).contMDiffAt (isOpen_ball.mem_nhds hw))
      (by filter_upwards [isOpen_ball.mem_nhds hw] with u hu using hΛl u hu) ξ
  have hD := aek_fderiv_ghChartW (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' _ hG hw
  have hBr := bridge (Is N) Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w) ht (Λ w) (hΛl w hw)
    (fderiv ℝ (ghChartW (Is N).P n₀ north x₀ ψ₀ s') w ξ)
  rw [hD] at hBr
  rw [hΛv, hD] at hA
  rw [hBr] at hA
  have hbd := hband N hN Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).1 (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).2
    hz35 hgz (chartT (Is N).P n₀ s' ξ) (EGM9.Gm (Is N).P north x₀ ψ₀ s' w ξ)
  dsimp only at hbd
  simp only [ContinuousLinearMap.prod_apply] at hA
  -- lower bound of `Q₂`
  have hL2g := (Is N).P.L2_ge
  have hL3g := (Is N).P.L3_ge
  have h16 : 16 * (Is N).P.LT ^ 2 ≤ (Is N).P.L2 * (Is N).P.L3 := by nlinarith
  have hsLT : s' ≤ (Is N).P.LT / 4 := by linarith
  have hκ : s' * (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hE := n3_E7_split ξ
  have hEw := n3_E7_split w
  have hwT : ‖tProj w‖ ≤ 1 := by
    have : ‖tProj w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖wProj w‖, norm_nonneg w]
    nlinarith [norm_nonneg (tProj w)]
  have hdp := n3_dpaLam_lower (Is N).P n₀ hs hκ hwT ξ
  have hG' : GHPtG (Is N).P Yc.ah north x₀ s' (2 * Scales.rc (Is N).P) := hAH ▸ hG
  have hmm := hm (Is N).P north x₀ ψ₀ s' _ hG' w hw (wProj ξ)
  have hfe := fEnd_mfderivG (Is N).P Yc.ah north x₀ ψ₀ s' _ hG' hw
  have hnorm : ‖(mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (fEndG (Is N).P Yc.ah north x₀ ψ₀ s') (wProj w)) (wProj ξ)‖ ^ 2 =
      ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric Yc.ah.endMap (ghF (Is N).P north x₀ ψ₀ s' (wProj w)) a' b *
        AHEndAux.ucoord a' (fderiv ℝ (ghF (Is N).P north x₀ ψ₀ s') (wProj w) (wProj ξ)) *
        AHEndAux.ucoord b (fderiv ℝ (ghF (Is N).P north x₀ ψ₀ s') (wProj w) (wProj ξ)) := by
    rw [hfe]
    exact endMap_norm_sq Yc.ah _ _
  have hκg : ghκ (Is N).P s' = s' / (8 * (Is N).P.gs) := rfl
  have hQ2 : c * (s' ^ 2 * ‖ξ‖ ^ 2) ≤ ‖(dpaLam (Is N).P (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).1) ((chartT (Is N).P n₀ s') ξ)‖ ^ 2 +
      (Is N).P.gs ^ 2 * ∑ a', ∑ b, pullMetric Yc.ah.endMap (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).2 a' b *
        AHEndAux.ucoord a' (EGM9.Gm (Is N).P north x₀ ψ₀ s' w ξ) * AHEndAux.ucoord b (EGM9.Gm (Is N).P north x₀ ψ₀ s' w ξ) := by
    have e1 : (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).1 = n₀ + chartT (Is N).P n₀ s' w := rfl
    rw [e1]
    have e2 : (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w).2 = ghF (Is N).P north x₀ ψ₀ s' (wProj w) := rfl
    rw [e2]
    have e3 : EGM9.Gm (Is N).P north x₀ ψ₀ s' w ξ = fderiv ℝ (ghF (Is N).P north x₀ ψ₀ s') (wProj w) (wProj ξ) := rfl
    rw [e3, ← hnorm]
    have hmg : (Is N).P.gs ^ 2 * (m * ghκ (Is N).P s' ^ 2 * ‖wProj ξ‖ ^ 2) = m / 64 * s' ^ 2 * ‖wProj ξ‖ ^ 2 := by
      rw [hκg]; field_simp; ring
    have h1 : (Is N).P.gs ^ 2 * (m * ghκ (Is N).P s' ^ 2 * ‖wProj ξ‖ ^ 2) ≤ (Is N).P.gs ^ 2 * ‖(mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (fEndG (Is N).P Yc.ah north x₀ ψ₀ s') (wProj w)) (wProj ξ)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmm (by positivity)
    rw [hmg] at h1
    have h2 : c * (s' ^ 2 * ‖tProj ξ‖ ^ 2) ≤ s' ^ 2 / 2 * ‖tProj ξ‖ ^ 2 := by
      have : 0 ≤ s' ^ 2 * ‖tProj ξ‖ ^ 2 := by positivity
      nlinarith
    have h3 : c * (s' ^ 2 * ‖wProj ξ‖ ^ 2) ≤ m / 64 * s' ^ 2 * ‖wProj ξ‖ ^ 2 := by
      have : 0 ≤ s' ^ 2 * ‖wProj ξ‖ ^ 2 := by positivity
      nlinarith
    have : c * (s' ^ 2 * ‖ξ‖ ^ 2) = c * (s' ^ 2 * ‖tProj ξ‖ ^ 2) + c * (s' ^ 2 * ‖wProj ξ‖ ^ 2) := by
      rw [hE]; ring
    linarith
  -- conclusion
  have hfin : c * (s' ^ 2 * ‖ξ‖ ^ 2) ≤ C * ‖(cofrMap (Is N) Λ w) ξ‖ ^ 2 := by
    rw [hA]; linarith
  have hCpos : 0 < C := by linarith
  set B : ℝ := max 1 (C / c) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBC : C / c ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  have hy : (s'⁻¹ • cofrMap (Is N) Λ w) ξ = s'⁻¹ • (cofrMap (Is N) Λ w) ξ := rfl
  rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
  set y := ‖(cofrMap (Is N) Λ w) ξ‖ with hydef
  have hy0 : 0 ≤ y := norm_nonneg _
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
  have h1 : c * ‖ξ‖ ^ 2 ≤ C * (s'⁻¹ * y) ^ 2 := by
    have : (s'⁻¹ * y) ^ 2 = s'⁻¹ ^ 2 * y ^ 2 := by ring
    rw [this]
    have hs2 : 0 < s' ^ 2 := by positivity
    have : c * ‖ξ‖ ^ 2 = s'⁻¹ ^ 2 * (c * (s' ^ 2 * ‖ξ‖ ^ 2)) := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hfin (show 0 ≤ s'⁻¹ ^ 2 by positivity)
    linarith
  have hcB : C ≤ c * B := by
    rw [div_le_iff₀ hc0] at hBC; linarith
  have hBB : B⁻¹ ^ 2 ≤ B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    nlinarith [inv_pos.2 hB0]
  have hxx : B⁻¹ * C ≤ c := by
    rw [inv_mul_le_iff₀ hB0]; linarith
  have : (B⁻¹ * ‖ξ‖) ^ 2 = B⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by ring
  rw [this]
  have h2 : B⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤ B⁻¹ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hBB (by positivity)
  have h3 : B⁻¹ * (c * ‖ξ‖ ^ 2) ≤ B⁻¹ * (C * (s'⁻¹ * y) ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hB0.le)
  have h4 : B⁻¹ * ‖ξ‖ ^ 2 ≤ (s'⁻¹ * y) ^ 2 := by
    have hsq : 0 ≤ (s'⁻¹ * y) ^ 2 := by positivity
    have hcc : c * (B⁻¹ * ‖ξ‖ ^ 2) ≤ c * (s'⁻¹ * y) ^ 2 := by
      have e : B⁻¹ * (C * (s'⁻¹ * y) ^ 2) = (B⁻¹ * C) * (s'⁻¹ * y) ^ 2 := by ring
      have h5 : (B⁻¹ * C) * (s'⁻¹ * y) ^ 2 ≤ c * (s'⁻¹ * y) ^ 2 := mul_le_mul_of_nonneg_right hxx hsq
      nlinarith
    exact le_of_mul_le_mul_left hcc hc0
  linarith

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
