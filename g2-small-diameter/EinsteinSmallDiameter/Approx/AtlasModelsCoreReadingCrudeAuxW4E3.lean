import EinsteinSmallDiameter.Approx.AtlasEndRawAux3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E2

/-!
# AtlasModelsCoreReadingCrudeAuxW4E3: copy of the `GHPtG`-dependent part of `AtlasEndRawAux3` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal

open Filter Metric Bundle

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem fEnd_smoothW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fEndG P AH north x₀ ψ₀ s) (wProj p) := by
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  have hF : ContMDiffAt 𝓘₄ 𝓘(ℝ, C2) ∞ (ghF P north x₀ ψ₀ s) (wProj p) :=
    (u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s _ h _ hw).contMDiffAt
  exact (endMap_contMDiffAt' AH (u1_end_R1W4 P AH north x₀ ψ₀ s _ h p hp)).comp (wProj p) hF


theorem fEnd_mfderivW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s (wProj p))).comp
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p)) := by
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  have hF : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) (wProj p) := u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s _ h _ hw
  have hFm : MDifferentiableAt 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) (wProj p) :=
    (hF.contMDiffAt).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s (wProj p)) :=
    (endMap_contMDiffAt' AH (u1_end_R1W4 P AH north x₀ ψ₀ s _ h p hp)).mdifferentiableAt (by simp)
  have := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) (wProj p) hE hFm
  rw [mfderiv_eq_fderiv] at this
  exact this


theorem reading_YFX_endW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) {p : E7}
    (hp : p ∈ ball (0 : E7) 1) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (YFX AH om) p =
      (ghκ P s) ^ k • YendG P AH north x₀ ψ₀ s om p := by
  have hκ := (ghκ_posG P h.1).ne'
  rw [endChartU_eqG, pr2_reading_YFX AH n₀ (chartT P n₀ s) _ p (fEnd_smoothW4 P AH north x₀ ψ₀ s hi h hp) om]
  unfold YendG
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hκ, one_pow, one_smul]


theorem reading_lam_endW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) (j : Fin 3) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (LamX P AH j) p =
      s • lamS (s * P.LT / (P.L2 * P.L3)) j p := by
  rw [endChartU_eqG, pr2_reading_LamX P AH n₀ (chartT P n₀ s) _ p (fEnd_smoothW4 P AH north x₀ ψ₀ s hi h hp) j]
  exact reading_lam_cpt P n₀ s p j


theorem reading_phiProdX_endW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ) (h : GHPtW4 P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) p =
      PhiS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun j q ↦ YendG P AH north x₀ ψ₀ s (AH.W j).val q) p := by
  have hs := h.1
  have hL := fun j ↦ reading_lam_endW4 P AH n₀ north x₀ ψ₀ s hi h hp j
  have hW : ∀ j : Fin 3, chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (WcX P AH j) p =
      (P.gs ^ 2 * ghκ P s ^ 2) • YendG P AH north x₀ ψ₀ s (AH.W j).val p := fun j ↦ by
    unfold WcX
    rw [chartReading_smul, reading_YFX_endW4 P AH n₀ north x₀ ψ₀ s hi h _ hp, smul_smul]
  set κ := ghκ P s with hκdef
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set T1 : Alt 3 := ContinuousAlternatingMap.wedge (lamS c 0 p)
    (ContinuousAlternatingMap.wedge (lamS c 1 p) (lamS c 2 p)) with hT1
  set T2 : Alt 3 := (ContinuousAlternatingMap.wedge (lamS c 0 p) (YendG P AH north x₀ ψ₀ s (AH.W 0).val p) +
    ContinuousAlternatingMap.wedge (lamS c 1 p) (YendG P AH north x₀ ψ₀ s (AH.W 1).val p)) +
    ContinuousAlternatingMap.wedge (lamS c 2 p) (YendG P AH north x₀ ψ₀ s (AH.W 2).val p) with hT2
  have hsum : chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) p =
      s ^ 3 • T1 + (s * (P.gs ^ 2 * κ ^ 2)) • T2 := by
    unfold phiProdX
    simp only [chartReading_add, chartReading_wedge, hL, hW]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hT1, hT2]
    module
  have e1 : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  have e2 : s⁻¹ ^ 3 * (s * (P.gs ^ 2 * κ ^ 2)) = (1 / 8 : ℝ) ^ 2 := by
    have : P.gs ^ 2 * κ ^ 2 = (1 / 8 : ℝ) ^ 2 * s ^ 2 := by rw [← mul_pow, hκdef, ghκ_rhoG, mul_pow]
    rw [this]; field_simp
  rw [hsum, smul_add, smul_smul, smul_smul, e1, e2, one_smul]
  simp only [PhiS, A0, A1, W23, hT1, hT2, lamS, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left]


/-- Positivity and metric clause of `RefPhi` for the end chart, given the lower bound `‖D fEndG u‖² ≥ m κ² ‖u‖²`
on the unit ball (`κ = ghκ`; then `g_s² mg/s² = m/64`). -/
theorem end_refPhi_coreW4 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {c0 m : ℝ} (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hm : 0 < m)
    (hmY : ∀ p ∈ ball (0 : E7) 1, ∀ u : E4,
      m * ghκ P s ^ 2 * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p)) u‖ ^ 2) :
    ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y) ∧
      ∀ v : E7, min (1 / (2 + c0 ^ 2)) (m / 64) * ‖v‖ ^ 2 ≤
        ‖frame (s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y) v‖ ^ 2 := by
  intro y hy
  have hs := h.1
  have hκ := ghκ_posG P hs
  have hmg : 0 < m * ghκ P s ^ 2 := by positivity
  have hμ : P.gs ^ 2 * (m * ghκ P s ^ 2) / s ^ 2 = m / 64 := by
    have : P.gs ^ 2 * ghκ P s ^ 2 = (1 / 8) ^ 2 * s ^ 2 := by rw [← mul_pow, ghκ_rhoG, mul_pow]
    calc P.gs ^ 2 * (m * ghκ P s ^ 2) / s ^ 2 = m * (P.gs ^ 2 * ghκ P s ^ 2) / s ^ 2 := by ring
      _ = m / 64 := by rw [this]; field_simp; norm_num
  have hμpos : 0 < min (1 / (2 + c0 ^ 2)) (m / 64) := lt_min (by positivity) (by positivity)
  rw [reading_pullAlt, ← pullAlt_smul' (k := 3)]
  refine pos_metric_of_lower hμpos (fun v ↦ ?_)
  have := raw_lowerG P AH n₀ (fEndG P AH north x₀ ψ₀ s) hs hc hmg hy
    (fEnd_smoothW4 P AH north x₀ ψ₀ s hi h hy) (hmY y hy) v
  rw [hμ] at this
  exact this


end Phi1RR2

end Approx

end EinsteinSmallDiameter
