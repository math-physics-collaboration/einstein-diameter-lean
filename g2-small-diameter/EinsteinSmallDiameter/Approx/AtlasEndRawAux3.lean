import EinsteinSmallDiameter.Approx.Phi1RefReadingAux13
import EinsteinSmallDiameter.Approx.AtlasEndRawAux2

/-!
# Phi1RefReadingEnd1: the END readings, algebra
Reading of `YFX om` and of `φ_prod` in the unwrapped end chart `endChartU = rawChart n₀ (chartT n₀ s) fEndG`,
`fEndG = endMap ∘ ghF`; the abstract lower bound `raw_lowerG` (any `rawChart`), and the positivity/metric clause
`end_refPhi_coreG` given a lower bound `‖D fEndG u‖² ≥ m κ² ‖u‖²` for the `Y`-part.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the `Y`-part `endMap ∘ ghF` of the unwrapped end chart. -/
noncomputable def fEndG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) : E4 → AH.Y :=
  fun w ↦ AH.endMap (ghF P north x₀ ψ₀ s w)

theorem endChartU_eqG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) :
    endChartU P AH n₀ north x₀ ψ₀ s = rawChart AH n₀ (chartT P n₀ s) (fEndG P AH north x₀ ψ₀ s) := rfl

theorem ghκ_posG (P : Params) {s : ℝ} (hs : 0 < s) : 0 < ghκ P s := by
  have := P.gs_pos; unfold ghκ; positivity

theorem ghκ_rhoG (P : Params) (s : ℝ) : P.gs * ghκ P s = (1 / 8) * s := by
  have := P.gs_pos.ne'
  unfold ghκ; field_simp

theorem fEnd_smoothG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fEndG P AH north x₀ ψ₀ s) (wProj p) := by
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  have hF : ContMDiffAt 𝓘₄ 𝓘(ℝ, C2) ∞ (ghF P north x₀ ψ₀ s) (wProj p) :=
    (u1_contDiffAt_ghFG P AH north x₀ ψ₀ s _ h _ hw).contMDiffAt
  exact (endMap_contMDiffAt' AH (u1_end_R1G P AH north x₀ ψ₀ s _ h p hp)).comp (wProj p) hF

theorem fEnd_mfderivG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s (wProj p))).comp
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p)) := by
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  have hF : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) (wProj p) := u1_contDiffAt_ghFG P AH north x₀ ψ₀ s _ h _ hw
  have hFm : MDifferentiableAt 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) (wProj p) :=
    (hF.contMDiffAt).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s (wProj p)) :=
    (endMap_contMDiffAt' AH (u1_end_R1G P AH north x₀ ψ₀ s _ h p hp)).mdifferentiableAt (by simp)
  have := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) (wProj p) hE hFm
  rw [mfderiv_eq_fderiv] at this
  exact this

/-- the form `om` of `Y`, read in the end chart and divided by `κᵏ`: `κ⁻ᵏ (ghF^*(endMap^* om))(wProj q) ∘ wProj`. -/
noncomputable def YendG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ}
    (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (q : E7) : Alt k :=
  (ghκ P s)⁻¹ ^ k • (om (fEndG P AH north x₀ ψ₀ s (wProj q))).compContinuousLinearMap
    ((mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj q)).comp (wProj : E7 →L[ℝ] E4))

theorem reading_YFX_endG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) {p : E7}
    (hp : p ∈ ball (0 : E7) 1) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (YFX AH om) p =
      (ghκ P s) ^ k • YendG P AH north x₀ ψ₀ s om p := by
  have hκ := (ghκ_posG P h.1).ne'
  rw [endChartU_eqG, pr2_reading_YFX AH n₀ (chartT P n₀ s) _ p (fEnd_smoothG P AH north x₀ ψ₀ s hi h hp) om]
  unfold YendG
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hκ, one_pow, one_smul]

theorem reading_lam_endG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) (j : Fin 3) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (LamX P AH j) p =
      s • lamS (s * P.LT / (P.L2 * P.L3)) j p := by
  rw [endChartU_eqG, pr2_reading_LamX P AH n₀ (chartT P n₀ s) _ p (fEnd_smoothG P AH north x₀ ψ₀ s hi h hp) j]
  exact reading_lam_cpt P n₀ s p j

theorem reading_phiProdX_endG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ) (h : GHPtG P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) p =
      PhiS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun j q ↦ YendG P AH north x₀ ψ₀ s (AH.W j).val q) p := by
  have hs := h.1
  have hL := fun j ↦ reading_lam_endG P AH n₀ north x₀ ψ₀ s hi h hp j
  have hW : ∀ j : Fin 3, chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (WcX P AH j) p =
      (P.gs ^ 2 * ghκ P s ^ 2) • YendG P AH north x₀ ψ₀ s (AH.W j).val p := fun j ↦ by
    unfold WcX
    rw [chartReading_smul, reading_YFX_endG P AH n₀ north x₀ ψ₀ s hi h _ hp, smul_smul]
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

/-- Lower bound of the scaled frame for an ARBITRARY `rawChart`: if `‖D f u‖² ≥ mg ‖u‖²` then the metric of the
scaled reading is `≥ min (1/(2+c0²)) (g_s² mg / s²)`. (`cpt_lower` is the case of `f = χ_i(a + κ ·)`.) -/
theorem raw_lowerG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (f : E4 → AH.Y) {s c0 mg : ℝ}
    (hs : 0 < s) (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hmg : 0 < mg)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p))
    (hmY : ∀ u : E4, mg * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ f (wProj p)) u‖ ^ 2) (w : E7) :
    min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) * ‖w‖ ^ 2 ≤
      ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (rawChart AH n₀ (chartT P n₀ s) f p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (rawChart AH n₀ (chartT P n₀ s) f p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (rawChart AH n₀ (chartT P n₀ s) f) p)))) w‖ ^ 2 := by
  have hD : mfderiv 𝓘₇ 𝓘₇ (rawChart AH n₀ (chartT P n₀ s) f) p w =
      e37 (chartT P n₀ s w, (mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w)) :=
    rawChart_mfderiv AH _ _ _ p w hf
  set c := s * P.LT / (P.L2 * P.L3) with hcdef
  set Ch := rawChart AH n₀ (chartT P n₀ s) f with hCh
  set x : E3 := dpaLam P (Ch p).1 (chartT P n₀ s w) with hx
  set y' : TangentSpace 𝓘₄ (Ch p).2 := P.gs • (mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w) with hy'
  have hvec : ((adaptedMap (AHEndFacts.coreYOfEnd AH) (Ch p) : E7 →L[ℝ] E7).comp
      ((dpaMX P (Ch p).1 : E7 →L[ℝ] E7).comp (mfderiv 𝓘₇ 𝓘₇ Ch p))) w =
      adaptedMap (AHEndFacts.coreYOfEnd AH) (Ch p) (e37 (x, y')) := by
    show adaptedMap (AHEndFacts.coreYOfEnd AH) (Ch p) (dpaMX P (Ch p).1 (mfderiv 𝓘₇ 𝓘₇ Ch p w)) = _
    rw [hD, dpaMX_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hN := adapted_norm_sq (AHEndFacts.coreYOfEnd AH) (Ch p) x y'
  have hxj : ∀ j : Fin 3, x j = s * lamS c j p ![w] := fun j ↦ by
    have h := congrArg (fun F : Alt 1 ↦ F ![w]) (reading_lam_cpt P n₀ s p j)
    have e : (fun i : Fin 1 ↦ chartT P n₀ s (![w] i)) = ![chartT P n₀ s w] := by
      funext i; fin_cases i; rfl
    have h2 : ((lamN P j (n₀ + chartT P n₀ s p)).compContinuousLinearMap (chartT P n₀ s)) ![w] = x j :=
      (congrArg (fun f : Fin 1 → E3 ↦ (lamN P j (n₀ + chartT P n₀ s p)) f) e).trans
        (dpa_lamN_apply P (n₀ + chartT P n₀ s p) (chartT P n₀ s w) j)
    have h3 : (s • lamS c j p) ![w] = s * lamS c j p ![w] := rfl
    exact h2.symm.trans (h.trans h3)
  obtain ⟨l0, l1, l2⟩ := lamS_apply c p ![w]
  set X1 := E7.coord 1 w with hX1
  set X2 := E7.coord 2 w with hX2
  set X3 := E7.coord 3 w with hX3
  set kk := c * E7.coord 2 p with hkk
  have hx2 : ‖x‖ ^ 2 = s ^ 2 * ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hxj 0, hxj 1, hxj 2]
    have := l0; have := l1; have := l2
    simp only [Matrix.cons_val_zero] at *
    show (s * lamS c 0 p ![w]) ^ 2 + (s * lamS c 1 p ![w]) ^ 2 + (s * lamS c 2 p ![w]) ^ 2 = _
    rw [l0, l1, l2]
    ring
  have hy2 : P.gs ^ 2 * mg * ‖wProj w‖ ^ 2 ≤ ‖y'‖ ^ 2 := by
    have h1 := hmY (wProj w)
    have h2 : ‖y'‖ ^ 2 = P.gs ^ 2 * ‖(mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w)‖ ^ 2 := by
      have := norm_smul P.gs ((mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w))
      rw [Real.norm_eq_abs, abs_of_pos P.gs_pos] at this
      show (‖P.gs • (mfderiv 𝓘₄ 𝓘₄ f (wProj p)) (wProj w)‖) ^ 2 = _
      rw [this, mul_pow]
    rw [h2]
    calc P.gs ^ 2 * mg * ‖wProj w‖ ^ 2 = P.gs ^ 2 * (mg * ‖wProj w‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hkabs : |kk| ≤ c0 := by
    rw [hkk, abs_mul]
    have h1 : |E7.coord 2 p| ≤ 1 := by
      have := abs_coord_le 2 p
      have hp1 : ‖p‖ < 1 := by simpa using hp
      linarith
    calc |c| * |E7.coord 2 p| ≤ |c| * 1 := by gcongr
      _ ≤ c0 := by rw [mul_one]; exact hc
  have hlow : (1 / (2 + c0 ^ 2)) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) ≤
      (X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2 := by
    have hk2 : kk ^ 2 ≤ c0 ^ 2 := by
      have := sq_le_sq' (abs_le.1 hkabs).1 (abs_le.1 hkabs).2
      exact this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hk3 : 0 ≤ c0 ^ 2 - kk ^ 2 := sub_nonneg.2 hk2
    nlinarith [sq_nonneg (kk * (X1 + (-kk) * X3) - X3), sq_nonneg X2, sq_nonneg X3, sq_nonneg (X1 + (-kk) * X3),
      mul_nonneg hk3 (sq_nonneg X3), mul_nonneg hk3 (sq_nonneg (X1 + (-kk) * X3)), mul_nonneg hk3 (sq_nonneg X2)]
  have hsplit := norm_sq_E7_split w
  have key : ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (Ch p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (Ch p).1 : E7 →L[ℝ] E7).comp (mfderiv 𝓘₇ 𝓘₇ Ch p)))) w‖ ^ 2 =
      s⁻¹ ^ 2 * (‖x‖ ^ 2 + ‖y'‖ ^ 2) := by
    show ‖s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (Ch p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (Ch p).1 : E7 →L[ℝ] E7).comp (mfderiv 𝓘₇ 𝓘₇ Ch p)) w)‖ ^ 2 = _
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), hN]
    rfl
  rw [key, hx2]
  have hs2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp
  have hmu1 : min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) ≤ 1 / (2 + c0 ^ 2) := min_le_left _ _
  have hmu2 : min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) ≤ P.gs ^ 2 * mg / s ^ 2 := min_le_right _ _
  have hX : 0 ≤ X1 ^ 2 + X2 ^ 2 + X3 ^ 2 := by positivity
  have hW : 0 ≤ ‖wProj w‖ ^ 2 := by positivity
  have hs2pos : 0 < s⁻¹ ^ 2 := by positivity
  calc min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) * ‖w‖ ^ 2
      = min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) +
        min (1 / (2 + c0 ^ 2)) (P.gs ^ 2 * mg / s ^ 2) * ‖wProj w‖ ^ 2 := by rw [hsplit]; ring
    _ ≤ (1 / (2 + c0 ^ 2)) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + (P.gs ^ 2 * mg / s ^ 2) * ‖wProj w‖ ^ 2 := by
        gcongr
    _ ≤ ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2) + (P.gs ^ 2 * mg / s ^ 2) * ‖wProj w‖ ^ 2 := by gcongr
    _ = s⁻¹ ^ 2 * (s ^ 2 * ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2)) +
        s⁻¹ ^ 2 * (P.gs ^ 2 * mg * ‖wProj w‖ ^ 2) := by
        field_simp
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy2) hs2pos.le

/-- Positivity and metric clause of `RefPhi` for the end chart, given the lower bound `‖D fEndG u‖² ≥ m κ² ‖u‖²`
on the unit ball (`κ = ghκ`; then `g_s² mg/s² = m/64`). -/
theorem end_refPhi_coreG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {c0 m : ℝ} (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hm : 0 < m)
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
    (fEnd_smoothG P AH north x₀ ψ₀ s hi h hy) (hmY y hy) v
  rw [hμ] at this
  exact this

end Phi1RR2
end Approx
end EinsteinSmallDiameter
