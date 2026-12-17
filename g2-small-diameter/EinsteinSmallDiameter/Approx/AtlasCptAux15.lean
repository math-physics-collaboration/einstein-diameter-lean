import EinsteinSmallDiameter.Approx.Phi1RefReadingCpt
import EinsteinSmallDiameter.Approx.AtlasCptAux13

/-!
# Core compact pieces: the reading of `φ_prod` in a unit chart built on an arbitrary `Y`-chart

General-chart versions of `Phi1RR2.reading_YFX_cpt` and `Phi1RR2.reading_phiProdX_cpt` (`Phi1RefReadingAux2`, `Aux8`): the chart is
`rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • id))` with `g : E4 → Y` ANY map that is smooth at the points `σ + τ wProj p`
(`p` in the unit ball), `g_s τ = s`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt15

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The pull-back of `om` by `g`, read at `σ + τ wProj p` and composed with `wProj`. -/
noncomputable def ycg (AH : AtiyahHitchinData) (g : E4 → AH.Y) (σ : E4) (τ : ℝ) {k : ℕ}
    (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (p : E7) : Alt k :=
  (acptPb AH g om (σ + τ • wProj p)).compContinuousLinearMap (wProj : E7 →L[ℝ] E4)

theorem acptPb_eq (AH : AtiyahHitchinData) (g : E4 → AH.Y) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (b : E4) :
    acptPb AH g om b = (om (g b)).compContinuousLinearMap (mfderiv 𝓘₄ 𝓘₄ g b) := by
  ext v
  show (TauCeti.mpullback 𝓘₄ 𝓘₄ g om b) (show Fin k → TangentSpace 𝓘₄ b from v) =
    (om (g b)) (fun i => mfderiv 𝓘₄ 𝓘₄ g b (v i))
  rw [TauCeti.mpullback_apply]

theorem reading_YFX_gen (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) {τ s : ℝ}
    {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) {p : E7}
    (hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p)) :
    chartReading (rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4))) (YFX AH om) p =
      τ ^ k • ycg AH g σ τ om p := by
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  have hr := pr2_reading_YFX AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) p hf om
  have hA : MDifferentiableAt 𝓘₄ 𝓘₄ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) :=
    ((contDiffAt_const.add (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).contDiff.contDiffAt).contMDiffAt :
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘₄ 𝓘₄ g (σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj p)) := by
    simpa using hg.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) (wProj p) hg' hA
  have hAd : mfderiv 𝓘₄ 𝓘₄ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) =
      (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    rw [mfderiv_eq_fderiv]; exact ((τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).hasFDerivAt.const_add σ).fderiv
  have hdf : mfderiv 𝓘₄ 𝓘₄ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) =
      (mfderiv 𝓘₄ 𝓘₄ g (σ + τ • wProj p)).comp (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    have : affF g σ (τ • ContinuousLinearMap.id ℝ E4) =
        g ∘ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) := rfl
    rw [this, hcomp, hAd]
    rfl
  rw [hr, hdf]
  have e := comp_scale_aux (om (affF g σ (τ • ContinuousLinearMap.id ℝ E4) (wProj p)))
    (mfderiv 𝓘₄ 𝓘₄ g (σ + τ • wProj p)) τ
  refine e.trans ?_
  unfold ycg
  rw [acptPb_eq]
  rfl

theorem reading_lam_gen (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) {τ s : ℝ} {p : E7}
    (hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p)) (j : Fin 3) :
    chartReading (rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4))) (LamX P AH j) p =
      s • lamS (s * P.LT / (P.L2 * P.L3)) j p := by
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  rw [pr2_reading_LamX P AH n₀ (chartT P n₀ s) _ p hf j]
  exact reading_lam_cpt P n₀ s p j

/-- **Explicit scaled reading of `φ_prod`** in the chart `rawChart n₀ (chartT s) (z ↦ g(σ + τ z))`, `g_s τ = ρ' s`. -/
theorem reading_phiProdX_gen (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) {τ s ρ' : ℝ}
    (hs : 0 < s) (hρ : P.gs * τ = ρ' * s) {p : E7}
    (hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p)) :
    s⁻¹ ^ 3 • chartReading (rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4)))
        (phiProdX P AH) p =
      PhiS (s * P.LT / (P.L2 * P.L3)) ρ' (fun j q ↦ ycg AH g σ τ (AH.W j).val q) p := by
  have hL := fun j ↦ reading_lam_gen P AH n₀ g σ hg (s := s) j
  have hW : ∀ j : Fin 3, chartReading (rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4)))
      (WcX P AH j) p = (P.gs ^ 2 * τ ^ 2) • ycg AH g σ τ (AH.W j).val p := fun j ↦ by
    unfold WcX
    rw [Phi1RR2.chartReading_smul, reading_YFX_gen P AH n₀ g σ _ hg, smul_smul]
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set T1 : Alt 3 := ContinuousAlternatingMap.wedge (lamS c 0 p)
    (ContinuousAlternatingMap.wedge (lamS c 1 p) (lamS c 2 p)) with hT1
  set T2 : Alt 3 := (ContinuousAlternatingMap.wedge (lamS c 0 p) (ycg AH g σ τ (AH.W 0).val p) +
    ContinuousAlternatingMap.wedge (lamS c 1 p) (ycg AH g σ τ (AH.W 1).val p)) +
    ContinuousAlternatingMap.wedge (lamS c 2 p) (ycg AH g σ τ (AH.W 2).val p) with hT2
  have hsum : chartReading (rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4)))
      (phiProdX P AH) p = s ^ 3 • T1 + (s * (P.gs ^ 2 * τ ^ 2)) • T2 := by
    unfold phiProdX
    simp only [Phi1RR2.chartReading_add, Phi1RR2.chartReading_wedge, hL, hW]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hT1, hT2]
    module
  have e1 : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  have e2 : s⁻¹ ^ 3 * (s * (P.gs ^ 2 * τ ^ 2)) = ρ' ^ 2 := by
    have : P.gs ^ 2 * τ ^ 2 = ρ' ^ 2 * s ^ 2 := by rw [← mul_pow, hρ, mul_pow]
    rw [this]; field_simp
  rw [hsum, smul_add, smul_smul, smul_smul, e1, e2, one_smul]
  simp only [PhiS, Phi1RR2.A0, Phi1RR2.A1, W23, hT1, hT2, lamS, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left]

/-- The chart `v ↦ (nMul n₀ (s Λ⁻¹ tProj v), g(σ + τ wProj v))`. -/
noncomputable def gChart (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) (τ s : ℝ) :
    E7 → E3 × AH.Y :=
  rawChart AH n₀ (chartT P n₀ s) (affF g σ (τ • ContinuousLinearMap.id ℝ E4))

theorem mfderiv_affF_gen {AH : AtiyahHitchinData} (g : E4 → AH.Y) (σ : E4) (τ : ℝ) {p : E7}
    (hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p)) :
    ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) ∧
    mfderiv 𝓘₄ 𝓘₄ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) =
      (mfderiv 𝓘₄ 𝓘₄ g (σ + τ • wProj p)).comp (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF g σ (τ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  refine ⟨hf, ?_⟩
  have hA : MDifferentiableAt 𝓘₄ 𝓘₄ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) :=
    ((contDiffAt_const.add (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).contDiff.contDiffAt).contMDiffAt :
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘₄ 𝓘₄ g (σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj p)) := by
    simpa using hg.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) (wProj p) hg' hA
  have hAd : mfderiv 𝓘₄ 𝓘₄ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) =
      (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    rw [mfderiv_eq_fderiv]; exact ((τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).hasFDerivAt.const_add σ).fderiv
  have : affF g σ (τ • ContinuousLinearMap.id ℝ E4) =
      g ∘ (fun w : E4 ↦ σ + (τ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) := rfl
  rw [this, hcomp, hAd]
  rfl

/-- **Metric lower bound** of the reading of `φ_prod` in `gChart` (general-chart version of `Phi1RR2.cpt_lower`). -/
theorem lower_gen (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) {τ s ρ' c0 m : ℝ}
    (hs : 0 < s) (hρ : P.gs * τ = ρ' * s) (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hm : 0 < m)
    (hg : ∀ p ∈ ball (0 : E7) 1, ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p))
    (hτ : 0 < τ)
    (hmY : ∀ p ∈ ball (0 : E7) 1, ∀ u : E4, m * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ g (σ + τ • wProj p)) u‖ ^ 2)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) (w : E7) :
    min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖w‖ ^ 2 ≤
      ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p)))) w‖ ^ 2 := by
  obtain ⟨hf, hdf⟩ := mfderiv_affF_gen g σ τ (hg p hp)
  have hD : mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p w =
      e37 (chartT P n₀ s w, (mfderiv 𝓘₄ 𝓘₄ (g) (σ + τ • wProj p)) (τ • wProj w)) := by
    show mfderiv 𝓘₇ 𝓘₇ (rawChart AH n₀ (chartT P n₀ s) _) p w = _
    rw [rawChart_mfderiv AH _ _ _ p w hf, hdf]
    rfl
  set c := s * P.LT / (P.L2 * P.L3) with hcdef
  set b := σ + τ • wProj p with hb
  set x : E3 := dpaLam P (gChart P AH n₀ g σ τ s p).1 (chartT P n₀ s w) with hx
  set y' : TangentSpace 𝓘₄ (gChart P AH n₀ g σ τ s p).2 :=
    P.gs • (mfderiv 𝓘₄ 𝓘₄ (g) b) (τ • wProj w) with hy'
  have hvec : ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) : E7 →L[ℝ] E7).comp
      ((dpaMX P (gChart P AH n₀ g σ τ s p).1 : E7 →L[ℝ] E7).comp
        (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p))) w =
      adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) (e37 (x, y')) := by
    show adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p)
      (dpaMX P (gChart P AH n₀ g σ τ s p).1 (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p w)) = _
    rw [hD, dpaMX_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hN := adapted_norm_sq (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) x y'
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
  have hy2 : ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2 ≤ ‖y'‖ ^ 2 := by
    have h1 := hmY p hp (τ • wProj w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, mul_pow] at h1
    have e : P.gs ^ 2 * τ ^ 2 = ρ' ^ 2 * s ^ 2 := by rw [← mul_pow, hρ, mul_pow]
    have h2 : ‖y'‖ ^ 2 = P.gs ^ 2 * ‖(mfderiv 𝓘₄ 𝓘₄ (g) b) (τ • wProj w)‖ ^ 2 := by
      have := norm_smul P.gs ((mfderiv 𝓘₄ 𝓘₄ (g) b) (τ • wProj w))
      rw [Real.norm_eq_abs, abs_of_pos P.gs_pos] at this
      show (‖P.gs • (mfderiv 𝓘₄ 𝓘₄ (g) b) (τ • wProj w)‖) ^ 2 = _
      rw [this, mul_pow]
    rw [h2]
    calc ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2 = P.gs ^ 2 * (m * (τ ^ 2 * ‖wProj w‖ ^ 2)) := by
          rw [← e]; ring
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
  have key : ‖(s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p)))) w‖ ^ 2 =
      s⁻¹ ^ 2 * (‖x‖ ^ 2 + ‖y'‖ ^ 2) := by
    show ‖s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s p).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) p)) w)‖ ^ 2 = _
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), hN]
    rfl
  rw [key, hx2]
  have hs2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp
  have hmu1 : min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) ≤ 1 / (2 + c0 ^ 2) := min_le_left _ _
  have hmu2 : min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) ≤ ρ' ^ 2 * m := min_le_right _ _
  have hX : 0 ≤ X1 ^ 2 + X2 ^ 2 + X3 ^ 2 := by positivity
  have hW : 0 ≤ ‖wProj w‖ ^ 2 := by positivity
  have hs2pos : 0 < s⁻¹ ^ 2 := by positivity
  calc min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖w‖ ^ 2
      = min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) +
        min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by rw [hsplit]; ring
    _ ≤ (1 / (2 + c0 ^ 2)) * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by
        gcongr
    _ ≤ ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2) + (ρ' ^ 2 * m) * ‖wProj w‖ ^ 2 := by gcongr
    _ = s⁻¹ ^ 2 * (s ^ 2 * ((X1 + (-kk) * X3) ^ 2 + X2 ^ 2 + X3 ^ 2)) + s⁻¹ ^ 2 * (ρ' ^ 2 * s ^ 2 * m * ‖wProj w‖ ^ 2) := by
        field_simp
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy2) hs2pos.le

/-! ### Jets of the `Y`-coefficients -/

/-- `JB.comp` with hypothesis on the derivatives of orders `1..n` of the inner map only. -/
theorem jbComp' {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {s : Set D} {t : Set V}
    (hs : IsOpen s) (ht : IsOpen t) {g : V → W} {f : D → V} {d C : ℝ} (hg : ContDiffOn ℝ n g t)
    (hf : ContDiffOn ℝ n f s) (hfj : ∀ x ∈ s, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ d)
    (hmaps : Set.MapsTo f s t) (hC0 : 0 ≤ C) (hC : ∀ x ∈ s, ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) :
    JB n s (fun x ↦ g (f x)) (n.factorial * C * (max d 1) ^ n) := by
  refine ⟨hg.comp hf hmaps, fun i hi x hx ↦ ?_⟩
  have hD1 : 1 ≤ max d 1 := le_max_right _ _
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i) (N := n) hg hf
    (by exact_mod_cast hi) ht.uniqueDiffOn hs.uniqueDiffOn hmaps hx (C := C) (D := max d 1)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ ht (hmaps hx)]
      exact hC x hx j (hj.trans hi))
    (fun j hj1 hjn ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ hs hx]
      exact (hfj x hx j hj1 (hjn.trans hi)).trans ((le_max_left _ _).trans
        (le_self_pow₀ hD1 (by omega))))
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  refine h.trans ?_
  have h1 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have h2 : (max d 1) ^ i ≤ (max d 1) ^ n := pow_le_pow_right₀ hD1 hi
  calc (i.factorial : ℝ) * C * (max d 1) ^ i ≤ n.factorial * C * (max d 1) ^ n := by gcongr

theorem aff_iter_le (σ : E4) (L : E7 →L[ℝ] E4) {x : E7} (hx : x ∈ ball (0 : E7) 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hj3 : j ≤ 3) : ‖iteratedFDeriv ℝ j (fun p : E7 ↦ σ + L p) x‖ ≤ ‖L‖ := by
  have h := iteratedFDeriv_add_apply (i := j) (f := fun _ : E7 ↦ σ) (g := fun p : E7 ↦ L p) (x := x)
    contDiffAt_const L.contDiff.contDiffAt
  have h0 : iteratedFDeriv ℝ j (fun _ : E7 ↦ σ) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega)]; rfl
  have e : (fun p : E7 ↦ σ + L p) = (fun _ : E7 ↦ σ) + (fun p : E7 ↦ L p) := rfl
  rw [e, h, h0, zero_add]
  exact (jb_clm_ball L).2 j hj3 x hx

theorem e4_ext {x y : E4} (h : ∀ j : Fin 4, x.ofLp j = y.ofLp j) : x = y := by
  have : (show EuclideanSpace ℝ (Fin 4) from x) = y := PiLp.ext h
  exact this

theorem wProj_e (k : Fin 7) : wProj (E7.e k) = 0 ∨ ∃ a : Fin 4, wProj (E7.e k) = basisE4 a := by
  have h : ∀ (k : Fin 7) (j : Fin 4), (wProj (E7.e k)).ofLp j = if (![0, 4, 5, 6] j : Fin 7) = k then 1 else 0 :=
    fun k j => rfl
  have hb : ∀ a j : Fin 4, (basisE4 a).ofLp j = if j = a then 1 else 0 := by
    intro a j; simp [basisE4]
  fin_cases k
  · right; exact ⟨0, e4_ext fun j => by rw [h, hb]; fin_cases j <;> simp⟩
  · left; exact e4_ext fun j => by rw [h, show (0 : E4).ofLp j = 0 from rfl]; fin_cases j <;> simp
  · left; exact e4_ext fun j => by rw [h, show (0 : E4).ofLp j = 0 from rfl]; fin_cases j <;> simp
  · left; exact e4_ext fun j => by rw [h, show (0 : E4).ofLp j = 0 from rfl]; fin_cases j <;> simp
  · right; exact ⟨1, e4_ext fun j => by rw [h, hb]; fin_cases j <;> simp⟩
  · right; exact ⟨2, e4_ext fun j => by rw [h, hb]; fin_cases j <;> simp⟩
  · right; exact ⟨3, e4_ext fun j => by rw [h, hb]; fin_cases j <;> simp⟩

theorem acptPb_basis (AH : AtiyahHitchinData) (g : E4 → AH.Y) (i : Fin 3) (b : E4) (a a' : Fin 4) :
    acptPb AH g (AH.W i).val b ![basisE4 a, basisE4 a'] = cptWReadG AH g i b a a' := by
  show (TauCeti.mpullback 𝓘₄ 𝓘₄ g (AH.W i).val b) (show Fin 2 → TangentSpace 𝓘₄ b from ![basisE4 a, basisE4 a']) =
    (AH.W i).val (g b) ![mfderiv 𝓘₄ 𝓘₄ g b (basisE4 a), mfderiv 𝓘₄ 𝓘₄ g b (basisE4 a')]
  rw [TauCeti.mpullback_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Uniform jet bound of the `Y`-coefficients `ycg` of the Kähler triple `W` from the `C³` bound `Cy` of the readings
(`cptWReadG`) on a ball containing the image of the unit ball. -/
theorem jb_ycg_W (Cy T : ℝ) (hCy : 0 ≤ Cy) (hT : 0 ≤ T) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (AH : AtiyahHitchinData) (g : E4 → AH.Y) (σ : E4) (τ ϱ : ℝ) (U : Set E4), IsOpen U →
      ContMDiffOn 𝓘₄ 𝓘₄ ∞ g U → closedBall (0 : E4) ϱ ⊆ U → 0 < τ → τ ≤ T → ‖σ‖ + τ ≤ ϱ →
      (∀ i : Fin 3, ∀ z ∈ closedBall (0 : E4) ϱ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWReadG AH g i) z‖ ≤ Cy) →
      ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun p ↦ ycg AH g σ τ (AH.W i).val p) CY := by
  obtain ⟨K, hK0, hK⟩ := Phi1RRAux.alt_jb_of_coords 2 3
  set B : ℝ := (3 : ℕ).factorial * Cy * (max (T * ‖(wProj : E7 →L[ℝ] E4)‖) 1) ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K * B, by positivity, fun AH g σ τ ϱ U hU hgU hϱU hτ hτT hστ hC i ↦ ?_⟩
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hcd : ContDiffOn ℝ 3 (cptWReadG AH g i) (ball (0 : E4) ϱ) :=
    ((acpt_wread_contDiffOn AH g hU hgU i).mono (ball_subset_closedBall.trans hϱU)).of_le h3
  set L : E7 →L[ℝ] E4 := τ • (wProj : E7 →L[ℝ] E4) with hL
  have hLn : ‖L‖ ≤ T * ‖(wProj : E7 →L[ℝ] E4)‖ := by
    calc ‖L‖ ≤ ‖τ‖ * ‖(wProj : E7 →L[ℝ] E4)‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ T * ‖(wProj : E7 →L[ℝ] E4)‖ := by
        rw [Real.norm_eq_abs, abs_of_pos hτ]; gcongr
  have hmaps : Set.MapsTo (fun p : E7 ↦ σ + L p) (ball (0 : E7) 1) (ball (0 : E4) ϱ) := by
    intro p hp
    have hv1 : ‖p‖ < 1 := by simpa using hp
    have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
    rw [mem_ball_zero_iff]
    have : ‖σ + L p‖ ≤ ‖σ‖ + τ * ‖wProj p‖ := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add le_rfl ?_
      show ‖τ • wProj p‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have : τ * ‖wProj p‖ < τ := by
      calc τ * ‖wProj p‖ < τ * 1 := by
            apply mul_lt_mul_of_pos_left _ hτ
            exact lt_of_le_of_ne hw (by
              intro h1
              have := prc_wProj_norm_le p
              have : ‖p‖ < 1 := hv1
              linarith [h1 ▸ this])
        _ = τ := mul_one _
    linarith
  have hcomp := jbComp' (n := 3) (d := T * ‖(wProj : E7 →L[ℝ] E4)‖) (C := Cy) isOpen_ball isOpen_ball hcd
    (contDiffOn_const.add L.contDiff.contDiffOn) (fun x hx j hj1 hj3 ↦ (aff_iter_le σ L hx hj1 hj3).trans hLn)
    hmaps hCy (fun x hx i' hi' ↦ hC i _ (ball_subset_closedBall (hmaps hx)) i' hi')
  -- the coordinate functions
  have hent : ∀ a a' : Fin 4, JB 3 (ball (0 : E7) 1) (fun p ↦ cptWReadG AH g i (σ + L p) a a') B := by
    intro a a'
    let E : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj a').comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) a)
    have hEn : ‖E‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      calc ‖E f‖ = ‖f a a'‖ := rfl
        _ ≤ ‖f a‖ := norm_le_pi_norm (f a) a'
        _ ≤ ‖f‖ := norm_le_pi_norm f a
        _ = 1 * ‖f‖ := (one_mul _).symm
    have := hcomp.clm isOpen_ball E
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ rfl)
    calc ‖E‖ * ((3 : ℕ).factorial * Cy * (max (T * ‖(wProj : E7 →L[ℝ] E4)‖) 1) ^ 3) ≤
        1 * ((3 : ℕ).factorial * Cy * (max (T * ‖(wProj : E7 →L[ℝ] E4)‖) 1) ^ 3) := by gcongr
      _ = B := one_mul _
  refine hK _ isOpen_ball _ B hB0 fun c ↦ ?_
  have hev : ∀ p, ycg AH g σ τ (AH.W i).val p (fun j ↦ E7.e (c j)) =
      acptPb AH g (AH.W i).val (σ + L p) (fun j ↦ wProj (E7.e (c j))) := fun p ↦ rfl
  rcases wProj_e (c 0) with h0 | ⟨a, ha⟩
  · refine (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simpa using hB0) |>.congr isOpen_ball
      (fun p _ ↦ ?_)
    rw [hev]
    have : (fun j ↦ wProj (E7.e (c j))) 0 = 0 := h0
    exact (ContinuousMultilinearMap.map_coord_zero (acptPb AH g (AH.W i).val (σ + L p)).toContinuousMultilinearMap (0 : Fin 2) this).symm
  · rcases wProj_e (c 1) with h1 | ⟨a', ha'⟩
    · refine (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simpa using hB0) |>.congr isOpen_ball
        (fun p _ ↦ ?_)
      rw [hev]
      have : (fun j ↦ wProj (E7.e (c j))) 1 = 0 := h1
      exact (ContinuousMultilinearMap.map_coord_zero (acptPb AH g (AH.W i).val (σ + L p)).toContinuousMultilinearMap (1 : Fin 2) this).symm
    · refine (hent a a').congr isOpen_ball (fun p _ ↦ ?_)
      show cptWReadG AH g i (σ + L p) a a' = _
      rw [hev, ← acptPb_basis]
      congr 1
      funext j
      fin_cases j
      · exact ha.symm
      · exact ha'.symm
/-! ### `RefPhi` of `φ_prod` in a unit chart over an arbitrary `Y`-chart -/

/-- **`RefPhi` in `gChart`** (general-chart version of `Phi1RR2.phiProdX_cpt_main`): the constant depends only on the bound
`c0` of `|s L_T/(L₂L₃)|` and the jet bound `CY` of the coefficients of `W`; the metric of the chart is `≥ 1/2` (`m = 1/2`),
`ρ' = g_sτ/s = 1`. -/
theorem refPhi_gen (c0 CY : ℝ) (hc0 : 0 ≤ c0) (hCY : 0 ≤ CY) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (g : E4 → AH.Y) (σ : E4) (τ s : ℝ),
      0 < s → 0 < τ → P.gs * τ = s → |s * P.LT / (P.L2 * P.L3)| ≤ c0 →
      (∀ p ∈ ball (0 : E7) 1, ContMDiffAt 𝓘₄ 𝓘₄ ∞ g (σ + τ • wProj p)) →
      (∀ p ∈ ball (0 : E7) 1, ∀ u : E4, (1 / 2) * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ g (σ + τ • wProj p)) u‖ ^ 2) →
      (∀ j : Fin 3, JB 3 (ball (0 : E7) 1) (fun p ↦ ycg AH g σ τ (AH.W j).val p) CY) →
      RefPhi (phiProdX P AH) (gChart P AH n₀ g σ τ s) s A₀ := by
  obtain ⟨CP, hCP0, hCP⟩ := jb_PhiS c0 1 CY hc0 hCY
  set μ := min (1 / (2 + c0 ^ 2)) ((1 : ℝ) ^ 2 * (1 / 2)) with hμ
  have hμpos : 0 < μ := lt_min (by positivity) (by positivity)
  refine ⟨max (6 * CP + 1) μ⁻¹, lt_max_of_lt_left (by positivity), fun P AH n₀ g σ τ s hs hτ hρ hc hg hmY hY ↦ ?_⟩
  have hρ' : P.gs * τ = 1 * s := by rw [hρ, one_mul]
  have hread : ∀ y ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading (gChart P AH n₀ g σ τ s) (phiProdX P AH) y =
        PhiS (s * P.LT / (P.L2 * P.L3)) 1 (fun j q ↦ ycg AH g σ τ (AH.W j).val q) y :=
    fun y hy ↦ reading_phiProdX_gen P AH n₀ g σ hs hρ' (hg y hy)
  have hJB := hCP (s * P.LT / (P.L2 * P.L3)) 1 (fun j q ↦ ycg AH g σ τ (AH.W j).val q) hc (by simp) hY
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (gChart P AH n₀ g σ τ s) (phiProdX P AH) y) CP :=
    hJB.congr isOpen_ball (fun y hy ↦ (hread y hy).symm)
  refine ⟨hJB'.1, ?_, ?_⟩
  · refine (ShellReduceAux7.holder_of_jets hCP0 hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_max_of_le_left (by push_cast; linarith)
  · intro y hy
    have key : ∀ v : E7, μ * ‖v‖ ^ 2 ≤ ‖((s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s y) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s y).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) y)))) v)‖ ^ 2 :=
      fun v ↦ lower_gen P AH n₀ g σ hs hρ' hc (by norm_num : (0 : ℝ) < 1 / 2) hg hτ hmY hy v
    have hpm : IsPositive (pullAlt (s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s y) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s y).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) y)))) stdPhi) ∧ _ := pos_metric_of_lower hμpos key
    have e : s⁻¹ ^ 3 • chartReading (gChart P AH n₀ g σ τ s) (phiProdX P AH) y =
        pullAlt (s⁻¹ • ((adaptedMap (AHEndFacts.coreYOfEnd AH) (gChart P AH n₀ g σ τ s y) : E7 →L[ℝ] E7).comp
        ((dpaMX P (gChart P AH n₀ g σ τ s y).1 : E7 →L[ℝ] E7).comp
          (mfderiv 𝓘₇ 𝓘₇ (gChart P AH n₀ g σ τ s) y)))) stdPhi := by
      rw [reading_pullAlt, ← pullAlt_smul' (k := 3)]; rfl
    rw [e]
    refine ⟨hpm.1, fun v ↦ le_trans ?_ (hpm.2 v)⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← one_div]
    calc 1 / max (6 * CP + 1) μ⁻¹ ≤ 1 / μ⁻¹ := by
          apply one_div_le_one_div_of_le (inv_pos.2 hμpos) (le_max_right _ _)
      _ = μ := by rw [one_div, inv_inv]

end AtlasCpt15
end Approx
end EinsteinSmallDiameter
