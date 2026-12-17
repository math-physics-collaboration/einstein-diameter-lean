import EinsteinSmallDiameter.Approx.Phi1RefReadingAux9
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux11
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux12
import EinsteinSmallDiameter.Approx.ShellReduceAux7

/-!
# Phi1RefReadingAux13: the compact-part reading bounds, uniform over the parameters

`phiProdX_cpt_gen` / `phi1X_cpt_gen`: for a fixed Atiyah–Hitchin package `AH₀` and constants `Eb` (`g_s ≤ Eb L_T`), there are
constants such that for every `P : Params` with `g_s ≤ Eb L_T`, every centre `q` with `r_Y(q) ≤ 2R₁` and every
`0 < s ≤ max g_s (g_s r_Y(q))`, the scaled reading of `φ_prod` (resp. `m̃ φ₁`) in `refChart' P AH q s` satisfies the `RefPhi`
(resp. `RefOm`) bounds.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem reading_pullAlt (P : Params) (AH : AtiyahHitchinData) (Ψ : E7 → E3 × AH.Y) (p : E7) :
    chartReading Ψ (phiProdX P AH) p =
      pullAlt ((adaptedMap (AHEndFacts.coreYOfEnd AH) (Ψ p) : E7 →L[ℝ] E7).comp
        ((dpaMX P (Ψ p).1 : E7 →L[ℝ] E7).comp (mfderiv 𝓘₇ 𝓘₇ Ψ p))) stdPhi := by
  have h := phiProdX_eq_pullAlt P (AHEndFacts.coreYOfEnd AH) (Ψ p)
  rw [chartReading_eq']
  show (atPoint (phiProdX P (AHEndFacts.coreYOfEnd AH).ah) (Ψ p)).compContinuousLinearMap
    (mfderiv 𝓘₇ 𝓘₇ Ψ p) = _
  rw [h]
  ext v
  rfl

/-- `ContDiffOn`, jets and the positivity/metric clauses of `RefPhi` for the compact chart, assuming the explicit
reading. (Generic form: only the chart parameters enter.) -/
theorem cpt_refPhi_core (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s ρ' c0 m μ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    (hs : 0 < s) (hρ : P.gs * κ = ρ' * s) (hc : |s * P.LT / (P.L2 * P.L3)| ≤ c0) (hm : 0 < m)
    (hmY : ∀ b ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i), ∀ u : E4,
      m * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2)
    (hμ : μ = min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m)) (hμpos : 0 < μ) :
    ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading (cptChart P AH n₀ i a κ s) (phiProdX P AH) y) ∧
      ∀ v : E7, μ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading (cptChart P AH n₀ i a κ s) (phiProdX P AH) y) v‖ ^ 2 := by
  intro y hy
  rw [reading_pullAlt, ← pullAlt_smul' (k := 3)]
  refine pos_metric_of_lower hμpos (fun v ↦ ?_)
  rw [hμ]
  exact cpt_lower P AH n₀ i ha hκ hκl hs hρ hc hm hmY hy v

theorem cpt_params (P : Params) (AH₀ : AtiyahHitchinData) (D : CptData AH₀ (2 * AH₀.R₁)) {s : ℝ} (hs : 0 < s)
    (hsle : s ≤ P.gs * max 1 (2 * AH₀.R₁)) :
    0 < cptScale P D s ∧ cptScale P D s ≤ D.ρ0 / 2 ∧
      P.gs * cptScale P D s = (D.ρ0 / (2 * max 1 (2 * AH₀.R₁))) * s := by
  unfold cptScale
  have hgs := P.gs_pos
  have hM : 0 < max 1 (2 * AH₀.R₁) := lt_max_of_lt_left one_pos
  have hρ := D.ρ0_pos
  refine ⟨by positivity, ?_, by field_simp⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hsle hρ.le]

/-- the bound `|s L_T/(L₂L₃)| ≤ Eb M/16` in the compact range. -/
theorem cpt_c_bound (P : Params) {Eb M s : ℝ} (hEb : 0 ≤ Eb) (hP : P.gs ≤ Eb * P.LT) (hs : 0 < s)
    (hsle : s ≤ P.gs * M) (hM : 0 < M) : |s * P.LT / (P.L2 * P.L3)| ≤ Eb * M / 16 := by
  have hLT := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hL23 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  have hpos : 0 < P.L2 * P.L3 := by nlinarith
  rw [abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ hpos]
  have h4 : s * P.LT ≤ (Eb * P.LT * M) * P.LT := by
    have : s ≤ Eb * P.LT * M := hsle.trans (mul_le_mul_of_nonneg_right hP hM.le)
    exact mul_le_mul_of_nonneg_right this hLT.le
  have h5 := mul_le_mul_of_nonneg_left hL23 (by positivity : 0 ≤ Eb * M / 16)
  have h6 : (Eb * P.LT * M) * P.LT = Eb * M / 16 * (16 * P.LT ^ 2) := by ring
  linarith

theorem phiProdX_cpt_main (AH : AtiyahHitchinData) (Eb : ℝ) (hEb : 0 ≤ Eb) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (P : Params), P.gs ≤ Eb * P.LT →
      ∀ (q : E3 × AH.Y) (s : ℝ), 0 < s → s ≤ max P.gs (P.gs * AH.r q.2) → ¬ 2 * AH.R₁ < AH.r q.2 →
        RefPhi (phiProdX P AH) (refChart' P AH q s) s A₀ := by
  classical
  have hM : 0 < max 1 (2 * AH.R₁) := lt_max_of_lt_left one_pos
  have hD0 := (atlasOf AH).ρ0_pos
  obtain ⟨C0, hC00, hC0⟩ := exists_ycf_bound AH (atlasOf AH) (AH.W 0).isSmoothForm
  obtain ⟨C1, hC10, hC1⟩ := exists_ycf_bound AH (atlasOf AH) (AH.W 1).isSmoothForm
  obtain ⟨C2, hC20, hC2⟩ := exists_ycf_bound AH (atlasOf AH) (AH.W 2).isSmoothForm
  obtain ⟨m, hm, hmY⟩ := exists_ymetric AH (atlasOf AH)
  set M := max 1 (2 * AH.R₁) with hMdef
  set ρ' := (atlasOf AH).ρ0 / (2 * M) with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  set c0 := Eb * M / 16 with hc0
  have hc00 : 0 ≤ c0 := by positivity
  obtain ⟨CP, hCP0, hCP⟩ := jb_PhiS c0 ρ' (C0 + C1 + C2) hc00 (by positivity)
  set μ := min (1 / (2 + c0 ^ 2)) (ρ' ^ 2 * m) with hμ
  have hμpos : 0 < μ := lt_min (by positivity) (by positivity)
  refine ⟨max (6 * CP + 1) μ⁻¹, lt_max_of_lt_left (by positivity), fun P hP q s hs hsle hq ↦ ?_⟩
  obtain ⟨i, hi, a, ha, -, hchart⟩ := refChart'_cpt P AH q s hq
  have hsle' : s ≤ P.gs * M := by
    calc s ≤ max P.gs (P.gs * AH.r q.2) := hsle
      _ = P.gs * max 1 (AH.r q.2) := by rw [mul_max_of_nonneg _ _ P.gs_pos.le, mul_one]
      _ ≤ P.gs * M := mul_le_mul_of_nonneg_left (max_le_max le_rfl (not_lt.1 hq)) P.gs_pos.le
  obtain ⟨hκ, hκl', hρ⟩ := cpt_params P AH (atlasOf AH) hs hsle'
  have hκl : cptScale P (atlasOf AH) s ≤ atlasρ AH i / 2 :=
    hκl'.trans (by linarith [(atlasOf AH).ρ0_le i hi])
  have hc := cpt_c_bound P hEb hP hs hsle' hM
  rw [hchart]
  have hread : ∀ y ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading (cptChart P AH q.1 i a (cptScale P (atlasOf AH) s) s) (phiProdX P AH) y =
        PhiS (s * P.LT / (P.L2 * P.L3)) ρ'
          (fun j q' ↦ Ycf AH i (AH.W j).val a (cptScale P (atlasOf AH) s) q') y :=
    fun y hy ↦ reading_phiProdX_cpt P AH q.1 i ha hκ hκl hs hρ hy
  have hYjb : ∀ j : Fin 3, JB 3 (ball (0 : E7) 1)
      (fun q' ↦ Ycf AH i (AH.W j).val a (cptScale P (atlasOf AH) s) q') (C0 + C1 + C2) := by
    intro j
    fin_cases j
    · exact (hC0 i hi a ha _ hκ hκl').mono le_rfl (by linarith)
    · exact (hC1 i hi a ha _ hκ hκl').mono le_rfl (by linarith)
    · exact (hC2 i hi a ha _ hκ hκl').mono le_rfl (by linarith)
  have hρabs : |ρ'| ≤ ρ' := (abs_of_pos hρ'pos).le
  have hJB := hCP (s * P.LT / (P.L2 * P.L3)) ρ' _ hc hρabs hYjb
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (cptChart P AH q.1 i a (cptScale P (atlasOf AH) s) s) (phiProdX P AH) y) CP :=
    hJB.congr isOpen_ball (fun y hy ↦ (hread y hy).symm)
  refine ⟨hJB'.1, ?_, ?_⟩
  · refine (ShellReduceAux7.holder_of_jets hCP0 hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_max_of_le_left (by push_cast; linarith)
  · intro y hy
    obtain ⟨hpos, hmet⟩ := cpt_refPhi_core P AH q.1 i ha hκ hκl hs hρ hc hm (hmY i hi) hμ hμpos y hy
    refine ⟨hpos, fun v ↦ ?_⟩
    refine le_trans ?_ (hmet v)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← one_div]
    calc 1 / max (6 * CP + 1) μ⁻¹ ≤ 1 / μ⁻¹ := by
          apply one_div_le_one_div_of_le (inv_pos.2 hμpos) (le_max_right _ _)
      _ = μ := by rw [one_div, inv_inv]

theorem mt_gs_le (P : Params) : Scales.mt P * P.gs ≤ (1 / 32) * Scales.ε P := by
  have hLT := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hgs := P.gs_pos
  have hL23 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  have hpos : 0 < P.L2 * P.L3 := by nlinarith
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  unfold Scales.mt Scales.ε
  rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hgs hLT, mul_nonneg hgs.le (sub_nonneg.2 hL23), mul_nonneg (mul_nonneg hgs.le hLT.le) (sub_nonneg.2 hL23)]

theorem mt_nonneg' (P : Params) : 0 ≤ Scales.mt P := by
  unfold Scales.mt
  have := P.L2_pos; have := P.L3_pos; have := P.LT_pos
  positivity

theorem phi1X_cpt_main (AH : AtiyahHitchinData) (Eb : ℝ) (hEb : 0 ≤ Eb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.gs ≤ Eb * P.LT →
      ∀ (q : E3 × AH.Y) (s : ℝ), 0 < s → s ≤ max P.gs (P.gs * AH.r q.2) → ¬ 2 * AH.R₁ < AH.r q.2 →
        RefOm (Scales.mt P • phi1X P AH) (refChart' P AH q s) s (C * Scales.ε P) 3 := by
  classical
  have hM : 0 < max 1 (2 * AH.R₁) := lt_max_of_lt_left one_pos
  have hD0 := (atlasOf AH).ρ0_pos
  have hψ : TauCeti.IsSmoothForm 𝓘₄ ∞ (psiY AH) := ((PsiParts.xiFlat_smooth AH).wedge (AH.W 0).isSmoothForm).neg
  obtain ⟨CM1, hCM10, hCM1⟩ := exists_ycf_bound AH (atlasOf AH) (CoreCorrectionAux.muForm AH 1).isSmoothForm
  obtain ⟨CM2, hCM20, hCM2⟩ := exists_ycf_bound AH (atlasOf AH) (CoreCorrectionAux.muForm AH 2).isSmoothForm
  obtain ⟨CP, hCP0, hCP⟩ := exists_ycf_bound AH (atlasOf AH) hψ
  set M := max 1 (2 * AH.R₁) with hMdef
  set ρ' := (atlasOf AH).ρ0 / (2 * M) with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  set c0 := Eb * M / 16 with hc0
  have hc00 : 0 ≤ c0 := by positivity
  obtain ⟨CQ, hCQ0, hCQ⟩ := jb_QS c0 ρ' (CM1 + CM2) CP hc00 hρ'pos.le (by positivity) hCP0
  refine ⟨6 * CQ * (1 / 32), by positivity, fun P hP q s hs hsle hq ↦ ?_⟩
  obtain ⟨i, hi, a, ha, -, hchart⟩ := refChart'_cpt P AH q s hq
  have hsle' : s ≤ P.gs * M := by
    calc s ≤ max P.gs (P.gs * AH.r q.2) := hsle
      _ = P.gs * max 1 (AH.r q.2) := by rw [mul_max_of_nonneg _ _ P.gs_pos.le, mul_one]
      _ ≤ P.gs * M := mul_le_mul_of_nonneg_left (max_le_max le_rfl (not_lt.1 hq)) P.gs_pos.le
  obtain ⟨hκ, hκl', hρ⟩ := cpt_params P AH (atlasOf AH) hs hsle'
  have hκl : cptScale P (atlasOf AH) s ≤ atlasρ AH i / 2 :=
    hκl'.trans (by linarith [(atlasOf AH).ρ0_le i hi])
  have hc := cpt_c_bound P hEb hP hs hsle' hM
  rw [hchart]
  have hread : ∀ y ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading (cptChart P AH q.1 i a (cptScale P (atlasOf AH) s) s) (Scales.mt P • phi1X P AH) y =
        (Scales.mt P * P.gs) • QS (s * P.LT / (P.L2 * P.L3)) ρ'
          (fun q' ↦ Ycf AH i (CoreCorrectionAux.muForm AH 1).val a (cptScale P (atlasOf AH) s) q')
          (fun q' ↦ Ycf AH i (CoreCorrectionAux.muForm AH 2).val a (cptScale P (atlasOf AH) s) q')
          (fun q' ↦ Ycf AH i (psiY AH) a (cptScale P (atlasOf AH) s) q') y :=
    fun y hy ↦ reading_phi1X_cpt P AH q.1 i ha hκ hκl hs hρ hy
  have hρabs : |ρ'| ≤ ρ' := (abs_of_pos hρ'pos).le
  have hQ := hCQ (s * P.LT / (P.L2 * P.L3)) ρ' _ _ _ hc hρabs
    ((hCM1 i hi a ha _ hκ hκl').mono le_rfl (by linarith))
    ((hCM2 i hi a ha _ hκ hκl').mono le_rfl (by linarith)) (hCP i hi a ha _ hκ hκl')
  have hJB := hQ.smul_const isOpen_ball (Scales.mt P * P.gs)
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (cptChart P AH q.1 i a (cptScale P (atlasOf AH) s) s)
        (Scales.mt P • phi1X P AH) y) (|Scales.mt P * P.gs| * CQ) :=
    hJB.congr isOpen_ball (fun y hy ↦ (hread y hy).symm)
  refine ⟨hJB'.1, ?_⟩
  refine (ShellReduceAux7.holder_of_jets (by positivity) hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : |Scales.mt P * P.gs| = Scales.mt P * P.gs :=
    abs_of_nonneg (mul_nonneg (mt_nonneg' P) P.gs_pos.le)
  have h2 := mt_gs_le P
  rw [h1]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h2 hCQ0]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
