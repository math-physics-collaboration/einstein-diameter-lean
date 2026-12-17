import EinsteinSmallDiameter.Approx.ChartNormMain
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.TStdSmoothAux
import EinsteinSmallDiameter.Approx.RminLip7
import EinsteinSmallDiameter.Existence.BlowupEquationAux

/-!
# The unit-ball chart norm of the bulk torsion (helpers of `sblt_bulk_torsion_chart`)

`ChartNormMain.cn_chart_norm_main` uses the atlas only through (a) the comparison `ρ(x)/2 ≤ ϱ` on the chart ball
(here `s/2 ≤ ϱ`: `s ≤ r ≤ 2L_b` gives `ϱ = min(r, L_b) ≥ r/2`), (b) `ρ m̃ ≤ 1` (here `s m̃ ≤ r m̃ ≤ 9/32`,
`RminLip.rml_mt_rmin_le`), (c) the invertibility of `dΦ` (here `be_inv_of_pos` from the positivity of the reading) and (d) the
radius `c₀ ≤ 1` of the ball in the final `C² ⇒ C^{1,α}` step (not needed here: we state `C²`). `sbltM_core` is the
pointwise-jet form of that proof for a globally smooth chart and an arbitrary open set `U`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology InnerProductSpace
open Filter Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

namespace SBLTAux4

/-- `ϱ ≥ s/2` when `0 < s ≤ r` (`r ≤ 2 L_b` on the bulk cover). -/
theorem varrho_ge (P : Params) (h23 : P.L2 = P.L3) (y : H) {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ rmin P.L2 P.L3 P.LT y) : s / 2 ≤ varrho P y := by
  have hr := RminLip.rml_rmin_le P y
  have hge := lb_ge_LT P
  have hLb : Scales.Lb P = P.L2 := by
    unfold Scales.Lb; rw [← h23]; exact Real.sqrt_mul_self P.L2_pos.le
  have hL3 : P.L3 = Scales.Lb P := by rw [← h23, hLb]
  have hL2 : P.L2 = Scales.Lb P := hLb.symm
  have hLpos : 0 < Scales.Lb P := by rw [hLb]; exact P.L2_pos
  have h2 : Real.sqrt (P.L2 ^ 2 + P.L3 ^ 2 + P.LT ^ 2) ≤ 2 * Scales.Lb P := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [hL2, hL3]
    nlinarith [P.LT_pos]
  unfold varrho
  by_cases h : rmin P.L2 P.L3 P.LT y ≤ Scales.Lb P
  · rw [min_eq_left h]; linarith
  · push Not at h
    rw [min_eq_right h.le]
    linarith

theorem sbltM_core (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (Nf Ct : ℝ), 0 ≤ Ct ∧ ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, Nf ≤ N →
      ∀ (Φ : E7 → BulkCover (Is N).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → ∀ s : ℝ, 0 < s →
      ∀ U : Set E7, IsOpen U →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ q)) ∧
        s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ q))) →
      (∀ q ∈ U, ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) q‖ ≤ A) →
      (∀ q ∈ U, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q) v‖ ^ 2) →
      (∀ q ∈ U, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q)) →
      ∀ q ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) q‖ ≤
        K * (|Scales.τ₀ (Is N).P| * (Ct * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))) := by
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  set δ : ℝ := δ₁ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hpos : ∀ c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := fun c hc =>
    (hK₁ c (by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hc) (by rw [hδdef]; linarith))).1
  obtain ⟨Cc, hCc0, hCc⟩ := cn_c6_jets hI
  obtain ⟨CF, NF, hCF0, hCF⟩ := cn_FF_jets hI hF
  obtain ⟨Cd, hCd0, hCd⟩ := cn_dstd_norm
  obtain ⟨Ne, hε⟩ := bt_eps_small hI (1 / 64) (by norm_num)
  obtain ⟨Nc, hNc⟩ := cn_cvec_near hI hδ
  obtain ⟨Ct, Nt, hCt0, hCt⟩ := bt_tStd_bound hI hF
  obtain ⟨Nc2, hNc2⟩ := bt_cvec_near hI hδ₁
  refine ⟨max (max (max (max NF Ne) Nc) Nt) Nc2, Ct, hCt0, fun A hA₀ => ?_⟩
  obtain ⟨K, hK0, hcore⟩ := cn_core hδ hpos A (4 * Cc) (6 * CF) Cd 4 hA₀
    (by positivity) (by positivity) hCd0 (by norm_num)
  refine ⟨K, hK0, fun N hN Φ hΦ s hs U hU hreg hψj hψlow hposU q₀ hq₀ j₀ hj₀ => ?_⟩
  have hNF : NF ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNe : Ne ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNc' : Nc ≤ (N : ℝ) := (le_max_right _ _).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNt : Nt ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNc2' : Nc2 ≤ (N : ℝ) := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hεδ⟩ := hε N hNe
  have hρpos : 0 < s := hs
  set P := (Is N).P with hPdef
  have hE1 : Scales.ε P * Real.log (1 / Scales.ε P) ≤ 1 := hεδ.trans (by norm_num)
  have hε64 : Scales.ε P ≤ 1 / 64 := (cn_eps_le_log hε0 hε3).trans hεδ
  have hgs64 : P.gs ≤ P.LT / 64 := by
    have hLT := P.LT_pos
    unfold Scales.ε at hε64
    rw [div_le_iff₀ hLT] at hε64
    linarith
  have h23 := hI.L2_eq_L3 N
  have hLT := P.LT_pos
  have hreg1 : ∀ q ∈ U, P.LT / 64 ≤ rmin P.L2 P.L3 P.LT (bulkProj (Is N).D (Φ q)) := fun q hq => (hreg q hq).1
  have hrpos : ∀ q ∈ U, 0 < rmin P.L2 P.L3 P.LT (bulkProj (Is N).D (Φ q)) := fun q hq =>
    lt_of_lt_of_le (show 0 < P.LT / 64 by positivity) (hreg1 q hq)
  have hρlow : ∀ q ∈ U, s / 2 ≤ varrho P (bulkProj (Is N).D (Φ q)) := fun q hq =>
    varrho_ge P h23 _ hs (hreg q hq).2
  have hϱnn : ∀ q ∈ U, 0 ≤ (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ := fun q hq =>
    inv_nonneg.2 (le_trans (by positivity : (0 : ℝ) ≤ s / 2) (hρlow q hq))
  have hm0 := cn_mt_pos P
  have hρm : s * Scales.mt P ≤ 1 := by
    have h1 := RminLip.rml_mt_rmin_le P (bulkProj (Is N).D (Φ q₀))
    have h2 : s * Scales.mt P ≤ rmin P.L2 P.L3 P.LT (bulkProj (Is N).D (Φ q₀)) * Scales.mt P :=
      mul_le_mul_of_nonneg_right (hreg q₀ hq₀).2 hm0.le
    nlinarith
  have hmρ : Scales.mt P ≤ 1 / s := by rw [le_div_iff₀ hρpos]; linarith
  set E : ℝ := Scales.ε P * Real.log (1 / Scales.ε P) with hEdef
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  set ρ := s with hρdef
  set B : ℝ := |Scales.τ₀ P| * (Ct * E) with hBdef
  have hB : 0 ≤ B := by positivity
  have hreg_ : ∀ q ∈ U, P.LT / 64 ≤ rmin P.L2 P.L3 P.LT (bulkProj (Is N).D (Φ q)) := hreg1
  have ht := bt_tStd_smooth' hI hF N
  have htB : ∀ q ∈ U, ∀ l : List (Fin 6), l.length ≤ 2 →
      ‖efdIter P l (tStd (Is N)) (bulkProj (Is N).D (Φ q))‖ ≤ B * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ^ l.length :=
    fun q hq l hl => hCt N hNt _ (hreg1 q hq) l hl
  have hframe : ∀ q ∈ U, IsFrameForm (Is N) (tStd (Is N)) (Φ q) := by
    intro q hq
    obtain ⟨hnear, hrp⟩ := hNc2 N hNc2' _ (hreg1 q hq)
    have hb1 : cvec P (bulkProj (Is N).D (Φ q)) ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
      rw [mem_ball_iff_norm]; exact hnear
    exact bt_identity (Is N) (Φ q) (fun F ↦ bt_hF_smooth hI N F _ hrp) (hK₁ _ hb1).1
  set t := tStd (Is N) with htdef
  -- E6-level bounds
  have hDc1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (c6 P) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤ 4 * Cc / ρ := by
    intro q hq i
    have h1 := (hCc N _ (hreg1 q hq)).1 i
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    calc _ ≤ Cc * E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ := h1
      _ ≤ Cc * 1 * (2 / ρ) := by gcongr
      _ ≤ 4 * Cc / ρ := by
        rw [mul_one, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have hDc2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (c6 P)) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤
      4 * Cc / ρ ^ 2 := by
    intro q hq i j
    have h1 := (hCc N _ (hreg1 q hq)).2 i j
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    calc _ ≤ Cc * E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ^ 2 := h1
      _ ≤ Cc * 1 * (4 / ρ ^ 2) := by gcongr
      _ = 4 * Cc / ρ ^ 2 := by ring
  have hF0 : ∀ q ∈ U, ‖FF (Is N) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤ 6 * CF / ρ := by
    intro q hq
    have h1 := (hCF N hNF _ (hreg1 q hq)).1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    have h2 : E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ≤ 2 / ρ := by
      calc _ ≤ 1 * (2 / ρ) := by gcongr
        _ = 2 / ρ := one_mul _
    calc _ ≤ CF * (Scales.mt P + E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹) := h1
      _ ≤ CF * (1 / ρ + 2 / ρ) := by gcongr
      _ ≤ 6 * CF / ρ := by
        rw [← add_div, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have hF1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (FF (Is N)) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤ 6 * CF / ρ ^ 2 := by
    intro q hq i
    have h1 := (hCF N hNF _ (hreg1 q hq)).2 i
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    have h2 : Scales.mt P * E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ≤ 2 / ρ ^ 2 := by
      calc _ ≤ (1 / ρ) * 1 * (2 / ρ) := by gcongr
        _ = 2 / ρ ^ 2 := by field_simp
    have h3 : E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ^ 2 ≤ 4 / ρ ^ 2 := by
      calc _ ≤ 1 * (4 / ρ ^ 2) := by gcongr
        _ = 4 / ρ ^ 2 := one_mul _
    calc _ ≤ CF * (Scales.mt P * E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ +
          E * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ^ 2) := h1
      _ ≤ CF * (2 / ρ ^ 2 + 4 / ρ ^ 2) := by gcongr
      _ = 6 * CF / ρ ^ 2 := by ring
  have hdd : ∀ i : Fin 6, ρ * ‖dstd (Scales.mt P) i‖ ≤ Cd := by
    intro i
    have h := hCd (Scales.mt P) i
    rw [abs_of_pos hm0] at h
    calc ρ * ‖dstd (Scales.mt P) i‖ ≤ ρ * (Cd * Scales.mt P) := by gcongr
      _ = Cd * (ρ * Scales.mt P) := by ring
      _ ≤ Cd * 1 := by gcongr
      _ = Cd := mul_one _
  -- the function `t ∘ toE6.symm` and the chart region
  have hgoodS : ∀ q ∈ U, toE6 (bulkProj (Is N).D (Φ q)) ∈ goodSet P δ₁ := by
    intro q hq
    refine ⟨by rw [Equiv.symm_apply_apply]; exact hrpos q hq, ?_⟩
    rw [Equiv.symm_apply_apply, Metric.mem_ball, dist_eq_norm]
    exact (hNc N hNc' _ (hreg1 q hq)).trans (by rw [hδdef]; linarith)
  have hsub : goodSet P δ₁ ⊆ {z | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z) ∧
      IsPositive (stdForm (cvec P (toE6.symm z)))} := by
    intro z hz
    refine ⟨hz.1, (hK₁ _ ?_).1⟩
    exact hz.2
  have hcdt : ∀ q ∈ U, ContDiffAt ℝ ∞ (t ∘ toE6.symm) (toE6 (bulkProj (Is N).D (Φ q))) := by
    intro q hq
    exact ht.contDiffAt (Filter.mem_of_superset ((isOpen_goodSet P h23 δ₁).mem_nhds (hgoodS q hq)) hsub)
  have hcδ : ∀ q ∈ U, cvec P (bulkProj (Is N).D (Φ q)) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hNc N hNc' _ (hreg1 q hq)).le
  have htB0 : ∀ q ∈ U, ‖t (bulkProj (Is N).D (Φ q))‖ ≤ B := by
    intro q hq
    have := htB q hq [] (by simp)
    simpa [efdIter] using this
  have htD1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (t ∘ toE6.symm) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤
      4 * B / ρ := by
    intro q hq i
    have h1 := htB q hq [i] (by simp)
    rw [efdIter_eq_DIter'] at h1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    refine h1.trans ?_
    simp only [List.length_singleton, pow_one]
    calc B * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ≤ B * (2 / ρ) := by gcongr
      _ ≤ 4 * B / ρ := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρpos.le
        nlinarith
  have htD2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (t ∘ toE6.symm)) (toE6 (bulkProj (Is N).D (Φ q)))‖ ≤
      4 * B / ρ ^ 2 := by
    intro q hq i j
    have h1 := htB q hq [j, i] (by simp)
    rw [efdIter_eq_DIter'] at h1
    obtain ⟨hi1, hi2⟩ := cn_inv_bound hρpos (hρlow q hq)
    have hϱ0 := hϱnn q hq
    refine h1.trans ?_
    simp only [List.length_cons, List.length_nil]
    calc B * (varrho P (bulkProj (Is N).D (Φ q)))⁻¹ ^ 2 ≤ B * (4 / ρ ^ 2) := by gcongr
      _ = 4 * B / ρ ^ 2 := by ring
  have hinv : ∀ q ∈ U, (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q).IsInvertible := fun q hq =>
    Existence.be_inv_of_pos (s := s) (phiAdd (Is N)) (hposU q hq)
  have hres := hcore (hF N) h23 hΦ hρpos hU hinv hrpos hcδ hDc1 hDc2 hF0 hF1 hdd hψj hψlow t hB hcdt htB0
    htD1 htD2 hframe
  exact hres q₀ hq₀ j₀ hj₀

end SBLTAux4

end Approx
end EinsteinSmallDiameter
