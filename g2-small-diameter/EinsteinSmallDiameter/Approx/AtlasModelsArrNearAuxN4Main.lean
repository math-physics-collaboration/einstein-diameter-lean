import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Read
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T1
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T3
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T5
import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux1
import EinsteinSmallDiameter.Approx.AtlasCptAux16

/-!
# `arrN_GE`: assembly — `arrN_GE'`, same statement as the lemma `ArrNear.arrN_GE`

On the unit ball, `s'⁻³(Φ^*φ_prod − Λ^*φ₀^b) = ghReadW Δ` (`n4_read_prod`, `n4_read_std`) with
`Δ = endCorePull φ_prodX − φ_A − basicPull φ_ext⁰ = (a) − (b) − (c) − (d) − (e)`:
(a) `endCorePull φ_prodX − φ_prod^TN ≤ C/|x₀|` (`n4_prodTN`), (b) `D_A ≤ C(m̃g_s + m̃²r²)` (`endMatchA_readU_X2`),
(c) `m̃φ₁^TN(Ψ_P) ≤ C m̃r` (`n4_phi1`), (d) `dγ_A ≤ C m̃r` (`dEndGammaA_readU_X2`), (e) `basicPull φ_ext⁰ ≤ C(m̃L_T + 1/|x₀|)`
(`n4_basicExt0`); `r = g_s|x₀| ≤ 2r_c = L_T/4`, `m̃r ≤ 1/2` for late members, `g_s ≤ L_T/16` (from `2R₁ < |x₀|`).
-/

open scoped ContDiff Manifold ENNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ArrNear Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem n4_ghReadW_sub (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo fo' : EndRough k)
    (v : E7) : ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ fo w - fo' w) v =
      ghReadW P n₀ north x₀ ψ₀ s fo v - ghReadW P n₀ north x₀ ψ₀ s fo' v := by
  unfold ghReadW
  have hc : ∀ (a b : EndForm k) (L : E7 →L[ℝ] W), (a - b).compContinuousLinearMap L =
      a.compContinuousLinearMap L - b.compContinuousLinearMap L := by
    intro a b L; ext x; simp
  rw [hc, smul_sub]

/-- `EndReadU` of a difference (from `endReadU_add'_X1`, `endReadU_neg_X6`). -/
theorem n4_endReadU_sub (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo fo' : EndRough k)
    (e e' : ℝ) (he : 0 ≤ e) (he' : 0 ≤ e') (h : EndReadU P n₀ north x₀ ψ₀ s fo 3 e)
    (h' : EndReadU P n₀ north x₀ ψ₀ s fo' 3 e') :
    EndReadU P n₀ north x₀ ψ₀ s (fun w ↦ fo w - fo' w) 3 (e + e') := by
  have hn := X6.endReadU_neg_X6 P n₀ north x₀ ψ₀ s fo' 3 e' h'
  have := endReadU_add'_X1 P n₀ north x₀ ψ₀ s fo (fun w ↦ -fo' w) 3 e e' he he' h hn
  refine endReadU_congr_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ (fun v _ ↦ ?_) this
  simp [sub_eq_add_neg]

theorem arrN_GE' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Ce : ℝ) (N₀ : ℕ), 0 ≤ Ce ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
      (Φ : E7 → CoreCover (Is N).P (Is N).AH) (Λ : E7 → BulkCover (Is N).D),
      ContMDiff 𝓘₇ 𝓘₇ ∞ Φ → GHPt (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
      2 * s' ≤ (Is N).P.gs * ‖x₀‖ →
      (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) →
      (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is N).N.lift Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)) →
      ContDiffOn ℝ 3 (fun w => s'⁻¹ ^ 3 • (chartReading Φ (phiProd (Is N).P (Is N).AH) w -
          chartReading Λ (phiStd0 (Is N)) w)) (ball 0 1) ∧
      ∀ w ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => s'⁻¹ ^ 3 •
          (chartReading Φ (phiProd (Is N).P (Is N).AH) w - chartReading Λ (phiStd0 (Is N)) w)) w‖ ≤
        Ce * (1 / ‖x₀‖ + Scales.mt (Is N).P * (Is N).P.LT + Scales.ε (Is N).P) := by
  have hY0 : ∀ N, (Is N).AH = (Is 0).AH := fun N ↦ (hY N).trans (hY 0).symm
  obtain ⟨C1, N1, hC1, h1⟩ := n4_prodTN hI hY0
  obtain ⟨C2, hC2, h2⟩ := EGM9.endMatchA_readU_X2
  obtain ⟨C3, hC3, h3⟩ := n4_phi1
  obtain ⟨C4, hC4, h4⟩ := EGM9.dEndGammaA_readU_X2
  obtain ⟨Cg, N5, hCg, hG5⟩ := exists_gaugeExt hI hF
  obtain ⟨C5, hC5, h5⟩ := n4_basicExt0 Cg
  obtain ⟨N6, h6⟩ := fam_shell_far_X1 hI hY0
  set Ce : ℝ := C1 + 2 * C2 + C3 + C4 + C5 with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  refine ⟨Ce, max (max N1 N5) N6, hCe0, ?_⟩
  intro N hN Fm n₀ north x₀ ψ₀ s Φ Λ hΦ hG h2s hΦe hΛ hΛl
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN5 : N5 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN6 : N6 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨Ah, hAh⟩ := hG5 N hN5 Fm
  have hs : 0 < s := hG.1
  have hg := (Is N).P.gs_pos
  have hT := (Is N).P.LT_pos
  have hmt : 0 ≤ Scales.mt (Is N).P := mt_nonneg' (Is N).P
  have hR := (Is N).AH.two_lt_R₁
  have hx0 : 0 < ‖x₀‖ := by have := hG.2.1; linarith
  have hrc : Scales.rc (Is N).P = (Is N).P.LT / 8 := rfl
  have hr : (Is N).P.gs * ‖x₀‖ ≤ (Is N).P.LT / 4 := by have := hG.2.2.2.1; rw [hrc] at this; linarith
  have hm1 : Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) ≤ 1 := by
    have := (h6 N hN6).2
    have : Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) ≤ Scales.mt (Is N).P * (2 * Scales.rc (Is N).P) :=
      mul_le_mul_of_nonneg_left (by have := hG.2.2.2.1; linarith) hmt
    linarith [(h6 N hN6).2]
  have hgL : (Is N).P.gs ≤ (Is N).P.LT / 16 := by
    have h4 : 4 * (Is N).P.gs ≤ (Is N).P.gs * ‖x₀‖ := by nlinarith [hG.2.1]
    linarith
  -- the five bounds
  have b1 := h1 N hN1 n₀ north x₀ ψ₀ s hG h2s
  have b2 := h2 (Is N).P (Is N).AH n₀ north x₀ ψ₀ s _ hG hm1
  have b3 := h3 (Is N).P (Is N).AH n₀ north x₀ ψ₀ s _ hG hm1
  have b4 := h4 (Is N).P (Is N).AH n₀ north x₀ ψ₀ s _ hG hm1
  have b5 := h5 (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) Fm Ah hAh.smooth hAh.jets (Is N).AH n₀ north x₀ ψ₀ s hG h2s
  -- the combination
  have e1 : 0 ≤ C1 / ‖x₀‖ := by positivity
  have e2 : 0 ≤ C2 * (Scales.mt (Is N).P * (Is N).P.gs + Scales.mt (Is N).P ^ 2 * ((Is N).P.gs * ‖x₀‖) ^ 2) := by positivity
  have e3 : 0 ≤ C3 * (Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖)) := by positivity
  have e4 : 0 ≤ C4 * Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) := by positivity
  have e5 : 0 ≤ C5 * (Scales.mt (Is N).P * (Is N).P.LT + 1 / ‖x₀‖) := by positivity
  have B12 := n4_endReadU_sub (Is N).P n₀ north x₀ ψ₀ s _ _ _ _ e1 e2 b1 b2
  have B123 := n4_endReadU_sub (Is N).P n₀ north x₀ ψ₀ s _ _ _ _ (add_nonneg e1 e2) e3 B12 b3
  have B1234 := n4_endReadU_sub (Is N).P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) e4 B123 b4
  have B := n4_endReadU_sub (Is N).P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) e5 B1234 b5
  set Δ : EndRough 3 := fun w ↦ endCorePull (Is N).AH (phiProdX (Is N).P (Is N).AH) w - (endPhiA (Is N).P w.1 w.2 + basicPull (Is N).P (phiExt0NX (Is N).P Fm Ah) w)
    with hΔ
  -- the total bound
  set E : ℝ := Ce * (1 / ‖x₀‖ + Scales.mt (Is N).P * (Is N).P.LT + Scales.ε (Is N).P) with hEdef
  have hε : 0 ≤ Scales.ε (Is N).P := by unfold Scales.ε; positivity
  have hEle : C1 / ‖x₀‖ + C2 * (Scales.mt (Is N).P * (Is N).P.gs + Scales.mt (Is N).P ^ 2 * ((Is N).P.gs * ‖x₀‖) ^ 2) +
      C3 * (Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖)) + C4 * Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) +
      C5 * (Scales.mt (Is N).P * (Is N).P.LT + 1 / ‖x₀‖) ≤ E := by
    have m1 : Scales.mt (Is N).P * (Is N).P.gs ≤ Scales.mt (Is N).P * (Is N).P.LT := mul_le_mul_of_nonneg_left (by linarith) hmt
    have m2 : Scales.mt (Is N).P ^ 2 * ((Is N).P.gs * ‖x₀‖) ^ 2 ≤ Scales.mt (Is N).P * (Is N).P.LT := by
      have : Scales.mt (Is N).P ^ 2 * ((Is N).P.gs * ‖x₀‖) ^ 2 = (Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖)) * (Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖)) := by
        ring
      rw [this]
      have a : 0 ≤ Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) := by positivity
      have b : Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) ≤ Scales.mt (Is N).P * (Is N).P.LT := mul_le_mul_of_nonneg_left (by linarith) hmt
      nlinarith
    have m3 : Scales.mt (Is N).P * ((Is N).P.gs * ‖x₀‖) ≤ Scales.mt (Is N).P * (Is N).P.LT := mul_le_mul_of_nonneg_left (by linarith) hmt
    have hq : 0 ≤ 1 / ‖x₀‖ := by positivity
    have hML : 0 ≤ Scales.mt (Is N).P * (Is N).P.LT := by positivity
    rw [hEdef, hCe]
    have t1 : C1 / ‖x₀‖ = C1 * (1 / ‖x₀‖) := by ring
    rw [t1]
    nlinarith [mul_le_mul_of_nonneg_left m1 hC2, mul_le_mul_of_nonneg_left m2 hC2,
      mul_le_mul_of_nonneg_left m3 hC3, mul_le_mul_of_nonneg_left m3 hC4, mul_nonneg hC1 hML, mul_nonneg hC1 hε,
      mul_nonneg hC2 hq, mul_nonneg hC2 hε, mul_nonneg hC3 hq, mul_nonneg hC3 hε, mul_nonneg hC4 hq,
      mul_nonneg hC4 hε, mul_nonneg hC5 hε, mul_nonneg hC2 hML, mul_nonneg hC3 hML, mul_nonneg hC4 hML]
  have BΔ : EndReadU (Is N).P n₀ north x₀ ψ₀ s Δ 3 E := by
    refine X6.endReadU_mono_X6 (Is N).P n₀ north x₀ ψ₀ s _ 3 _ _ ?_ hEle
    refine endReadU_congr_X1 (Is N).P n₀ north x₀ ψ₀ s _ _ 3 _ (fun v _ ↦ ?_) B
    simp only [hΔ]
    abel
  -- the tube condition
  have ht : ∀ w ∈ ball (0 : E7) 1, ghChartW (Is N).P n₀ north x₀ ψ₀ s w ∈ tubeDom (Is N).P := by
    intro w hw
    have hwP : ‖wProj w‖ ≤ 1 := ((prc_wProj_norm_le w).trans (le_of_lt (by simpa using hw)))
    have hb := ghF_sqNorm_bounds (Is N).P (Is N).AH north x₀ ψ₀ s _ hG hwP
    have hz : (Is N).AH.R₁ < sqNorm (ghF (Is N).P north x₀ ψ₀ s (wProj w)) := by
      have := hG.2.1; nlinarith
    refine ⟨by show 0 < sqNorm (ghF (Is N).P north x₀ ψ₀ s (wProj w)); linarith [hz, (Is N).AH.two_lt_R₁], ?_⟩
    have hc : (Is N).P.gs * (Is N).AH.r (Φ w).1.2 < (Is N).P.r1 := (Φ w).2
    rw [hΦe w hw] at hc
    have e : (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s w).2 = (Is N).AH.endMap (ghF (Is N).P north x₀ ψ₀ s (wProj w)) := rfl
    rw [e, (Is N).AH.r_endMap _ hz] at hc
    exact hc
  -- the reading identity
  have hread : ∀ w ∈ ball (0 : E7) 1, s⁻¹ ^ 3 • (chartReading Φ (phiProd (Is N).P (Is N).AH) w - chartReading Λ (phiStd0 (Is N)) w) =
      ghReadW (Is N).P n₀ north x₀ ψ₀ s Δ w := by
    intro w hw
    rw [smul_sub, n4_read_prod (Is N).P (Is N).AH Φ hΦ n₀ north x₀ ψ₀ s _ hG hΦe hw,
      n4_read_std (Is N) Fm Ah hAh.eqA n₀ north x₀ ψ₀ s _ hG Λ hΛ hΛl ht hw, hΔ, n4_ghReadW_sub]
  refine ⟨BΔ.1.congr (fun w hw ↦ hread w hw), fun w hw j hj ↦ ?_⟩
  have hE0 : 0 ≤ E := le_trans (by positivity) hEle
  rw [iteratedFDeriv_congr_open_X1 _ isOpen_ball _ _ hread j w hw]
  exact AtlasCpt16.jets_of_holder hE0 BΔ.2 j hj w hw

end ArrNearN4
end Approx
end EinsteinSmallDiameter
