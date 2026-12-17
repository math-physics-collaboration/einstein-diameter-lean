import EinsteinSmallDiameter.Approx.AtlasBulkRawAux5
import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux8
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux7
import EinsteinSmallDiameter.Approx.AtlasBulkCoverTail

/-!
# Bulk raw chart, auxiliary 6: `AbrCoverHyp` from the general `φ_add` reading

The cover clause states the `φ_add` reading for a general centre/scale/radius (`cvr_phi_gen`). The raw
lemma needs, in addition, that the scaled reading is POSITIVE (the `frame` lower bound is meaningless for a non-positive form:
`frame` is the identity there). `AbrPhiGen` is `cvr_phi_gen` with this extra conjunct (positivity has to be proved
anyway for the metric bound to mean anything). `abr_coverHyp : AbrPhiGen hI hF → AbrCoverHyp hI`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Readings through two charts that agree near `p` agree at `p`. -/
theorem abr_reading_congr {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    {Φ Ψ : E7 → N} {p : E7} (h : Φ =ᶠ[nhds p] Ψ) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ N ℝ k) :
    chartReading Φ om p = chartReading Ψ om p := by
  exact cvr_reading_congr h om

/-- A positive scaled reading through a chart forces the chart differential to be invertible and the pointwise form positive. -/
theorem abr_pos_of_reading {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] {Φ : E7 → N} {p : E7}
    {om : TauCeti.RoughForm 𝓘₇ N ℝ 3} {ρ : ℝ} (hρ : 0 < ρ)
    (h : IsPositive (ρ⁻¹ ^ 3 • chartReading Φ om p)) :
    (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible ∧ IsPositive (atPoint (k := 3) om (Φ p)) := by
  have h2 : IsPositive (pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) om (Φ p))) :=
    pos_of_smul_pos (inv_ne_zero hρ.ne') h
  have hinj := ShellReduceAux5.pullAlt_pos_inj h2
  have hinv := isInv_of_inj _ hinj
  refine ⟨hinv, ?_⟩
  obtain ⟨B0, hB⟩ := hinv
  let B : E7 ≃L[ℝ] E7 := B0
  have e : atPoint (k := 3) om (Φ p) = pullAlt ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) om (Φ p))) := by
    rw [← hB, ← pullAlt_comp, ContinuousLinearEquiv.coe_comp_coe_symm, pullAlt_id]
  rw [e]
  exact csAux_isPositive_pullAlt h2 B.symm


/-- `ρ/2 ≤ r_min` along the chart (`ρ = q 7 = ρ(centre)`, `g_s ≤ r_c`, `c₀ ≤ 1/8`). -/
theorem abr_rmin_half (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (hc8 : c₀ ≤ 1 / 8) (hgs : I.P.gs ≤ Scales.rc I.P) {q : E8} (hq : q ∈ bulkKp I c₀ B) (p : E7)
    (hp : ‖p‖ ≤ 2 * c₀) :
    q 7 / 2 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (bulkCentre I B q) (q 7) p)) := by
  obtain ⟨hsq, hs7⟩ := abx_kp_scale I c₀ B hB hq
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  have hv : ‖v16 p‖ ≤ 2 * c₀ := (abx_v16_norm p).trans hp
  have hq7le : q 7 ≤ max (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q))) I.P.gs := by
    have h1 : q 7 = rhoI I (bulkPsi I c₀ B q 0) := hq.2.2.2
    have h2 : bulkPsi I c₀ B q 0 = bulkMap I (bulkCentre I B q) := by
      unfold bulkPsi
      rw [acpt_sqBall_zero, abr_chartUp_zero]
    rw [h1, h2]
    unfold rhoI
    rw [bulkMap_radius]
    exact min_le_left _ _
  have h1 := abx_rmin_chart I c₀ B hB q (q 7) hs7 p hv
  have hδ0 := hB.2.1
  have h2 := abk_rmin_chart_centre I c₀ B hB q (q 7) hs7 p hv
  rw [abs_of_pos hq7] at h2
  have h3 : q 7 * ‖v16 p‖ ≤ q 7 * (2 * c₀) := by gcongr
  rcases le_total (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q))) I.P.gs with h | h
  · rw [max_eq_right h] at hq7le
    nlinarith
  · rw [max_eq_left h] at hq7le
    nlinarith

/-- **`AbrCoverHyp` from the general `φ_add` reading** (with positivity). -/
theorem abr_coverHyp (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    AbrCoverHyp hI := by
  obtain ⟨cG, AG, NG, hcG, hAG, hG⟩ := cvr_phi_gen hI hF
  obtain ⟨cP, NP, hcP, hP⟩ := abr_phi_pos hI hF
  obtain ⟨Ng, hNg⟩ := ShellBoundsAux.sba_gs_le_rc hI
  refine ⟨⌈max (max NG NP) Ng⌉₊, fun Sf hN => ⟨min (min (cG / 2) (cP / 2)) (1 / 75), by positivity, fun c₀ hc₀ =>
    ⟨6 * AG, by positivity, fun k B hB q hq => ?_⟩⟩⟩
  have hNN : max (max NG NP) Ng ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (max (max NG NP) Ng)
    have h2 : (⌈max (max NG NP) Ng⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hN.trans (Nat.le_add_left _ k)
    linarith
  have hc0 : 0 < c₀ := hc₀.1
  have hc75 : c₀ ≤ 1 / 75 := hc₀.2.trans (min_le_right _ _)
  have hc2G : 2 * c₀ ≤ cG := by linarith [(hc₀.2.trans (min_le_left _ _)).trans (min_le_left _ _)]
  have hc2P : 2 * c₀ ≤ cP := by linarith [(hc₀.2.trans (min_le_left _ _)).trans (min_le_right _ _)]
  have hc2 : 0 < 2 * c₀ := by positivity
  obtain ⟨hsq, hs7⟩ := abx_kp_scale (Is (k + Sf.N₀)) c₀ B hB hq
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  have hq7Lb : q 7 ≤ Scales.Lb (Is (k + Sf.N₀)).P := by rw [hq.2.2.2]; exact min_le_right _ _
  have hmt : Scales.mt (Is (k + Sf.N₀)).P * q 7 ≤ 1 / 2 := by
    have := abx_mt_Lb_le (Is (k + Sf.N₀)).P
    have hm := abx_mt_nonneg (Is (k + Sf.N₀)).P
    nlinarith [mul_le_mul_of_nonneg_left hq7Lb hm]
  have hgs : (Is (k + Sf.N₀)).P.gs ≤ Scales.rc (Is (k + Sf.N₀)).P := hNg _ ((le_max_right _ _).trans hNN)
  set Φr := bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) with hΦr
  have hv : ∀ p ∈ ball (0 : E7) (2 * c₀), ‖p‖ ≤ 2 * c₀ := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hbase : ∀ p ∈ ball (0 : E7) (2 * c₀), toE6 (bulkProj (Is (k + Sf.N₀)).D (Φr p)) =
      abxBase (Is (k + Sf.N₀)).P (q 7) (toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) p := fun p hp =>
    abx_chartUp_base_raw (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p (hv p hp)
  have hrmin : ∀ p ∈ ball (0 : E7) (2 * c₀), toE6.symm (abxBase (Is (k + Sf.N₀)).P (q 7)
      (toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) p) = bulkProj (Is (k + Sf.N₀)).D (Φr p) := fun p hp => by
    rw [← hbase p hp, toE6.symm_apply_apply]
  have hsmooth : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φr (ball 0 (2 * c₀)) := fun p hp => (abx_chart_smoothAt (Is (k + Sf.N₀)) _ _ (w := fun v => v) contDiff_id
      (abx_hdom_raw (Is (k + Sf.N₀)) c₀ B hB q _ hs7 p (hv p hp))).contMDiffWithinAt
  have htau : ∀ y ∈ ball (0 : E7) (2 * c₀), ∀ τ : ℝ, |τ| < 3 → (τ, bulkCentre (Is (k + Sf.N₀)) B q) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (q 7 • v16 y)) :=
    fun y hy τ hτ => abx_hdom_tau (Is (k + Sf.N₀)) c₀ B hB hc75 (abx_mt_s2_le (Is (k + Sf.N₀)) c₀ B hB hq) q (q 7) hs7 y
      ((abx_v16_norm y).trans (hv y hy)) τ hτ
  have hr64 : ∀ p ∈ ball (0 : E7) (2 * c₀), (Is (k + Sf.N₀)).P.LT / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P (q 7) (toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) p)) := fun p hp => by
    rw [hrmin p hp]
    have := abx_rmin_chart (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p ((abx_v16_norm p).trans (hv p hp))
    have h5 := hB.2.1
    have h6 := (Is (k + Sf.N₀)).P.LT_pos
    unfold Scales.rc at this
    linarith
  have hvar : ∀ p ∈ ball (0 : E7) (2 * c₀), q 7 / 2 ≤ varrho (Is (k + Sf.N₀)).P
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P (q 7) (toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) p)) := fun p hp => by
    rw [hrmin p hp]
    unfold varrho
    exact le_min (abr_rmin_half (Is (k + Sf.N₀)) c₀ B hB (by linarith) hgs hq p (hv p hp)) (by linarith)
  have hpos0 := hP (k + Sf.N₀) ((le_max_right _ _).trans ((le_max_left _ _).trans hNN)) (q 7) hq7 hmt
    (bulkCentre (Is (k + Sf.N₀)) B q) hc2 hc2P hsmooth htau hbase hr64 hvar
  obtain ⟨hd, hm⟩ := hG (k + Sf.N₀) ((le_max_left _ _).trans ((le_max_left _ _).trans hNN)) (q 7) hq7 hmt (bulkCentre (Is (k + Sf.N₀)) B q) hc2 hc2G
    hsmooth
    htau hbase hr64 hvar
  -- transfer to `Φ₂`
  set Φ₂ := abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) with hΦ₂
  have hev : ∀ p ∈ ball (0 : E7) (2 * c₀), Φ₂ =ᶠ[nhds p] Φr := fun p hp =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun y hy => abr_phi2_eq (Is (k + Sf.N₀)) c₀ _ _ hc2 (hv y hy)
  have hrd : ∀ p ∈ ball (0 : E7) (2 * c₀), ∀ om : TauCeti.RoughForm 𝓘₇ (BulkCover (Is (k + Sf.N₀)).D) ℝ 3,
      chartReading Φ₂ om p = chartReading Φr om p := fun p hp om => abr_reading_congr (hev p hp) om
  have hposΦ₂ : ∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive ((q 7)⁻¹ ^ 3 • chartReading Φ₂ (phiAdd (Is (k + Sf.N₀))) p) := by
    intro p hp
    rw [hrd p hp]; exact hpos0 p hp
  refine ⟨?_, ?_, hposΦ₂, ?_⟩
  · have hc : holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => (q 7)⁻¹ ^ 3 • chartReading Φ₂ (phiAdd (Is (k + Sf.N₀))) p) =
        holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => (q 7)⁻¹ ^ 3 • chartReading Φr (phiAdd (Is (k + Sf.N₀))) p) :=
      apa_holder_congr 3 0 isOpen_ball fun p hp => by rw [hrd p hp]
    rw [hc]
    refine (cvr_holder3_of_enorm (M := ENNReal.ofReal AG) _ fun j hj x hx => ?_).trans ?_
    · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hd x hx j hj)
    · rw [ENNReal.ofReal_mul (by norm_num)]; simp
  · intro p hp v
    rw [hrd p hp]
    refine le_trans ?_ (hm p hp v)
    have : (6 * AG)⁻¹ ≤ AG⁻¹ := inv_anti₀ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · intro p hp
    exact (abr_pos_of_reading hq7 (hposΦ₂ p hp)).2


/-- **The raw tail lemma** (statement of `AtlasFamilyLeavesBulk.bulk_raw_tail` without the unused `Yc`, `hY`). -/
theorem abr_bulk_raw_tail' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (C : ℝ) (K Kt : ℝ → ℝ)
    (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A, 0 < A ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) raw :=
  abr_bulk_raw_tail hI (abr_coverHyp hI hF) C K Kt Cp

end Approx
end EinsteinSmallDiameter
