import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux8
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux5
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs

/-!
# Bulk cover clause in tail form

`bulk_cover_tail'`: the statement of the lemma `AtlasFamilyLeavesBulk.bulk_cover_tail` (threshold `N₁` before the family
and before `c₀`), from `cvr_phi_gen` applied to the raw chart on `B(0, c₀)` (the squashed chart agrees with it there).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The reading of a form depends only on the germ of the chart. -/
theorem cvr_reading_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} {Φ₁ Φ₂ : E7 → M}
    {x : E7} (h : Φ₁ =ᶠ[nhds x] Φ₂) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) :
    chartReading Φ₁ u x = chartReading Φ₂ u x := by
  have key := h.eq_of_nhds
  unfold chartReading
  rw [h.mfderiv_eq, key]
  rfl

theorem bulk_cover_tail' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cB', A, N₀, hcB', hA1, hphi⟩ := cvr_phi_gen hI hF
  refine ⟨⌈N₀⌉₊, fun Sf hS => ⟨min (1 / 75) cB', lt_min (by norm_num) hcB', fun c₀ hc₀ => ⟨6 * A, by positivity,
    fun k B hB q hq => ?_⟩⟩⟩
  have hN : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hS.trans (Nat.le_add_left _ k)
    linarith
  have hc0 := hB.1
  have hc75 : c₀ ≤ 1 / 75 := hc₀.2.trans (min_le_left _ _)
  have hcB : c₀ ≤ cB' := hc₀.2.trans (min_le_right _ _)
  obtain ⟨hsq, hs7⟩ := abx_kp_scale (Is (k + Sf.N₀)) c₀ B hB hq
  have hρeq : (Sf.datum hI k).ρ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.symm
  have hρp : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  set c := bulkCentre (Is (k + Sf.N₀)) B q with hcdef
  set ρ := q 7 with hρ
  set U : Set E7 := ball 0 c₀ with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ c₀ := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hv16 : ∀ p ∈ U, ‖v16 p‖ ≤ 2 * c₀ := fun p hp =>
    (abx_v16_norm p).trans (by linarith [hn2 p hp])
  set Φr : E7 → BulkCover (Is (k + Sf.N₀)).D := fun p => bulkChartUp (Is (k + Sf.N₀)) c ρ p with hΦr
  set Φs : E7 → BulkCover (Is (k + Sf.N₀)).D := fun p => bulkChartUp (Is (k + Sf.N₀)) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p) with hΦs
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φr p := fun p hp =>
    abx_chart_smoothAt (Is (k + Sf.N₀)) c ρ (w := fun v => v) contDiff_id
      (abx_hdom_raw (Is (k + Sf.N₀)) c₀ B hB q ρ hs7 p (by linarith [hn2 p hp]))
  have hΦM : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φr U := fun p hp => (hΦsm p hp).contMDiffWithinAt
  have hG : ∀ p ∈ U, toE6 (bulkProj (Is (k + Sf.N₀)).D (Φr p)) = abxBase (Is (k + Sf.N₀)).P ρ (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) p := fun p hp =>
    abx_chartUp_base_raw (Is (k + Sf.N₀)) c₀ B hB q ρ hs7 p (by linarith [hn2 p hp])
  have hdomτ : ∀ y ∈ ball (0 : E7) c₀, ∀ τ : ℝ, |τ| < 3 → (τ, c) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (ρ • v16 y)) :=
    fun y hy τ hτ => abx_hdom_tau (Is (k + Sf.N₀)) c₀ B hB hc75 (abx_mt_s2_le (Is (k + Sf.N₀)) c₀ B hB hq) q ρ hs7 y (hv16 y hy) τ hτ
  have hgs : (Is (k + Sf.N₀)).P.gs ≤ Scales.rc (Is (k + Sf.N₀)).P := abx_gs_le_rc (Is (k + Sf.N₀)) (hI.gs_eq _)
  have hrm : ∀ q' ∈ U, (Is (k + Sf.N₀)).P.LT / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (toE6.symm (abxBase (Is (k + Sf.N₀)).P ρ (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) q')) := by
    intro p hp
    rw [← hG p hp, Equiv.symm_apply_apply]
    have := abx_rmin_chart (Is (k + Sf.N₀)) c₀ B hB q ρ hs7 p (hv16 p hp)
    have h8 : Scales.rc (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.LT / 8 := rfl
    have := hB.2.1
    have := (Is (k + Sf.N₀)).P.LT_pos
    show _ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) c ρ p))
    linarith
  have hrcc := abk_rmin_centre_ge (Is (k + Sf.N₀)) c₀ B hB q
  have hρle : ρ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D c) := by
    have h := abx_rhoI_bulk_le (Is (k + Sf.N₀)) hgs c (by linarith [hB.2.1])
    have e : ρ = rhoI (Is (k + Sf.N₀)) (bulkMap (Is (k + Sf.N₀)) c) := by
      rw [hρ, hq.2.2.2, abx_bulkPsi_zero]
    rw [e]; exact h
  have hρLb : ρ ≤ Scales.Lb (Is (k + Sf.N₀)).P := by
    rw [hρ, hq.2.2.2]; exact min_le_right _ _
  have hvr : ∀ q' ∈ U, ρ / 2 ≤ varrho (Is (k + Sf.N₀)).P (toE6.symm (abxBase (Is (k + Sf.N₀)).P ρ (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) q')) := by
    intro p hp
    rw [← hG p hp, Equiv.symm_apply_apply]
    refine le_min ?_ (by linarith)
    have h := abk_rmin_chart_centre (Is (k + Sf.N₀)) c₀ B hB q ρ hs7 p (hv16 p hp)
    have h2 : |ρ| * ‖v16 p‖ ≤ ρ * (1 / 75) := by
      rw [abs_of_pos hρp]
      exact mul_le_mul_of_nonneg_left ((abx_v16_norm p).trans (hn2 p hp |>.trans hc75)) hρp.le
    show _ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) c ρ p))
    nlinarith
  have hmρ : Scales.mt (Is (k + Sf.N₀)).P * ρ ≤ 1 / 2 := abx_mt_q7_le (Is (k + Sf.N₀)) c₀ B hq
  obtain ⟨hjet, hm⟩ := hphi (k + Sf.N₀) hN ρ hρp hmρ c hc0 hcB hΦM hdomτ hG hrm hvr
  -- the squashed chart agrees with the raw chart on the ball
  have hev : ∀ x ∈ U, Φs =ᶠ[nhds x] Φr := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp
    show bulkChartUp (Is (k + Sf.N₀)) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p) = bulkChartUp (Is (k + Sf.N₀)) c ρ p
    rw [hsq, acpt_sqBall_eq hc0 (hn2 p hp)]
  have hread : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φs (phiAdd (Is (k + Sf.N₀))) x = ρ⁻¹ ^ 3 • chartReading Φr (phiAdd (Is (k + Sf.N₀))) x :=
    fun x hx => by rw [cvr_reading_congr (hev x hx) (phiAdd (Is (k + Sf.N₀)))]
  refine Or.inl ⟨Φs, ?_, rfl, ?_, ?_, ?_⟩
  · intro p
    exact abx_chart_smoothAt (Is (k + Sf.N₀)) _ _ (acpt_sqBall_contDiff c₀) (abx_hdom_squash (Is (k + Sf.N₀)) c₀ B hB q p)
  · intro p hp
    have hn : ‖p‖ ≤ c₀ := (mem_ball_zero_iff.1 hp).le
    show _ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p)))
    rw [hsq, acpt_sqBall_eq hc0 hn]
    have h := abx_rmin_chart (Is (k + Sf.N₀)) c₀ B hB q ρ hs7 p (hv16 p hp)
    have := hB.2.1
    linarith
  · rw [hρeq]
    have hcongr : holderENormOn 3 0 U (fun p => ρ⁻¹ ^ 3 • chartReading Φs (phiAdd (Is (k + Sf.N₀))) p) =
        holderENormOn 3 0 U (fun p => ρ⁻¹ ^ 3 • chartReading Φr (phiAdd (Is (k + Sf.N₀))) p) :=
      holderENormOn_congr_open 3 0 isOpen_ball hread
    show holderENormOn 3 0 U (fun p => ρ⁻¹ ^ 3 • chartReading Φs (phiAdd (Is (k + Sf.N₀))) p) ≤ _
    rw [hcongr]
    have := cvr_holder3_of_enorm (s := U) (fun p => ρ⁻¹ ^ 3 • chartReading Φr (phiAdd (Is (k + Sf.N₀))) p)
      (M := ENNReal.ofReal A) (fun j hjj x hx => by
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal (hjet x hx j hjj))
    refine this.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
  · intro p hp v
    rw [hρeq, hread p hp]
    have := hm p hp v
    have h6 : (6 * A)⁻¹ ≤ A⁻¹ := by
      apply inv_anti₀ (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans this

end Approx
end EinsteinSmallDiameter
