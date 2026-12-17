import EinsteinSmallDiameter.Approx.AtlasCptAux23
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1

/-!
# Core compact pieces: the cover clause `coreCpt_cover_clause`

`coreCpt_cover_clause'` has the statement of the lemma `coreCpt_cover_clause` of `AtlasFamilyLeavesCpt.lean`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt24

open Construction Existence AHEndModel Models Phi1RR2 AtlasCpt15 AtlasCpt16 AtlasCpt17 AtlasCpt18 AtlasCpt19 AtlasCpt20
  AtlasCpt21 AtlasCpt22 AtlasCpt23

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

theorem coreCpt_cover_clause' (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        CoverClause3 hI Sf k c₀ A₀ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨cR, hcR, hrho⟩ := acpt_rho hI Sf Yc hY
  refine ⟨min (1 / 8) cR, lt_min (by norm_num) hcR, fun c₀ hc₀ Cy => ?_⟩
  have hc0 : 0 < c₀ := hc₀.1
  have hc8 : c₀ ≤ 1 / 8 := hc₀.2.trans (min_le_left _ _)
  have hcR' : c₀ ∈ Set.Ioc 0 cR := ⟨hc0, hc₀.2.trans (min_le_right _ _)⟩
  obtain ⟨A₁, hA₁, hU⟩ := acpt_unit_refPhi hI c₀ hc0 hc8 Cy
  set lam : ℝ := (2 * c₀)⁻¹ with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, one_le_inv₀ (by positivity)]; linarith
  have hlampos : 0 < lam := by positivity
  have hlc : lam * c₀ = 1 / 2 := by rw [hlam]; field_simp
  refine ⟨lam ^ 3 * A₁, by positivity, fun k B hB q hq => ?_⟩
  right
  have hU' := hU (k + Sf.N₀) B hB q hq
  have hρ : (Sf.datum hI k).ρ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.symm
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.1.2.2.2.1 hq.2.2.1.1
  have hsm := acpt_Phi_smooth (Is (k + Sf.N₀)) hB.1 hB.2.1 hB.2.2.1 hc0 (by linarith : c₀ ≤ 2 * c₀) q
  refine ⟨B.F, fun v => toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q (sqBall c₀ v)),
    hsm, funext fun v => coreCptPsi_eq_raw _ c₀ B q v, Or.inl fun p hp => ?_, fun p hp => ?_, ?_, ?_⟩
  · have := acpt_Phi_val (Is (k + Sf.N₀)) hB.1 hB.2.1 hB.2.2.1 hc0 (by linarith) q p
    rw [this.1]
    exact this.2
  · have hpc : ‖p‖ < c₀ := mem_ball_zero_iff.1 hp
    have hp2 : ‖p‖ < 2 * c₀ := by linarith
    obtain ⟨-, hrh, hlow, -⟩ := hrho c₀ hcR' Cy k B hB q hq p hp2
    have hg := (Is (k + Sf.N₀)).P.gs_pos
    have h1 := (acpt_Phi_val (Is (k + Sf.N₀)) hB.1 hB.2.1 hB.2.2.1 hc0 (by linarith) q p).1
    have h2 : (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q (sqBall c₀ p))).1.2 =
        cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p) := by
      rw [h1]
      show cptChartY (Is (k + Sf.N₀)) B (sqBall B.δz (q37 q) +
        (sqIcc B.s₁ B.s₂ (q 7) / (Is (k + Sf.N₀)).P.gs) • v37 (sqBall c₀ p)) = _
      rw [acpt_sqBall_eq hc0 hpc.le, acpt_sqBall_eq hB.1.2.2.1 hq.2.1, acpt_sqIcc_eq hB.2.2.1 hq.2.2.1]
    show (Sf.datum hI k).ρ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) ≤ 2 * max (Is (k + Sf.N₀)).P.gs
      ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r
        (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q (sqBall c₀ p))).1.2)
    rw [hρ, h2]
    have hm : max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r
        (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p))) =
        (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r
          (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p))) 1 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_one, max_comm]
    rw [hm, ← hrh]
    linarith
  · set Fu : E7 → Alt 3 := fun y => (2 * c₀ * q 7)⁻¹ ^ 3 • chartReading
      (fun y => coreCptRaw (Is (k + Sf.N₀)) B q ((2 * c₀) • y)) (phiProdX (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) y
      with hFu
    have hcongr : holderENormOn 3 0 (ball (0 : E7) c₀) (fun p => ((Sf.datum hI k).ρ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0))⁻¹ ^ 3 •
        chartReading (fun v => toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q (sqBall c₀ v)))
          (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) =
        holderENormOn 3 0 (ball (0 : E7) c₀) (fun p => Fu (lam • p)) :=
      holderENormOn_congr_X1 3 _ isOpen_ball _ _ (fun v hv => by
        rw [hρ]; exact acpt_cover_reading hI hc0 hc8 _ hB hq (mem_ball_zero_iff.1 hv))
    rw [hcongr]
    have hmax : max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) = lam ^ 3 := by
      have : lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)) = lam ^ 3 := by
        simp [Real.rpow_natCast]
      rw [this]
      exact max_eq_right (one_le_pow₀ hlam1)
    calc holderENormOn 3 0 (ball (0 : E7) c₀) (fun p => Fu (lam • p)) ≤
        ENNReal.ofReal (max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) *
          holderENormOn 3 0 (ball (0 : E7) (lam * c₀)) Fu := holderENormOn_comp_smul 3 0 hlampos Fu
      _ ≤ ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal A₁ := by
          rw [hmax]
          gcongr
          refine (holderENormOn_mono 3 0 (ball_subset_ball (by rw [hlc]; norm_num)) Fu).trans hU'.2.1
      _ = ENNReal.ofReal (lam ^ 3 * A₁) := (ENNReal.ofReal_mul (by positivity)).symm
  · intro p hp v
    have hpc : ‖p‖ < c₀ := mem_ball_zero_iff.1 hp
    have hmem : lam • p ∈ ball (0 : E7) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hlampos]
      calc lam * ‖p‖ < lam * c₀ := by gcongr
        _ = 1 / 2 := hlc
        _ < 1 := by norm_num
    show (lam ^ 3 * A₁)⁻¹ * ‖v‖ ^ 2 ≤ ‖(frame (((Sf.datum hI k).ρ (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0))⁻¹ ^ 3 •
      chartReading (fun v => toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q (sqBall c₀ v)))
        (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)) v‖ ^ 2
    rw [hρ, acpt_cover_reading hI hc0 hc8 _ hB hq hpc]
    refine le_trans ?_ ((hU'.2.2 (lam • p) hmem).2 v)
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hA₁ ?_) (by positivity)
    exact le_mul_of_one_le_left hA₁.le (one_le_pow₀ hlam1)

end AtlasCpt24
end Approx
end EinsteinSmallDiameter
