import EinsteinSmallDiameter.Approx.AtlasCptAux15

/-!
# Core compact pieces: `RefPhi` of `φ_prod` in the unit chart of a valid piece

`acpt_piece_refPhi'`: the reading of `φ_prod` in the unit chart (the chart is `gChart`, i.e. `rawChart`
with the SAME centre `n₀` in the `ℝ³`-part and in `chartT`): for every valid piece and parameter `q` of the compact set, the
unit chart `y ↦ (n₀ · nScale(s' Pm-free) , cptChartY(σ + (s'/g_s) wProj y))` at scale `s' = 2c₀ q₇` has the reference reading of `φ_prod`
with a constant depending on `(c₀, Cy)` and the family only.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt17

open Construction Existence AHEndModel Models ShellReduceAux Phi1RR2 CoreFrame AtlasCpt15

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_chart_smoothAt (I : ConstructionInput) (B : CoreCptPiece I) {z : E4}
    (h : B.zc + B.A z ∈ (extChartAt 𝓘₄ B.yc).target) : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (cptChartY I B) z := by
  have h1 : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun z : E4 => B.zc + B.A z) z :=
    (contDiff_const.add B.A.contDiff).contMDiff.contMDiffAt
  have hgc : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ B.yc).symm (B.zc + B.A z) :=
    (contMDiffOn_extChartAt_symm B.yc).contMDiffAt ((isOpen_extChartAt_target B.yc).mem_nhds h)
  exact ContMDiffAt.comp z hgc h1

/-- The open set where the normalised chart is defined. -/
def cptU (I : ConstructionInput) (B : CoreCptPiece I) : Set E4 :=
  {z | B.zc + B.A z ∈ (extChartAt 𝓘₄ B.yc).target}

theorem cptU_open (I : ConstructionInput) (B : CoreCptPiece I) : IsOpen (cptU I B) :=
  (isOpen_extChartAt_target B.yc).preimage (continuous_const.add B.A.continuous)

theorem acpt_chart_smoothOn (I : ConstructionInput) (B : CoreCptPiece I) :
    ContMDiffOn 𝓘₄ 𝓘₄ ∞ (cptChartY I B) (cptU I B) := fun z hz =>
  (acpt_chart_smoothAt I B hz).contMDiffWithinAt

/-- The `Y`-argument of the unit chart stays in the ball where the piece is valid. -/
theorem acpt_piece_zmem (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hok : CoreCptPieceOK0 I c₀ Cy B)
    {q : E8} (hq : q ∈ coreCptKp I c₀ B) (hs : B.s₁ < B.s₂) :
    ‖q37 q‖ + 2 * c₀ * q 7 / I.P.gs ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs ∧
    ∀ p ∈ ball (0 : E7) 1, ‖q37 q + (2 * c₀ * q 7 / I.P.gs) • wProj p‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs := by
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2', hz⟩ := hok
  obtain ⟨-, h2, h3, -⟩ := hq
  have hg : 0 < I.P.gs := I.P.gs_pos
  have hq7 : 0 < q 7 := lt_of_lt_of_le hs1 h3.1
  have hτpos : 0 < 2 * c₀ * q 7 / I.P.gs := by positivity
  have hτs : 2 * c₀ * q 7 / I.P.gs ≤ 4 * c₀ * B.s₂ / I.P.gs := by
    apply div_le_div_of_nonneg_right _ hg.le
    nlinarith [h3.2, mul_pos hc hq7]
  have hστ : ‖q37 q‖ + 2 * c₀ * q 7 / I.P.gs ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs := by linarith
  refine ⟨hστ, fun p hp => ?_⟩
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  calc _ ≤ ‖q37 q‖ + ‖(2 * c₀ * q 7 / I.P.gs) • wProj p‖ := norm_add_le _ _
    _ ≤ ‖q37 q‖ + 2 * c₀ * q 7 / I.P.gs := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
        nlinarith
    _ ≤ _ := hστ

/-- **S2: `RefPhi` of `φ_prod` in the unit chart of a valid piece.** -/
theorem acpt_piece_refPhi' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 8) (Cy : ℝ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (B : CoreCptPiece (Is N)), CoreCptPieceOK (Is N) c₀ Cy B →
      ∀ q ∈ coreCptKp (Is N) c₀ B,
        RefPhi (phiProdX (Is N).P (Is N).AH)
          (gChart (Is N).P (Is N).AH (B.nc + sqBall B.δn (q03 q)) (cptChartY (Is N) B) (sqBall B.δz (q37 q))
            (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7)))
          (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7)) A₀ := by
  obtain ⟨Eb, hEb, hEbN⟩ := cpt_gs_le hI
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  obtain ⟨CY, hCY0, hCY⟩ := jb_ycg_W (max Cy 0) R₁ (le_max_right _ _) hR₁.le
  obtain ⟨A₀, hA₀, hA⟩ := refPhi_gen (Eb * R₁ / 16) CY (by positivity) hCY0
  refine ⟨A₀, hA₀, fun N B hB q hq => ?_⟩
  obtain ⟨hok0, hr, hs, hs2R⟩ := hB
  have hq' := hq
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2', hz⟩ := hok0
  have hok0 : CoreCptPieceOK0 (Is N) c₀ Cy B := ⟨hc, hδn, hδz, hs1, hs12, hs2', hz⟩
  obtain ⟨-, h2, h3, -⟩ := hq
  have hg : 0 < (Is N).P.gs := (Is N).P.gs_pos
  have hsq : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hs h3
  have hσ : sqBall B.δz (q37 q) = q37 q := acpt_sqBall_eq hδz h2
  rw [hsq, hσ]
  have hq7 : 0 < q 7 := lt_of_lt_of_le hs1 h3.1
  have hs'pos : 0 < 2 * c₀ * q 7 := by positivity
  have hτpos : 0 < 2 * c₀ * q 7 / (Is N).P.gs := by positivity
  have hρ : (Is N).P.gs * (2 * c₀ * q 7 / (Is N).P.gs) = 2 * c₀ * q 7 := by field_simp
  have hRN := hR N
  have hsle : 2 * c₀ * q 7 ≤ (Is N).P.gs * R₁ := by
    have h4 : q 7 ≤ 2 * (Is N).P.R := h3.2.trans hs2R
    rw [hRN] at h4
    nlinarith [mul_pos hc hq7, mul_pos hg hR₁]
  have hcb := cpt_c_bound (Is N).P hEb (hEbN N) hs'pos hsle hR₁
  set ϱ := 2 * B.δz + 4 * c₀ * B.s₂ / (Is N).P.gs with hϱ
  obtain ⟨hστ, hzmem⟩ := acpt_piece_zmem (Is N) hok0 hq' hs
  refine hA (Is N).P (Is N).AH _ (cptChartY (Is N) B) (q37 q) _ _ hs'pos hτpos hρ hcb
    (fun p hp => acpt_chart_smoothAt _ B (hz _ (mem_closedBall_zero_iff.2 (hzmem p hp))).1)
    (fun p hp u => ((hz _ (mem_closedBall_zero_iff.2 (hzmem p hp))).2.2.1 u).1) ?_
  intro j
  refine hCY (Is N).AH (cptChartY (Is N) B) (q37 q) _ ϱ (cptU (Is N) B) (cptU_open _ B)
    (acpt_chart_smoothOn _ B) (fun z hz' => (hz z hz').1) hτpos ?_ hστ ?_ j
  · rw [div_le_iff₀ hg]; linarith
  · intro i z hz' j' hj'
    exact ((hz z hz').2.2.2 i j' hj').trans (le_max_left _ _)

end AtlasCpt17
end Approx
end EinsteinSmallDiameter
