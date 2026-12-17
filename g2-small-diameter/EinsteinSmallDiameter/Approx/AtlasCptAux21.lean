import EinsteinSmallDiameter.Approx.AtlasCptAux20
import EinsteinSmallDiameter.Approx.AtlasCptAux3
import EinsteinSmallDiameter.Approx.AtlasCptAux2
import EinsteinSmallDiameter.Approx.Verify

/-!
# Core compact pieces: the scale function `ρ` along the raw chart

For `q` in the parameter set and `‖p‖ < 2c₀`, `ρ(raw p) = g_s max(r_Y(cptChartY(q₃₇ + (q₇/g_s) p₃₇)), 1)` and, for `c₀` below a threshold that
depends only on the fixed package `Yc`, `ρ(x)/2 ≤ ρ(raw p) ≤ 2ρ(x)` with `ρ(x) = q₇`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt21

open Construction Existence Nil AHEndModel Models AtlasCpt20

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

theorem acpt_cont_fam (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ N, ∀ y y' : (Is N).AH.Y, (Is N).AH.r y ≤ a → dist y y' < ε →
      |(Is N).AH.r y' - (Is N).AH.r y| < η := by
  obtain ⟨ε, hε, h⟩ := acpt_eps_cont Yc.ah a hη
  refine ⟨ε, hε, fun N => ?_⟩
  have hgen : ∀ AH : AtiyahHitchinData, AH = Yc.ah → ∀ y y' : AH.Y, AH.r y ≤ a → dist y y' < ε →
      |AH.r y' - AH.r y| < η := by
    intro AH hAH
    subst hAH
    exact h
  exact hgen _ (hY N)

/-- `ρ` at a point of the first core region: `ρ = g_s max(r_Y, 1)`. -/
theorem rhoI_core (hI : FamilyScales Is) (N : ℕ) (F : Fam) (q' : CoreCover (Is N).P (Is N).AH)
    (h : (Is N).P.gs * (Is N).AH.r q'.1.2 < Scales.rc (Is N).P) :
    rhoI (Is N) (coreMap (Is N) F q') = (Is N).P.gs * max ((Is N).AH.r q'.1.2) 1 := by
  have hg := (Is N).P.gs_pos
  have h1 := fam_gs_lt hI N
  have h2 := fam_LT_lt hI N
  have h3 : Scales.rc (Is N).P < Scales.Lb (Is N).P := by
    unfold Scales.rc; linarith [(Is N).P.LT_pos]
  unfold rhoI
  rw [coreMap_radius]
  have e : max ((Is N).P.gs * (Is N).AH.r q'.1.2) (Is N).P.gs = (Is N).P.gs * max ((Is N).AH.r q'.1.2) 1 := by
    rw [mul_max_of_nonneg _ _ hg.le, mul_one]
  rw [e]
  refine min_eq_left ?_
  rw [← e]
  exact max_le (by linarith) (by linarith)

theorem acpt_rho (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Ioc 0 cC, ∀ Cy : ℝ, ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B, ∀ p : E7, ‖p‖ < 2 * c₀ →
        ‖q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p‖ ≤
            2 * B.δz + 4 * c₀ * B.s₂ / (Is (k + Sf.N₀)).P.gs ∧
        rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) B.F (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q p))) =
          (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p))) 1 ∧
        q 7 / 2 ≤ rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) B.F (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q p))) ∧
        rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) B.F (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q p))) ≤ 2 * q 7 := by
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  obtain ⟨ε, hε, hcont⟩ := acpt_cont_fam (Is := Is) Yc hY (2 * R₁) (η := 1 / 2) (by norm_num)
  refine ⟨ε / (7 * R₁), by positivity, fun c₀ hc₀ Cy k B hB q hq p hp => ?_⟩
  obtain ⟨hok0, hr1, hs, hs2R⟩ := hB
  have hok := hok0
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2', hz⟩ := hok0
  obtain ⟨-, h2, h3, h4⟩ := hq
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hRk := hR (k + Sf.N₀)
  have hq7 : 0 < q 7 := lt_of_lt_of_le hs1 h3.1
  have hv : ‖v37 p‖ ≤ 2 * c₀ := (acpt_norm_v37_le p).trans hp.le
  have hv0 : v37 (0 : E7) = 0 := by
    have := acpt_norm_v37_le (0 : E7)
    rw [norm_zero] at this
    exact norm_le_zero_iff.1 this
  -- the `E4`-arguments
  have hzn : ∀ p : E7, ‖p‖ < 2 * c₀ → ‖q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p‖ ≤
      2 * B.δz + 4 * c₀ * B.s₂ / (Is (k + Sf.N₀)).P.gs := by
    intro p hp
    have hv' : ‖v37 p‖ ≤ 2 * c₀ := (acpt_norm_v37_le p).trans hp.le
    calc _ ≤ ‖q37 q‖ + ‖(q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p‖ := norm_add_le _ _
      _ ≤ B.δz + (q 7 / (Is (k + Sf.N₀)).P.gs) * (2 * c₀) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq7.le hg.le)]
          gcongr
      _ ≤ _ := by
          have : q 7 / (Is (k + Sf.N₀)).P.gs * (2 * c₀) ≤ 4 * c₀ * B.s₂ / (Is (k + Sf.N₀)).P.gs + B.δz := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hg]
            have h5 : 4 * c₀ * B.s₂ / (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).P.gs = 4 * c₀ * B.s₂ := by
              field_simp
            nlinarith [h3.2, mul_pos hc hq7, mul_pos hδz hg]
          linarith
  have hsqs : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hs h3
  have hsqz : sqBall B.δz (q37 q) = q37 q := acpt_sqBall_eq hδz h2
  -- ρ at a chart point
  have hrho : ∀ p : E7, ‖p‖ < 2 * c₀ →
      rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) B.F (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q p))) =
        (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p))) 1 := by
    intro p hp
    have hzm := hz _ (mem_closedBall_zero_iff.2 (hzn p hp))
    have hin : (nMul (B.nc + sqBall B.δn (q03 q)) (nScale (Is (k + Sf.N₀)).P (sqIcc B.s₁ B.s₂ (q 7)) (v03 p)),
        cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p)) ∈
        coreCoverOpens (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH := by
      refine lt_of_lt_of_le hzm.2.1 hr1
    have e : toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q p) = ⟨_, hin⟩ := by
      unfold coreCptRaw toCoreCover
      rw [hsqs, hsqz]
      exact dif_pos hin
    rw [e]
    exact rhoI_core hI (k + Sf.N₀) B.F ⟨_, hin⟩ hzm.2.1
  refine ⟨hzn p hp, hrho p hp, ?_⟩
  -- the base point
  have h0 : q 7 = (Is (k + Sf.N₀)).P.gs *
      max ((Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q))) 1 := by
    have hp0 : ‖(0 : E7)‖ < 2 * c₀ := by simpa using hc
    have := hrho 0 hp0
    rw [hv0] at this
    simp only [smul_zero, add_zero] at this
    have hx : coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0 =
        coreMap (Is (k + Sf.N₀)) B.F (toCoreCover (Is (k + Sf.N₀)) B.d (coreCptRaw (Is (k + Sf.N₀)) B q 0)) := by
      rw [coreCptPsi_eq_raw]
      have : sqBall c₀ (0 : E7) = 0 := acpt_sqBall_eq hc (by simpa using hc.le)
      rw [this]
    rw [h4, hx]
    exact this
  have hmax1 : 1 ≤ max ((Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q))) 1 := le_max_right _ _
  have ha0 : (Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q)) ≤ 2 * R₁ := by
    have h5 : q 7 ≤ 2 * (Is (k + Sf.N₀)).P.R := h3.2.trans hs2R
    rw [hRk] at h5
    have h6 : max ((Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q))) 1 ≤ 2 * R₁ := by
      rw [h0] at h5
      nlinarith
    exact (le_max_left _ _).trans h6
  -- the closeness of `r_Y`
  have hdist : dist (cptChartY (Is (k + Sf.N₀)) B (q37 q))
      (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p)) < ε := by
    have h0' : ‖q37 q‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / (Is (k + Sf.N₀)).P.gs := by
      have := hzn 0 (by simpa using hc)
      rw [hv0] at this
      simpa using this
    have hd := acpt_dist_le (Is (k + Sf.N₀)) hok h0' (hzn p hp)
    refine hd.trans_lt ?_
    have hsub : ‖(q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p) - q37 q‖ ≤ 2 * R₁ * (2 * c₀) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq7.le hg.le)]
      have h5 : q 7 / (Is (k + Sf.N₀)).P.gs ≤ 2 * R₁ := by
        rw [div_le_iff₀ hg]
        have := h3.2.trans hs2R
        rw [hRk] at this
        nlinarith
      exact mul_le_mul h5 hv (norm_nonneg _) (by positivity)
    have hs2' : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hc4 : c₀ ≤ ε / (7 * R₁) := hc₀.2
    have : c₀ * (7 * R₁) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hc4
    calc Real.sqrt 2 * ‖(q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p) - q37 q‖
        ≤ (3 / 2) * (2 * R₁ * (2 * c₀)) := mul_le_mul hs2' hsub (norm_nonneg _) (by norm_num)
      _ < ε := by nlinarith [mul_pos hR₁ hc₀.1]
  have hab := hcont (k + Sf.N₀) _ _ ha0 hdist
  set a0 := (Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q)) with ha0def
  set a := (Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p))
    with hadef
  have hmm : |max a 1 - max a0 1| < 1 / 2 := lt_of_le_of_lt (abs_max_sub_max_le_abs a a0 1) (by
    simpa [abs_sub_comm] using hab)
  rw [abs_lt] at hmm
  rw [hrho p hp]
  have hm_lo : max a0 1 / 2 ≤ max a 1 := by linarith [hmm.1]
  have hm_hi : max a 1 ≤ 2 * max a0 1 := by linarith [hmm.2]
  constructor
  · have := mul_le_mul_of_nonneg_left hm_lo hg.le
    linarith [h0]
  · have := mul_le_mul_of_nonneg_left hm_hi hg.le
    linarith [h0]

end AtlasCpt21
end Approx
end EinsteinSmallDiameter
