import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.AtlasCptAux2
import EinsteinSmallDiameter.Approx.AtlasCptAux3

/-!
# Core compact chart family: kernel clause

`acpt_radius` (radius of the chart point on the parameter set), `coreCpt_kernel_clause'` (CC5).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_sqIcc_eq_le {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Set.Icc a b) : sqIcc a b s = s := by
  rcases hab.lt_or_eq with h | h
  · exact acpt_sqIcc_eq h hs
  · subst h
    have : s = a := le_antisymm hs.2 hs.1
    subst this
    unfold sqIcc sqBall
    simp [Real.smoothTransition.one_of_one_le]

/-- Squashes are the identity on the parameter set and the ball; the radius of the chart point. -/
theorem acpt_radius (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    (hr : Scales.rc I.P ≤ I.P.r1) {q : E8} (hq : q ∈ coreCptKp I c₀ B) {p : E7} (hp : ‖p‖ < c₀) :
    ‖q37 q + (q 7 / I.P.gs) • v37 p‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs ∧
    I.rM (coreCptPsi I c₀ B q p) = I.P.gs * I.AH.r (cptChartY I B (q37 q + (q 7 / I.P.gs) • v37 p)) := by
  have hok := hB
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2, hz⟩ := hB
  obtain ⟨-, h2, h3, -⟩ := hq
  have hg := I.P.gs_pos
  have hzeq : acptZ I c₀ B (q, p) = q37 q + (q 7 / I.P.gs) • v37 p := by
    unfold acptZ
    simp only
    rw [acpt_sqBall_eq hδz h2, acpt_sqBall_eq hc hp.le, acpt_sqIcc_eq_le hs12 h3]
  have hnorm : ‖q37 q + (q 7 / I.P.gs) • v37 p‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs := by
    have h4 := acpt_norm_v37_le p
    have h5 : 0 ≤ q 7 := by linarith [h3.1, h3.2]
    calc _ ≤ ‖q37 q‖ + ‖(q 7 / I.P.gs) • v37 p‖ := norm_add_le _ _
      _ ≤ B.δz + (q 7 / I.P.gs) * c₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h5 hg.le)]
          gcongr
          exact h4.trans hp.le
      _ ≤ _ := by
          have : q 7 / I.P.gs * c₀ ≤ B.s₂ / I.P.gs * c₀ := by gcongr; exact h3.2
          have h6 : 0 ≤ 4 * c₀ * B.s₂ / I.P.gs := div_nonneg (by nlinarith [mul_pos hc (by linarith : 0 < B.s₂)]) hg.le
          have h7 : B.s₂ / I.P.gs * c₀ ≤ 4 * c₀ * B.s₂ / I.P.gs := by
            rw [div_mul_eq_mul_div]
            apply div_le_div_of_nonneg_right _ hg.le
            nlinarith [mul_pos hc (by linarith : 0 < B.s₂)]
          linarith
  refine ⟨hnorm, ?_⟩
  have hmem := hz _ (mem_closedBall_zero_iff.2 hnorm)
  have hin : (acptN I c₀ B (q, p), cptChartY I B (acptZ I c₀ B (q, p))) ∈ coreCoverOpens I.P I.AH := by
    rw [hzeq]
    exact lt_of_lt_of_le hmem.2.1 hr
  have : coreCptPsi I c₀ B q p = coreMap I B.F ⟨(acptN I c₀ B (q, p), cptChartY I B (acptZ I c₀ B (q, p))), hin⟩ := by
    simp only [coreCptPsi, toCoreCover]
    congr 1
    exact dif_pos hin
  have e := coreMap_radius I B.F ⟨_, hin⟩
  rw [this, e]
  show I.P.gs * I.AH.r (cptChartY I B (acptZ I c₀ B (q, p))) = _
  rw [hzeq]

/-- Control of `r_Y` along a chart ball, uniform over the family (transport along `hY` by `subst`). -/
theorem acpt_up_fam {Is : ℕ → ConstructionInput} (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) {a b : ℝ} (hab : a < b) :
    ∃ ε > 0, ∀ N, ∀ y y' : (Is N).AH.Y, (Is N).AH.r y ≤ a → dist y y' < ε → (Is N).AH.r y' < b := by
  obtain ⟨ε, hε, h⟩ := acpt_eps_up Yc.ah hab
  refine ⟨ε, hε, fun N => ?_⟩
  have hgen : ∀ AH : AtiyahHitchinData, AH = Yc.ah → ∀ y y' : AH.Y, AH.r y ≤ a → dist y y' < ε → AH.r y' < b := by
    intro AH hAH
    subst hAH
    exact h
  exact hgen _ (hY N)

/-- **`coreCpt_kernel_clause'`** (CC5: the fixed package `Yc`, `hY`, is needed to bound the variation of `r_Y`
along the chart ball, `r_Y` being only continuous). -/
theorem coreCpt_kernel_clause' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∀ k (B : CoreCptPiece (Is (k + Sf.N₀))),
      CoreCptPieceOK0 (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        (Sf.datum hI k).r (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 →
        KernelClause hI Sf k c₀ 0 (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  obtain ⟨ε, hε, hup⟩ := acpt_up_fam (Is := Is) Yc hY (a := 3 / 2 * R₁) (b := 2 * R₁) (by linarith)
  refine ⟨ε / (4 * R₁), by positivity, fun c₀ hc₀ Cy k B hB q hq hr => Or.inl fun p hp => ?_⟩
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hRk : (Is (k + Sf.N₀)).P.R = R₁ * (Is (k + Sf.N₀)).P.gs := hR (k + Sf.N₀)
  have hr1 : Scales.rc (Is (k + Sf.N₀)).P ≤ (Is (k + Sf.N₀)).P.r1 := by
    have := hI.r1_eq (k + Sf.N₀)
    have h2 := (Is (k + Sf.N₀)).P.LT_pos
    unfold Scales.rc
    rw [this]; linarith
  have hp' : ‖p‖ < c₀ := mem_ball_zero_iff.1 hp
  obtain ⟨hn1, hr1'⟩ := acpt_radius (Is (k + Sf.N₀)) hB hr1 hq hp'
  obtain ⟨hn0, hr0⟩ := acpt_radius (Is (k + Sf.N₀)) hB hr1 hq (p := 0) (by simpa using hc₀.1)
  -- the bound on the scale
  obtain ⟨-, -, hc7, hc7'⟩ := hq
  have hgsR : (Is (k + Sf.N₀)).P.gs ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 := by
    have := (Is (k + Sf.N₀)).AH.two_lt_R₁
    have h3 := (Is (k + Sf.N₀)).hR
    nlinarith
  have hs7 : q 7 ≤ 3 * (Is (k + Sf.N₀)).P.R / 2 := by
    rw [hc7']
    unfold rhoI
    refine (min_le_left _ _).trans (max_le ?_ hgsR)
    exact hr
  have hv : ‖v37 p‖ ≤ c₀ := (acpt_norm_v37_le p).trans hp'.le
  have hv0 : v37 (0 : E7) = 0 := by
    have := acpt_norm_v37_le (0 : E7)
    rw [norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hz0e : q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 (0 : E7) = q37 q := by rw [hv0]; simp
  rw [hz0e] at hr0 hn0
  have hdist := acpt_dist_le (Is (k + Sf.N₀)) hB hn0 hn1
  have hsub : ‖(q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p) - q37 q‖ ≤ 3 / 2 * R₁ * c₀ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hc7.1, hB.2.2.2.1]) hgs.le)]
    have h5 : q 7 / (Is (k + Sf.N₀)).P.gs ≤ 3 / 2 * R₁ := by
      rw [div_le_iff₀ hgs]; nlinarith
    calc _ ≤ (3 / 2 * R₁) * c₀ := by
          apply mul_le_mul h5 hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs2' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hlt : dist (cptChartY (Is (k + Sf.N₀)) B (q37 q))
      (cptChartY (Is (k + Sf.N₀)) B (q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p)) < ε := by
    refine hdist.trans_lt ?_
    have hc4 : c₀ ≤ ε / (4 * R₁) := hc₀.2
    have : c₀ * (4 * R₁) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hc4
    calc Real.sqrt 2 * ‖(q37 q + (q 7 / (Is (k + Sf.N₀)).P.gs) • v37 p) - q37 q‖
        ≤ (3 / 2) * (3 / 2 * R₁ * c₀) := by
          apply mul_le_mul hs2' hsub (norm_nonneg _) (by norm_num)
      _ < ε := by nlinarith [mul_pos hR₁ hc₀.1]
  have hr0' : (Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q)) ≤ 3 / 2 * R₁ := by
    have h1 : (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (cptChartY (Is (k + Sf.N₀)) B (q37 q)) ≤
        (Is (k + Sf.N₀)).P.gs * (3 / 2 * R₁) := by
      rw [← hr0]
      calc _ ≤ _ := hr
        _ = _ := by rw [hRk]; ring
    exact le_of_mul_le_mul_left h1 hgs
  have hfin := hup (k + Sf.N₀) _ _ hr0' hlt
  show (Is (k + Sf.N₀)).rM _ ≤ _
  rw [hr1', hRk]
  nlinarith

end Approx
end EinsteinSmallDiameter
