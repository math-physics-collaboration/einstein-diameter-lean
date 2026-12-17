import EinsteinSmallDiameter.Approx.AtlasEndAux1
import EinsteinSmallDiameter.Approx.Phi1RefReadingBase
import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.AtlasParts

/-!
# Core end chart family: the cover clause

`coreEnd_cover_clause'`: the cover clause of `CoverClause3` for the core end charts, GIVEN the end reading
(`atlasEnd_refPhi`, lemma of `AtlasFamilyLeavesEnd.lean`, passed as the hypothesis `hRef` to avoid an import cycle).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

theorem aend_sqBall_zero (c₀ : ℝ) : sqBall c₀ (0 : E7) = 0 := by
  unfold sqBall; exact smul_zero _

/-- At `v = 0` the `x`-argument is the (unsquashed or squashed) centre. -/
theorem aend_X_zero (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (q : E8) :
    aendX I c₀ B (q, 0) = B.xc + sqBall B.δx (q36 q) := by
  unfold aendX
  simp [aend_sqBall_zero]

/-- On the parameter set and the ball `‖v‖ ≤ c₀`, the family is the raw end chart. -/
theorem aend_Kp_eq {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) {v : E7} (hv : ‖v‖ ≤ c₀) :
    aendP I c₀ B (q, v) = endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) v := by
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB
  obtain ⟨a, b, c, d, -⟩ := hq
  have e1 : sqBall c₀ v = v := acpt_sqBall_eq hc hv
  have e2 : sqBall B.δn (q03 q) = q03 q := acpt_sqBall_eq hδn a
  have e3 : sqBall B.δx (q36 q) = q36 q := acpt_sqBall_eq hδx b
  have e4 : sqIcc 0 (2 * Real.pi) (q 6) = q 6 := acpt_sqIcc_eq (by positivity) c
  have e5 : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hlt d
  unfold aendP aendN aendX aendΨ aendS
  simp only [e1, e2, e3, e4, e5]
  rfl

/-- `s ≤ g_s|x₀|` for the centre of a parameter. -/
theorem aend_Kp_s_le {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) : q 7 ≤ I.P.gs * ‖B.xc + q36 q‖ := by
  have hg := I.P.gs_pos
  have hR1 := I.AH.two_lt_R₁
  have hB' := hB
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -, hx, -⟩ := hB'
  obtain ⟨a, b, c, d, hρ⟩ := hq
  have e3 : sqBall B.δx (q36 q) = q36 q := acpt_sqBall_eq hδx b
  have hm := aend_X_mem hB (q, 0)
  have hX := aend_X_zero I c₀ B q
  rw [e3] at hX
  have hx1 := (hx _ hm).1
  rw [hX] at hx1
  have hrad : I.rM (coreEndPsi I c₀ B q 0) = I.P.gs * ‖B.xc + q36 q‖ := by
    have h1 : I.rM (coreEndPsi I c₀ B q 0) = I.P.gs * I.AH.r (aendF I c₀ B (q, 0)).1.2 :=
      coreMap_radius I B.F _
    have h2 : (aendF I c₀ B (q, 0)).1.2 = (aendP I c₀ B (q, 0)).2 := by rw [aendF_val hB]
    rw [h1, h2, aend_radius hB, hX]
  have hρ' : q 7 = min (max (I.P.gs * ‖B.xc + q36 q‖) I.P.gs) (Scales.Lb I.P) := by
    rw [hρ]; unfold rhoI; rw [hrad]
  calc q 7 ≤ max (I.P.gs * ‖B.xc + q36 q‖) I.P.gs := hρ'.le.trans (min_le_left _ _)
    _ = I.P.gs * ‖B.xc + q36 q‖ := max_eq_left (by nlinarith)


/-- On the parameter set and the ball `‖v‖ ≤ c₀`: `x = x₀ + κ ghX3 (wProj v)`. -/
theorem aend_Kp_X {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) {v : E7} (hv : ‖v‖ ≤ c₀) :
    aendX I c₀ B (q, v) = (B.xc + q36 q) + ghκ I.P (q 7) • ghX3 (wProj v) := by
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB
  obtain ⟨a, b, c, d, -⟩ := hq
  have e1 : sqBall c₀ v = v := acpt_sqBall_eq hc hv
  have e3 : sqBall B.δx (q36 q) = q36 q := acpt_sqBall_eq hδx b
  have e5 : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hlt d
  unfold aendX aendS
  simp only [e1, e3, e5]

theorem aend_Kp_X_norm {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) {v : E7} (hv : ‖v‖ ≤ c₀) (hc1 : c₀ ≤ 1) :
    7 / 8 * ‖B.xc + q36 q‖ ≤ ‖aendX I c₀ B (q, v)‖ := by
  have hg := I.P.gs_pos
  have hs := aend_Kp_s_le hB hq
  have hs0 : 0 < q 7 := by
    exact lt_of_lt_of_le hB.2.2.2.1 hq.2.2.2.1.1
  rw [aend_Kp_X hB hq hv]
  have hκ : ghκ I.P (q 7) ≤ ‖B.xc + q36 q‖ / 8 := by
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 ≤ ghκ I.P (q 7) := by unfold ghκ; positivity
  have hw : ‖ghX3 (wProj v)‖ ≤ 1 := (norm_ghX3_le_X1 _).trans ((prc_wProj_norm_le v).trans (hv.trans hc1))
  have h1 : ‖ghκ I.P (q 7) • ghX3 (wProj v)‖ ≤ ‖B.xc + q36 q‖ / 8 := by
    rw [norm_smul, Real.norm_of_nonneg hκ0]
    calc _ ≤ ghκ I.P (q 7) * 1 := by gcongr
      _ ≤ _ := by linarith
  have h2 : ‖B.xc + q36 q + ghκ I.P (q 7) • ghX3 (wProj v)‖ ≥ ‖B.xc + q36 q‖ - ‖ghκ I.P (q 7) • ghX3 (wProj v)‖ := by
    have := norm_sub_norm_le (B.xc + q36 q) (-(ghκ I.P (q 7) • ghX3 (wProj v)))
    simpa [sub_eq_add_neg] using this
  linarith

/-- **`coreEnd_cover_clause'`** (given the end reading `hRef`, with `c₀ ≤ 1`). -/
theorem coreEnd_cover_clause_of_ref (hI : FamilyScales Is) (Sf : SolFamily Is) {A₀ : ℝ} (hA : 0 < A₀)
    (hRef : ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), AEndPt (Is N) north x₀ s →
      RefPhi (phiProdX (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s A₀)
    {c₀ : ℝ} (hc1 : c₀ ≤ 1) (k : ℕ) (B : CoreEndPiece (Is (k + Sf.N₀)))
    (hB : CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B) {q : E8} (hq : q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B) :
    CoverClause3 hI Sf k c₀ A₀ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) := by
  right
  have hB' := hB
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, hr2, hx, hreg⟩ := hB'
  have hrc : 0 < Scales.rc (Is (k + Sf.N₀)).P := by unfold Scales.rc; exact div_pos (Is (k + Sf.N₀)).P.LT_pos (by norm_num)
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v : E7 => aendF (Is (k + Sf.N₀)) c₀ B (q, v)) :=
    (aendF_smooth hB).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hr : ∀ v : E7, (Is (k + Sf.N₀)).AH.r (aendF (Is (k + Sf.N₀)) c₀ B (q, v)).1.2 =
      ‖aendX (Is (k + Sf.N₀)) c₀ B (q, v)‖ := fun v => by
    rw [aendF_val hB]; exact aend_radius hB (q, v)
  have hρeq : (Sf.datum hI k).ρ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.2.symm
  -- the centre
  have hx0 := hx _ (aend_X_mem hB (q, 0))
  rw [aend_X_zero, acpt_sqBall_eq hδx hq.2.1] at hx0
  have hmem0 := aend_X_mem hB (q, 0)
  rw [aend_X_zero, acpt_sqBall_eq hδx hq.2.1] at hmem0
  have hAE : AEndPt (Is (k + Sf.N₀)) B.north (B.xc + q36 q) (q 7) := by
    refine ⟨lt_of_lt_of_le hs1 hq.2.2.2.1.1, aend_Kp_s_le hB hq, hx0.2.1, ?_, hx0.1, hx0.2.2⟩
    rcases hreg with h | h
    · linarith [h _ hmem0]
    · linarith [(h _ hmem0).2]
  have hRP := hRef (k + Sf.N₀) (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) hAE
  set Ech := endChartU (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) with hEch
  have hval : ∀ p ∈ ball (0 : E7) c₀, (aendF (Is (k + Sf.N₀)) c₀ B (q, p)).1 = Ech p := by
    intro p hp
    rw [aendF_val hB]
    exact aend_Kp_eq hB hq (mem_ball_zero_iff.1 hp).le
  have hread : ∀ p ∈ ball (0 : E7) c₀,
      chartReading (fun v : E7 => aendF (Is (k + Sf.N₀)) c₀ B (q, v))
        (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p =
      chartReading Ech (phiProdX (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p := by
    intro p hp
    have h1 : phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH =
        fun q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH =>
          phiProdX (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH q.1 :=
      funext (phiProd_eq_X _ _)
    rw [h1, ← chartReading_val (coreCoverOpens (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) _ _ hΦ p]
    have hev : (Subtype.val ∘ fun v : E7 => aendF (Is (k + Sf.N₀)) c₀ B (q, v)) =ᶠ[nhds p] Ech := by
      filter_upwards [isOpen_ball.mem_nhds hp] with y hy using hval y hy
    unfold chartReading
    rw [hev.mfderiv_eq]
    simp only [Function.comp_apply]
    have hp' := hval p hp
    revert hp'
    generalize (↑(aendF (Is (k + Sf.N₀)) c₀ B (q, p)) : E3 × (Is (k + Sf.N₀)).AH.Y) = y
    intro hp'
    subst hp'
    ext v
    rfl
  refine ⟨B.F, fun v => aendF (Is (k + Sf.N₀)) c₀ B (q, v), hΦ, rfl, ?_, ?_, ?_, ?_⟩
  · rcases hreg with h | h
    · left; intro p _; rw [hr]; exact h _ (aend_X_mem hB (q, p))
    · right; intro p _; rw [hr]
      have := h _ (aend_X_mem hB (q, p))
      exact ⟨this.1, by linarith [this.2]⟩
  · intro p hp
    rw [hρeq, hr]
    have h1 := aend_Kp_X_norm hB hq (mem_ball_zero_iff.1 hp).le hc1
    have h2 := aend_Kp_s_le hB hq
    have h3 : (Is (k + Sf.N₀)).P.gs * (7 / 8 * ‖B.xc + q36 q‖) ≤ (Is (k + Sf.N₀)).P.gs * ‖aendX (Is (k + Sf.N₀)) c₀ B (q, p)‖ :=
      mul_le_mul_of_nonneg_left h1 hg.le
    have h4 := le_max_right (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * ‖aendX (Is (k + Sf.N₀)) c₀ B (q, p)‖)
    have h6 := le_max_left (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * ‖aendX (Is (k + Sf.N₀)) c₀ B (q, p)‖)
    linarith
  · rw [hρeq]
    have hsub : ball (0 : E7) c₀ ⊆ ball 0 1 := ball_subset_ball hc1
    rw [holderENormOn_congr_open 3 0 (g := fun y => (q 7)⁻¹ ^ 3 • chartReading Ech
      (phiProdX (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) y) isOpen_ball
      (fun p hp => by simp only [hread p hp])]
    exact (holderENormOn_mono 3 0 hsub _).trans hRP.2.1
  · intro p hp v
    rw [hρeq]
    have := (hRP.2.2 p (ball_subset_ball hc1 hp)).2 v
    simp only [hread p hp]
    exact this

end Approx
end EinsteinSmallDiameter
