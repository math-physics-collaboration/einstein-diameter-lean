import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3d
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW3a

/-!
# AtlasModelsCoreReadingCrudeAuxW3e: assembly of `crC_factor`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW3

open Construction Existence Nil Models Construction.AHEndModel CoreReadingA1 CoreReadingA2 CoreBaseAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

/-- At the re-centred point the `t`-part of the affine image vanishes. -/
theorem lin_anchor_t (μt μw e : ℝ) (p : E7) : tProj (coRA_lin μt μw e (p - coRA_emb (tProj p))) = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := coRA_lin_coord μt μw e (p - coRA_emb (tProj p))
  have e1 : E7.coord 1 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
  have e2 : E7.coord 2 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
  have e3 : E7.coord 3 (p - coRA_emb (tProj p)) = 0 := by simp [coRA_emb, coRA_tProj_apply]
  ext i
  fin_cases i
  · change E7.coord 1 (coRA_lin μt μw e (p - coRA_emb (tProj p))) = 0
    rw [c1, e1, e3]; simp
  · change E7.coord 2 (coRA_lin μt μw e (p - coRA_emb (tProj p))) = 0
    rw [c2, e2]; simp
  · change E7.coord 3 (coRA_lin μt μw e (p - coRA_emb (tProj p))) = 0
    rw [c3, e3]; simp

theorem coord_le_norm (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this

theorem hf_contDiff (Yc : CoreY) {chartY : Yc.ah.Y → E4 → Yc.ah.Y} (hc1 : ∀ y, ContMDiff 𝓘₄ 𝓘₄ ∞ (chartY y)) (y : Yc.ah.Y) :
    ContDiff ℝ ∞ (fun w : E4 => hHat Yc.ah (Yc.ah.r (chartY y w))) := by
  have := (hHat_r_contMDiff Yc.ah).comp (hc1 y)
  exact contMDiff_iff_contDiff.1 this

set_option maxHeartbeats 1600000 in
/-- **`crC_factor`.** Statement as the lemma CR3b of `AtlasModelsCoreReadingCrudeAux2`. -/
theorem crC_factor_pf (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (Cy : ℝ) :
    ∃ Cf : ℝ, 1 ≤ Cf ∧ ∀ (Sf : SolFamily Is) (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      (∀ y, ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
        ‖iteratedFDeriv ℝ j (fun w => hHat Yc.ah (Yc.ah.r (chartY y w))) w‖ ≤ Cy) →
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → coK hI Sf k F q * R < 1 →
      ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R → ∀ p ∈ ball (0 : E7) (1 / 2),
      ∃ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ se : ℝ) (L : E7 →L[ℝ] E7) (c : E7) (pw : E7 → E7),
        CrEndPt (Is (k + Sf.N₀)) north x₀ se ∧
        se = crTheta Yc.ah *
          (Sf.datum hI k).ρ (coPsiC hI Sf Yc hY k F q R (t₀ + tProj p) (chartY y (wProj p))) ∧
        ContDiff ℝ ∞ pw ∧ pw (L p + c) = 0 ∧
        (∀ i, 1 ≤ i → i ≤ 3 → ∀ u : E7, ‖wProj u‖ < 1 → ‖iteratedFDeriv ℝ i pw u‖ ≤ Cf) ∧
        (∀ u : E7, wProj (L u + c) = wProj u) ∧
        ‖L‖ ≤ Cf * (R + 1) ^ 2 ∧
        ‖(pullCLM ((se / coS hI Sf k F q) • L) : Alt 3 →L[ℝ] Alt 3)‖ ≤ Cf * (R + 1) ∧
        ∀ q' : E7, ‖pw (L q' + c)‖ ≤ 1 →
          coPhiHatC hI Sf Yc hY k F q R chartY t₀ y q' =
            crEnd (Is (k + Sf.N₀)) q n₀ north x₀ ψ₀ se (pw (L q' + c)) := by
  have h2 := Yc.ah.two_lt_R₁
  have hθ0 : 0 < crTheta Yc.ah := by unfold crTheta; positivity
  have hθle : crTheta Yc.ah ≤ 1 / 32 := by
    unfold crTheta
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCf0 : 0 ≤ 8 * |Cy| / (crTheta Yc.ah * (Yc.ah.R₁ + 1)) := by positivity
  refine ⟨17 + 8 * |Cy| / (crTheta Yc.ah * (Yc.ah.R₁ + 1)), by linarith, ?_⟩
  intro Sf chartY hc hc4 k F q hq R hR hκ t₀ ht₀ y hy p hp
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hR4 : 4 < R := by unfold modelRlo at hR; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hq hR hκ
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hq]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam1 : 1 ≤ 1 / (coK hI Sf k F q * R) := (one_lt_one_div (mul_pos hKpos hR0) hκ).le
  have hs0 : 0 < coS hI Sf k F q := by
    rw [coS_eq hI Sf k F q hq]
    exact mul_pos hg (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hsLT : coS hI Sf k F q ≤ (Is (k + Sf.N₀)).P.LT / 32 := hq
  have hr1 : (Is (k + Sf.N₀)).P.r1 = (Is (k + Sf.N₀)).P.LT / 4 := hI.r1_eq _
  have hr' : Yc.ah.r (chartY y (wProj p)) ≤ R + 1 := by
    have := (abs_le.1 (hc.2.2.2.2.1 y (wProj p))).2
    linarith
  obtain ⟨hb1, hb2⟩ := crude_gs_bound hI Sf Yc k F q hq hR hκ hr'
  have hrho := coC_rho hI Sf Yc hY k F q hq hR hκ (t₀ + tProj p) (chartY y (wProj p)) hr'
  have hp_ge : Yc.ah.R₁ + 1 ≤ hHat Yc.ah (Yc.ah.r (chartY y (wProj p))) := hHat_ge _ _
  have hp_le : hHat Yc.ah (Yc.ah.r (chartY y (wProj p))) ≤ R + 1 :=
    (hHat_le _ _).trans (max_le hr' (by unfold modelRlo at hR; linarith))
  -- abbreviations
  generalize hlamEq : 1 / (coK hI Sf k F q * R) = lam at *
  generalize hsEq : coS hI Sf k F q = s at *
  generalize hhEq : hHat Yc.ah (Yc.ah.r (chartY y (wProj p))) = hp0 at *
  generalize hzEq : coZ Sf Yc hY k q = z at *
  have hp0pos : 0 < hp0 := by linarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨se, hse⟩ : ∃ se, se = crTheta Yc.ah *
      (Sf.datum hI k).ρ (coPsiC hI Sf Yc hY k F q R (t₀ + tProj p) (chartY y (wProj p))) := ⟨_, rfl⟩
  have hse_eq : se = crTheta Yc.ah * ((Is (k + Sf.N₀)).P.gs * (lam * hp0)) := by rw [hse, hrho]
  have hse_s : se = crTheta Yc.ah * (s * (hp0 / R)) := by rw [hse_eq, hb1]
  have hse0 : 0 < se := by rw [hse_s]; positivity
  -- the data
  set θ := crTheta Yc.ah with hθ
  set τ := tProj p with hτ
  set e : ℝ := s * (t₀ + τ) 1 * (Is (k + Sf.N₀)).P.LT / ((Is (k + Sf.N₀)).P.L2 * (Is (k + Sf.N₀)).P.L3) with he
  set A : ℝ := 8 / (θ * hp0) with hA
  set xh : E4 := embX3 ((sqNorm z)⁻¹ • ghX0 z) with hxh
  set hf : E4 → ℝ := fun w => hHat Yc.ah (Yc.ah.r (chartY y w)) with hhf
  have hhf0 : hf (wProj p) = hp0 := hhEq
  have hxn : ‖xh‖ ≤ 1 := by
    rw [hxh, norm_embX3, norm_smul, norm_ghX0, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hzpos),
      inv_mul_cancel₀ hzpos.ne']
  have hx0n : ‖(lam * hp0 / sqNorm z) • ghX0 z‖ = lam * hp0 := by
    rw [norm_smul, norm_ghX0, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hsse : s / se ≤ 16 * R := by
    rw [div_le_iff₀ hse0, hse_s, hθ]
    unfold crTheta
    have h1 : 1 ≤ 2 * hp0 / (Yc.ah.R₁ + 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    have e1 : 16 * R * (1 / (8 * (Yc.ah.R₁ + 2)) * (s * (hp0 / R))) = s * (2 * hp0 / (Yc.ah.R₁ + 2)) := by
      field_simp; ring
    rw [e1]; nlinarith
  have hσ1 : se / s ≤ 1 := by
    rw [div_le_one hs0, hse_s]
    have : hp0 / R ≤ 5 / 4 := by rw [div_le_iff₀ hR0]; linarith
    have : s * (hp0 / R) ≤ s * (5 / 4) := by gcongr
    nlinarith
  have hσ0 : 0 ≤ se / s := by positivity
  have hσμ : se / s * (s / se) = 1 := by field_simp
  have hτn : ‖τ‖ ≤ 1 / 2 := by
    have := coRA_tProj_norm_le p
    rw [mem_ball_zero_iff] at hp
    linarith
  have he_t : |(t₀ + τ) 1| ≤ R + 1 := by
    refine (coord_le_norm _ 1).trans ?_
    refine (norm_add_le _ _).trans ?_
    linarith
  have he_b : |e| ≤ (R + 1) / 512 := crC_e_bound (Is (k + Sf.N₀)).P hs0.le hsLT he_t
  have hLeq : ∀ q' : E7, coRA_lin (s / se) 1 e q' + -(coRA_lin (s / se) 1 e (coRA_emb τ)) =
      coRA_lin (s / se) 1 e (q' - coRA_emb τ) := by
    intro q'; rw [map_sub, sub_eq_add_neg]
  have hwL : ∀ u : E7, wProj (coRA_lin (s / se) 1 e u + -(coRA_lin (s / se) 1 e (coRA_emb τ))) = wProj u := by
    intro u
    rw [map_add, map_neg, coRA_wProj_lin, coRA_wProj_lin, coRA_wProj_emb, smul_zero, neg_zero, add_zero, one_smul]
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ)), ghN0 z, (lam * hp0 / sqNorm z) • ghX0 z, ghψ0 z, se,
    coRA_lin (s / se) 1 e, -(coRA_lin (s / se) 1 e (coRA_emb τ)), crPw hf A hp0 xh, ?_, hse,
    crPw_contDiff (hf_contDiff Yc hc.1 y) A hp0 xh, ?_, ?_, hwL, ?_, ?_, ?_⟩
  · -- CrEndPt
    have hc : 0 < lam * hp0 / sqNorm z := by positivity
    have hx2 : ((lam * hp0 / sqNorm z) • ghX0 z) 2 = (lam * hp0 / sqNorm z) * ghX0 z 2 := rfl
    have hspec := ghN0_spec z
    refine ⟨hse0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx0n, hse_eq, hY (k + Sf.N₀)]
    · rw [hx0n, hY (k + Sf.N₀)]; nlinarith
    · rw [hx0n, hr1]; linarith
    · unfold Scales.rc; rw [hx0n]; linarith
    · rw [hx0n]
      by_cases hN : ghN0 z = true
      · rw [hN] at hspec ⊢
        simp only [ite_true] at hspec ⊢
        rw [hx2]; nlinarith [mul_nonneg hc.le hspec]
      · have hN' : ghN0 z = false := by simpa using hN
        rw [hN'] at hspec ⊢
        simp only [Bool.false_eq_true, ite_false] at hspec ⊢
        rw [hx2]; nlinarith [mul_nonneg hc.le (neg_nonneg.2 hspec)]
  · -- pw (L p + c) = 0
    have h0 : coRA_emb (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; fin_cases i <;> simp [coRA_emb]
    have h1 : embT (coRA_lin (s / se) 1 e p + -(coRA_lin (s / se) 1 e (coRA_emb τ))) = 0 := by
      rw [embT_eq, hLeq, hτ, lin_anchor_t, h0]
    unfold crPw
    rw [h1, hwL p, hhf0, sub_self, mul_zero, zero_smul, map_zero, add_zero]
  · -- jets
    intro i hi1 hi3 u hu
    refine (crPw_jets (hf_contDiff Yc hc.1 y) (C0 := Cy) (fun j h1 h3 w hw => hc4 y j h1 h3 w hw) A hp0 xh hxn hi1 hi3
      u hu).trans ?_
    have hAle : A ≤ 8 / (θ * (Yc.ah.R₁ + 1)) := by
      rw [hA]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    rw [abs_of_pos hA0]
    have h1 : A * Cy ≤ A * |Cy| := mul_le_mul_of_nonneg_left (le_abs_self _) hA0.le
    have h2' : A * |Cy| ≤ 8 / (θ * (Yc.ah.R₁ + 1)) * |Cy| := by gcongr
    have h3 : 8 / (θ * (Yc.ah.R₁ + 1)) * |Cy| = 8 * |Cy| / (θ * (Yc.ah.R₁ + 1)) := by ring
    linarith
  · -- ‖L‖
    refine (coRA_lin_norm _ _ _).trans ?_
    have hμ0 : 0 < s / se := by positivity
    have hCf : 0 ≤ 8 * |Cy| / (θ * (Yc.ah.R₁ + 1)) := by positivity
    refine max_le ?_ ?_
    · rw [abs_one]; nlinarith [sq_nonneg (R + 1)]
    · rw [abs_of_pos hμ0]
      have h1 : s / se * (1 + |e|) ≤ 16 * R * (1 + (R + 1) / 512) := by gcongr
      have h2' : 16 * R * (1 + (R + 1) / 512) ≤ 17 * (R + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (R + 1)]
  · -- pull-back
    refine (crC_pull_bound (s / se) (se / s) e hσμ hσ0 hσ1).trans ?_
    have hCf : 0 ≤ 8 * |Cy| / (θ * (Yc.ah.R₁ + 1)) := by positivity
    nlinarith
  · -- the factorisation
    intro q' hq'
    have hκA : ghκ (Is (k + Sf.N₀)).P se * A = lam := by
      unfold ghκ
      rw [hse_eq, hA]
      have : θ ≠ 0 := hθ0.ne'
      field_simp
    have h'pos : 0 < hf (wProj q') := by
      have := hHat_ge Yc.ah (Yc.ah.r (chartY y (wProj q')))
      show 0 < hHat Yc.ah (Yc.ah.r (chartY y (wProj q')))
      linarith
    unfold coPhiHatC crEnd
    rw [hsEq, hzEq, hlamEq]
    rw [acpt_sqBall_eq one_pos hq']
    congr 1
    refine Prod.ext ?_ ?_
    · show nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + tProj q')) = nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ)) +
        chartT (Is (k + Sf.N₀)).P (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ))) se
          (crPw hf A hp0 xh (coRA_lin (s / se) 1 e q' + -(coRA_lin (s / se) 1 e (coRA_emb τ))))
      have hct : chartT (Is (k + Sf.N₀)).P (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ))) se
          (crPw hf A hp0 xh (coRA_lin (s / se) 1 e q' + -(coRA_lin (s / se) 1 e (coRA_emb τ)))) =
          chartT (Is (k + Sf.N₀)).P (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P s (t₀ + τ))) se
            (coRA_lin (s / se) 1 e q' + -(coRA_lin (s / se) 1 e (coRA_emb τ))) := by
        unfold chartT
        simp only [ContinuousLinearMap.comp_apply, tProj_crPw]
      rw [hct, hLeq]
      exact crC_Npart (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH q.1.2 q.1.1 s se hse0.ne' t₀ τ q'
    · show ycast (hY (k + Sf.N₀)).symm (yCollapse Yc.ah z lam (chartY y (wProj q'))) =
        (Is (k + Sf.N₀)).AH.endMap (ghF (Is (k + Sf.N₀)).P (ghN0 z) ((lam * hp0 / sqNorm z) • ghX0 z) (ghψ0 z) se
          (wProj (crPw hf A hp0 xh (coRA_lin (s / se) 1 e q' + -(coRA_lin (s / se) 1 e (coRA_emb τ))))))
      rw [wProj_crPw, hwL q']
      rw [crC_Ypart (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH z hzpos lam hp0 (hf (wProj q')) A se hlam0 hp0pos h'pos hκA]
      unfold yCollapse yRay
      exact ycast_endMap _ _

end CrudeW3
end Approx
end EinsteinSmallDiameter
