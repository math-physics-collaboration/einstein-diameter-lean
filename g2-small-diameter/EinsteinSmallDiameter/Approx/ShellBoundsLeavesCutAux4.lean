import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux2
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd8

/-!
# Jets of `g_s |x₀ + κ ghX3 w|` in the unwrapped end chart

`g_s r_Y ∘ endChartU = g_s ‖x₀ + κ ghX3 (wProj v)‖` on the unit ball, `κ = s/(8g_s)`: its derivatives of order `1..4`
are `≤ s M` with `M` universal (`sblcx_g_jets`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models
open ShellReduceAux Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem wProj_opNorm_le : ‖(wProj : E7 →L[ℝ] E4)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by simpa using prc_wProj_norm_le v)

theorem sblcx_g_jets : ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (s hi : ℝ), GHPt P AH north x₀ s hi →
    ContDiffOn ℝ 4 (fun v : E7 ↦ P.gs * ‖x₀ + ghκ P s • ghX3 (wProj v)‖) (ball 0 1) ∧
    ∀ v ∈ ball (0 : E7) 1, ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      ‖iteratedFDeriv ℝ i (fun v : E7 ↦ P.gs * ‖x₀ + ghκ P s • ghX3 (wProj v)‖) v‖ ≤ s * M := by
  obtain ⟨M0, hM0, hM⟩ := sblcx_jet_norm
  refine ⟨M0, hM0, fun P AH north x₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hgs := P.gs_pos
  have hX1 : 1 < ‖x₀‖ := by have := h.2.1; linarith
  have hX0 : 0 < ‖x₀‖ := by linarith
  set X := ‖x₀‖ with hXdef
  have hκ0 := (ghκ_pos P h.1).le
  have hκ : ghκ P s ≤ X / 8 := by
    have := h.2.2.1
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hgκ : P.gs * ghκ P s = (1 / 8) * s := ghκ_rho P s
  set A₀ : E3 := X⁻¹ • x₀ with hA₀
  have hA₀n : ‖A₀‖ = 1 := by rw [hA₀, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hX0.ne'
  set Lθ : E7 →L[ℝ] E3 := ((X⁻¹ * ghκ P s) • ghX3).comp wProj with hLθ
  have hLθv : ∀ v : E7, ‖Lθ v‖ ≤ (X⁻¹ * ghκ P s) * ‖v‖ := by
    intro v
    simp only [hLθ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ X⁻¹ * ghκ P s)]
    gcongr
    exact (u1_ghX3_norm_le _).trans (prc_wProj_norm_le v)
  have hθ : X⁻¹ * ghκ P s ≤ 1 / 8 := by
    calc X⁻¹ * ghκ P s ≤ X⁻¹ * (X / 8) := by gcongr
      _ = 1 / 8 := by field_simp
  have hLn : ‖Lθ‖ ≤ X⁻¹ * ghκ P s :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hLθv
  have hgeq : (fun v : E7 ↦ P.gs * ‖x₀ + ghκ P s • ghX3 (wProj v)‖) =
      fun v ↦ (P.gs * X) * ‖A₀ + Lθ v‖ := by
    funext v
    have : x₀ + ghκ P s • ghX3 (wProj v) = X • (A₀ + Lθ v) := by
      simp only [hA₀, hLθ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_add, smul_smul]
      rw [mul_inv_cancel₀ hX0.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hX0.ne', one_mul]
    rw [this, norm_smul, Real.norm_of_nonneg hX0.le]
    ring
  -- membership in the annulus
  have hann : ∀ v ∈ ball (0 : E7) 1, 7 / 8 ≤ ‖A₀ + Lθ v‖ ∧ ‖A₀ + Lθ v‖ ≤ 9 / 8 := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have h1 : ‖Lθ v‖ ≤ 1 / 8 := by
      refine (hLθv v).trans ?_
      calc X⁻¹ * ghκ P s * ‖v‖ ≤ 1 / 8 * 1 := by gcongr
        _ = 1 / 8 := by ring
    have h2 := norm_add_le A₀ (Lθ v)
    have h3 := norm_sub_norm_le A₀ (-(Lθ v))
    rw [sub_neg_eq_add, norm_neg] at h3
    constructor <;> linarith
  set V : Set E3 := {u : E3 | A₀ + u ≠ 0} with hV
  have hVo : IsOpen V := isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hf0 : ContDiffOn ℝ 4 (fun u : E3 ↦ ‖A₀ + u‖) V := fun u hu ↦ by
    have hne : A₀ + u ≠ 0 := hu
    exact ((contDiffAt_norm ℝ hne).comp u (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hVL : IsOpen (Lθ ⁻¹' V) := hVo.preimage Lθ.continuous
  have hmem : ∀ v ∈ ball (0 : E7) 1, Lθ v ∈ V := fun v hv ↦ by
    have := (hann v hv).1
    intro h0
    rw [h0, norm_zero] at this
    linarith
  have hsub : ball (0 : E7) 1 ⊆ Lθ ⁻¹' V := fun v hv ↦ hmem v hv
  have hcdN : ContDiffOn ℝ 4 (fun v : E7 ↦ ‖A₀ + Lθ v‖) (ball 0 1) :=
    ((hf0.comp_continuousLinearMap Lθ).mono hsub)
  refine ⟨?_, fun v hv i hi1 hi4 ↦ ?_⟩
  · rw [hgeq]
    exact contDiffOn_const.mul hcdN
  · rw [hgeq]
    have hcd : ContDiffAt ℝ i (fun v : E7 ↦ ‖A₀ + Lθ v‖) v :=
      (hcdN.contDiffAt (isOpen_ball.mem_nhds hv)).of_le (by exact_mod_cast hi4)
    have e1 : (fun v : E7 ↦ (P.gs * X) * ‖A₀ + Lθ v‖) = fun v ↦ (P.gs * X) • ‖A₀ + Lθ v‖ := by
      funext v; simp [smul_eq_mul]
    rw [e1, iteratedFDeriv_const_smul_apply' (a := P.gs * X) hcd, norm_smul]
    -- jets of the norm along the affine map
    have hw := Lθ.iteratedFDerivWithin_comp_right (f := fun u : E3 ↦ ‖A₀ + u‖) hf0 hVo.uniqueDiffOn
      hVL.uniqueDiffOn (x := v) (hmem v hv) (i := i) (by exact_mod_cast hi4)
    rw [iteratedFDerivWithin_of_isOpen _ hVL (hsub hv), iteratedFDerivWithin_of_isOpen _ hVo (hmem v hv)] at hw
    have hw' : iteratedFDeriv ℝ i (fun v : E7 ↦ ‖A₀ + Lθ v‖) v =
        (iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖) (A₀ + Lθ v)).compContinuousLinearMap fun _ ↦ Lθ := by
      rw [← iteratedFDeriv_comp_add_left (f := fun y : E3 ↦ ‖y‖) i A₀ (Lθ v)]
      exact hw
    rw [hw']
    have hb1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖) (A₀ + Lθ v)) (fun _ : Fin i ↦ Lθ)
    have hb2 : ∏ _j : Fin i, ‖Lθ‖ ≤ (X⁻¹ * ghκ P s) ^ i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hLn i
    have hb3 := hM i hi4 (A₀ + Lθ v) (hann v hv).1 (hann v hv).2
    have hθp : 0 ≤ X⁻¹ * ghκ P s := by positivity
    have hnorm : ‖iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖) (A₀ + Lθ v)‖ * ∏ _j : Fin i, ‖Lθ‖ ≤
        M0 * (X⁻¹ * ghκ P s) ^ i := mul_le_mul hb3 hb2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM0
    have hall := hb1.trans hnorm
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ P.gs * X)]
    -- (gs X) θ^i = (s/8) θ^(i-1)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hθk : (X⁻¹ * ghκ P s) ^ k ≤ 1 := pow_le_one₀ hθp (by linarith)
    have hgX : P.gs * X * (X⁻¹ * ghκ P s) ^ (k + 1) = (1 / 8 * s) * (X⁻¹ * ghκ P s) ^ k * (X * X⁻¹) := by
      rw [pow_succ]; rw [← hgκ]; ring
    have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0.ne'
    calc P.gs * X * ‖(iteratedFDeriv ℝ (k + 1) (fun y : E3 ↦ ‖y‖) (A₀ + Lθ v)).compContinuousLinearMap
          fun _ ↦ Lθ‖
        ≤ P.gs * X * (M0 * (X⁻¹ * ghκ P s) ^ (k + 1)) := by
          gcongr
      _ = M0 * (P.gs * X * (X⁻¹ * ghκ P s) ^ (k + 1)) := by ring
      _ = M0 * ((1 / 8 * s) * (X⁻¹ * ghκ P s) ^ k) := by rw [hgX, hXX, mul_one]
      _ ≤ s * M0 := by
          have hs0 : 0 < s := h.1
          have : (1 / 8 * s) * (X⁻¹ * ghκ P s) ^ k ≤ s := by nlinarith
          nlinarith

end SblcAux
end Approx
end EinsteinSmallDiameter
