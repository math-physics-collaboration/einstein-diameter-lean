import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCoverAux1

/-!
# `hiV_cover`, auxiliary 2: the covering clause for the capped model

Core statement `hiV_cover_core` (the lemma of `AtlasModelsBulkHighCover.lean` is `Ck = 2π + 61000`, `N₁ = 0`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

namespace CoverAux

theorem bulkChartUp_self (I : ConstructionInput) (c : BulkCover I.D) (s r : ℝ) :
    bulkChartUp I c s (sqBall r (0 : E7)) = c := by
  have h0 : sqBall r (0 : E7) = 0 := by unfold sqBall; simp
  rw [h0]
  unfold bulkChartUp
  have hv : v16 (0 : E7) = 0 := by ext a; simp [v16]
  rw [hv, smul_zero, abx_hFlow_zero]
  apply Subtype.ext
  show I.D.rot (s * E7.coord 0 (0 : E7) / I.P.gs) c.1 = c.1
  simp [I.D.rot_zero]

theorem Lb_eq (hI : FamilyScales Is) (N : ℕ) : Scales.Lb (Is N).P = (Is N).P.L2 := by
  unfold Scales.Lb
  rw [← hI.L2_eq_L3 N, Real.sqrt_mul_self (Is N).P.L2_pos.le]

theorem core (hI : FamilyScales Is) (Yc : CoreY) (Sf : SolFamily Is) (k : ℕ)
    (p₀ : BulkCover (Is (k + Sf.N₀)).D) (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hRX : R ≤ hiRX Sf k)
    (d : ℝ) (hd : d ∈ (hiMV hI Sf k p₀).cap) (σ : ℝ) (hσ : σ ∈ Set.Ioc (0 : ℝ) 1)
    (hK : (2 * Real.pi + 61000 + 2 / σ) * d ≤ R) (z : (Sf.datum hI k).M)
    (hz : σ * (Sf.datum hI k).Lb ≤ (Sf.datum hI k).ρ z) :
    ∃ v ∈ (hiMV hI Sf k p₀).Adm R, ‖v‖ ≤ (2 * Real.pi + 61000 + 2 / σ) * d ∧
      z ∈ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v '' ball v ((hiMV hI Sf k p₀).rad v / 2) := by
  have hP : (Is (k + Sf.N₀)).P.L2 = (Is (k + Sf.N₀)).P.L3 := hI.L2_eq_L3 _
  have hLb : Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.L2 := Lb_eq hI _
  have hsc := hi_scale hI Sf k p₀
  set s := hiS hI Sf k p₀ with hs
  have hspos : 0 < s := hsc.pos
  have hsL : s ≤ Scales.Lb (Is (k + Sf.N₀)).P := hsc.le
  have hLpos : 0 < Scales.Lb (Is (k + Sf.N₀)).P := lt_of_lt_of_le hspos hsL
  have hd' : d = max 1 (Scales.Lb (Is (k + Sf.N₀)).P / s) := by
    simpa [hiMV, mdlV] using hd.symm
  have hd1 : 1 ≤ d := by rw [hd']; exact le_max_left _ _
  have hdL : Scales.Lb (Is (k + Sf.N₀)).P / s ≤ d := by rw [hd']; exact le_max_right _ _
  have hgs : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := fam_gs_lt hI (k + Sf.N₀)
  have hLT : (Is (k + Sf.N₀)).P.LT < Scales.Lb (Is (k + Sf.N₀)).P := fam_LT_lt hI (k + Sf.N₀)
  have hLTpos := (Is (k + Sf.N₀)).P.LT_pos
  have hpi := Real.pi_pos
  have hσ0 := hσ.1
  have hσ1 := hσ.2
  have h2σ : 0 < 2 / σ := by positivity
  have hC0 : 0 ≤ 2 * Real.pi + 61000 := by positivity
  have hR4 := four_lt_modelRlo Yc.ah
  have hRpos : 0 < R := by linarith
  -- `2/σ ≤ R ≤ L_b/L_T`, hence `2 L_T ≤ σ L_b`
  have h2R : 2 / σ ≤ R := by
    calc 2 / σ ≤ (2 * Real.pi + 61000 + 2 / σ) * 1 := by linarith
      _ ≤ (2 * Real.pi + 61000 + 2 / σ) * d := mul_le_mul_of_nonneg_left hd1 (by linarith)
      _ ≤ R := hK
  have hratio : R ≤ Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT := by
    refine hRX.trans ?_
    unfold hiRX famRatio
    rw [inv_div]
    have h1 : 1 ≤ Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT := by rw [le_div_iff₀ hLTpos]; linarith
    calc (Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT) ^ (1 / 16 : ℝ) ≤ (Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = _ := Real.rpow_one _
  have h2LT : 2 * (Is (k + Sf.N₀)).P.LT ≤ σ * Scales.Lb (Is (k + Sf.N₀)).P := by
    have := h2R.trans hratio
    rw [div_le_div_iff₀ hσ0 hLTpos] at this
    linarith
  -- the radius of `z`
  have hρ : (Sf.datum hI k).ρ z = min (max ((Is (k + Sf.N₀)).rM z) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := rfl
  have hLbD : (Sf.datum hI k).Lb = Scales.Lb (Is (k + Sf.N₀)).P := rfl
  rw [hρ, hLbD] at hz
  have hrz : σ * Scales.Lb (Is (k + Sf.N₀)).P ≤ (Is (k + Sf.N₀)).rM z := by
    by_contra hcon
    push_neg at hcon
    have : σ * Scales.Lb (Is (k + Sf.N₀)).P ≤ max ((Is (k + Sf.N₀)).rM z) (Is (k + Sf.N₀)).P.gs := hz.trans (min_le_left _ _)
    rcases le_max_iff.1 this with h | h <;> linarith
  have hRz : (Is (k + Sf.N₀)).P.R < (Is (k + Sf.N₀)).rM z := by
    have := (Is (k + Sf.N₀)).P.R_lt_LT
    linarith
  obtain ⟨q, hq⟩ := bulkMap_onto (Is (k + Sf.N₀)) z hRz
  obtain ⟨v, hvn, hvc, y', hWB, hry⟩ := main (Is (k + Sf.N₀)) hP p₀ q s hspos
  have hry' : rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT y' = (Is (k + Sf.N₀)).rM z := by rw [hry, hq]
  -- the distance to `L`
  have hup := whx_upper (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) y' s hspos v hWB
  have hLV : (hiMV hI Sf k p₀).L = whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) s := rfl
  have hinf : σ / 2 ≤ infDist v (hiMV hI Sf k p₀).L := by
    rw [hLV]
    by_contra hcon
    push_neg at hcon
    have h1 : s * infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) s) < s * (σ / 2) := mul_lt_mul_of_pos_left hcon hspos
    nlinarith
  have hinvR : 1 / R ≤ σ / 2 := by
    rw [div_le_div_iff₀ hRpos (by norm_num)]
    rw [div_le_iff₀ hσ0] at h2R
    nlinarith
  have hnorm : ‖v‖ ≤ (2 * Real.pi + 61000 + 2 / σ) * d := by
    refine hvn.trans ?_
    have hgsL : (Is (k + Sf.N₀)).P.gs ≤ Scales.Lb (Is (k + Sf.N₀)).P := by linarith
    have h0 : 2 * Real.pi * (Is (k + Sf.N₀)).P.gs + 61000 * (Is (k + Sf.N₀)).P.L2 ≤ (2 * Real.pi + 61000) * Scales.Lb (Is (k + Sf.N₀)).P := by
      rw [hLb] at hgsL ⊢
      nlinarith
    have h1 : (2 * Real.pi * (Is (k + Sf.N₀)).P.gs + 61000 * (Is (k + Sf.N₀)).P.L2) / s ≤ (2 * Real.pi + 61000) * (Scales.Lb (Is (k + Sf.N₀)).P / s) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h0 hspos.le
    calc _ ≤ (2 * Real.pi + 61000) * (Scales.Lb (Is (k + Sf.N₀)).P / s) := h1
      _ ≤ (2 * Real.pi + 61000) * d := mul_le_mul_of_nonneg_left hdL hC0
      _ ≤ (2 * Real.pi + 61000 + 2 / σ) * d := by nlinarith
  have hAdm : v ∈ (hiMV hI Sf k p₀).Adm R :=
    ⟨hnorm.trans hK, (hinvR.trans hinf)⟩
  refine ⟨v, hAdm, hnorm, v, ?_, ?_⟩
  · have : 0 < (hiMV hI Sf k p₀).rad v := by
      unfold FlatModel.rad
      refine lt_min one_pos ?_
      have : 0 < 1 / R := by positivity
      linarith [hinvR.trans hinf, hσ0]
    exact mem_ball_self (by linarith)
  · show mdlPsi (Is (k + Sf.N₀)) p₀ s (hiMV hI Sf k p₀) R v v = z
    unfold mdlPsi
    rw [if_pos hAdm, sub_self, bulkChartUp_self, hvc, hq]

end CoverAux

end Approx
end EinsteinSmallDiameter
