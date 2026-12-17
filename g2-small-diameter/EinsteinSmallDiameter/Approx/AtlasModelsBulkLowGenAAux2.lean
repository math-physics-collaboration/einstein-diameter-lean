import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenAAux1

/-!
# Helpers for `AtlasModelsBulkLowGenA.lean`, part 2: smoothness, covering, goodness under
`HiGen` (copies of `AtlasModelsBulkHighSmoothAux2`, `…CoverAux2`, `…Good`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem lo_msm_hiV (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) := by
  refine ⟨0, fun Sf hT k p₀ R hRlo hRhi τ hg v => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hX0 : 0 < R := by linarith
  have hnum := lg_margin hI Sf k p₀ hg hX0
  unfold hiPsi
  refine msm_psi_smooth (Is (k + Sf.N₀)) p₀ hs0 _ (by linarith) ?_ v
  intro v' hv'
  refine ⟨hiS hI Sf k p₀ / (4 * R), msm_c_pos hX0 hnum, fun y hy => ?_⟩
  have hq := msm_quarter (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) v' y hy
  have hd : 1 / R ≤ infDist v' (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := hv'.2
  have : 1 / (4 * R) ≤ infDist (v' + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    have e : 1 / (4 * R) = (1 / R) / 4 := by field_simp
    rw [e]; linarith
  calc hiS hI Sf k p₀ / (4 * R) = hiS hI Sf k p₀ * (1 / (4 * R)) := by ring
    _ ≤ _ := by gcongr

theorem lo_msm_hiIV (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) := by
  refine ⟨0, fun Sf hT k p₀ t ht _ hne R hRlo hRhi τ hg v => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hS2 := whl_modelS_ge t ht
  have hs0 := whn_s_pos hI Sf k p₀
  have hm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hS2
  have hX0 : 0 < min R (modelS t) := by linarith
  have hnum := lg_margin hI Sf k p₀ hg hX0
  set X := min R (modelS t) with hXdef
  unfold hiPsi
  refine msm_psi_smooth (Is (k + Sf.N₀)) p₀ hs0 _ (by linarith) ?_ v
  intro v' hv'
  refine ⟨hiS hI Sf k p₀ / (4 * X), msm_c_pos hX0 hnum, fun y hy => ?_⟩
  have hLcl : (hiMIV hI Sf k p₀ t hne).L = ⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) (hiW t), (Q : Set E7) := rfl
  have hradeq : (hiMIV hI Sf k p₀ t hne).rad v' = min 1 (infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) := rfl
  rw [hradeq] at hy
  have hq := msm_quarter _ v' y hy
  have hd : 1 / X ≤ infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have h1 : 1 / X ≤ infDist v' (hiMIV hI Sf k p₀ t hne).L := hv'.2
    rw [hLcl] at h1
    exact h1
  have hnorm : ‖v'‖ ≤ modelS t := hv'.1.trans (min_le_right _ _)
  have hy1 : ‖y‖ ≤ 3 / 2 := hy.trans (by
    have : min 1 (infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) ≤ 1 := min_le_left _ _
    linarith)
  have hall := msm_infDist_all (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) (v' + y)
  have hW : 1 ≤ hiW t - ‖v' + y‖ := by
    have := norm_add_le v' y
    unfold hiW; linarith
  have h4 : 1 / (4 * X) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hcl : 1 / (4 * X) ≤ infDist (v' + y) (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have e : 1 / (4 * X) = (1 / X) / 4 := by field_simp
    rw [e]; linarith
  have hmin : 1 / (4 * X) ≤ infDist (v' + y) (whL (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    le_trans (le_min hcl (h4.trans hW)) hall
  calc hiS hI Sf k p₀ / (4 * X) = hiS hI Sf k p₀ * (1 / (4 * X)) := by ring
    _ ≤ _ := by gcongr

namespace CoverAux

theorem core_gen (hI : FamilyScales Is) (Yc : CoreY) (Sf : SolFamily Is) (k : ℕ)
    (p₀ : BulkCover (Is (k + Sf.N₀)).D) (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hratio : R ≤ Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT)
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

theorem lg_ratio (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X : ℝ} (hg : HiGen hI Sf k p₀ τ X) (hX0 : 0 < X) :
    X ≤ Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT := by
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hτ := lg_tau_pos hI Sf k p₀ hg
  have h1 := hg.1
  have h3 := hg.2.2
  rw [le_div_iff₀ hT]
  calc X * (Is (k + Sf.N₀)).P.LT ≤ X * (τ * hiS hI Sf k p₀) := by gcongr
    _ = (τ * X) * hiS hI Sf k p₀ := by ring
    _ ≤ (1 / 2) * hiS hI Sf k p₀ := by gcongr; linarith
    _ ≤ _ := by linarith

theorem lo_hiV_cover (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ d ∈ (hiMV hI Sf k p₀).cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, (Ck + 2 / σ) * d ≤ R → ∀ z : (Sf.datum hI k).M,
          σ * (Sf.datum hI k).Lb ≤ (Sf.datum hI k).ρ z →
          ∃ v ∈ (hiMV hI Sf k p₀).Adm R, ‖v‖ ≤ (Ck + 2 / σ) * d ∧ z ∈ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v '' ball v ((hiMV hI Sf k p₀).rad v / 2) := by
  refine ⟨0, 2 * Real.pi + 61000, fun Sf _ k p₀ R hR hRX τ hg d hd σ hσ hK z hz => ?_⟩
  have hR4 := (four_lt_modelRlo Yc.ah).trans_le hR
  exact CoverAux.core_gen hI Yc Sf k p₀ R hR (lg_ratio hI Sf k p₀ hg (by linarith)) d hd σ hσ hK z hz

theorem lo_hiV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P →
        FlatGood typeVGroupStd 16 (hiDc t) 0 (hiMV hI Sf k p₀) := by
  refine ⟨0, fun Sf _ k p₀ t ht hc => ?_⟩
  exact GoodAux.mdlV_good _ _ _ (hi_scale hI Sf k p₀) t ht.1 hc

theorem lo_hiIV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, FlatGood typeVGroupStd 16 0 6 (hiMIV hI Sf k p₀ t hne) := by
  refine ⟨0, fun Sf _ k p₀ t ht hc hne => ?_⟩
  have hW := GoodAux.hiW_ge t ht.1
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos (Is (k + Sf.N₀)).P.L2_pos (Is (k + Sf.N₀)).P.L3_pos)
  have h2W : 2 * hiW t < Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀ := by
    have hs := (hi_scale hI Sf k p₀).pos
    have : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < 1 / (4 * hiW t + 1) := hc
    rw [div_lt_div_iff₀ hLb (by linarith)] at this
    rw [lt_div_iff₀ hs]
    nlinarith
  refine ⟨le_refl _, fun d hd => absurd hd (by simp [hiMIV, mdlIV]), fun _ T hT => ?_⟩
  exact GoodAux.mdlIV_A7 _ _ _ _ (hi_scale hI Sf k p₀) hne h2W T hT

end Approx
end EinsteinSmallDiameter
