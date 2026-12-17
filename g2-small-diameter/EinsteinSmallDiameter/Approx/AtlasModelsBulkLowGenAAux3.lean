import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenAAux2

/-!
# Helpers for `AtlasModelsBulkLowGenA.lean`, part 3: the coarse weight lemma under `HiGen`
(copy of `whl_hiIV_weight`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem lo_hiIV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cw * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMIV hI Sf k p₀ t hne).dInf p| ≤ ε := by
  refine ⟨0, 2, fun Sf hT k p₀ t ht hr hne R hRlo hRhi τ hg ε hε v hv p hp => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hS2 := whl_modelS_ge t ht
  have hW : hiW t = 2 * modelS t + 4 := rfl
  have hm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hS2
  have h0 := whl_inf0_le hI Sf k p₀ t ht hr
  have hlt := whl_s_lt_Lb hI Sf k p₀ t ht hr
  obtain ⟨hvn, hvd⟩ := hv
  have hvS : ‖v‖ ≤ modelS t := hvn.trans (min_le_right _ _)
  have hvd' : 1 / min R (modelS t) ≤ infDist v (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) := hvd
  have hEQv := whx_cl_eq (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) v h0
    (by rw [hW]; linarith)
  have hd1 : 1 / min R (modelS t) ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    rw [← hEQv]
    exact hvd'
  have hdpos : 0 < infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    lt_of_lt_of_le (one_div_pos.2 (by linarith)) hd1
  have hrad : (hiMIV hI Sf k p₀ t hne).rad v = min 1 (infDist v (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) / 2) := rfl
  have hradpos : 0 < (hiMIV hI Sf k p₀ t hne).rad v := by rw [hrad, hEQv]; exact lt_min one_pos (by linarith)
  have hp' : ‖p - v‖ < (hiMIV hI Sf k p₀ t hne).rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  rw [whl_psi hI Sf k p₀ _ _ v ⟨hvn, hvd⟩ p hradpos hp'.le]
  have hrad1 : (hiMIV hI Sf k p₀ t hne).rad v ≤ 1 := by rw [hrad]; exact min_le_left _ _
  have hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2 := by
    rw [hrad, hEQv] at hp'; exact hp'.le.trans (min_le_right _ _)
  have hcore := lg_core hI Sf k p₀ hg (by linarith) v p hd1 hpv
  have hpn : ‖p‖ ≤ modelS t + 1 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by
      have := norm_le_norm_add_norm_sub' p v
      linarith
    linarith
  have hEQp := whx_cl_eq (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) p h0
    (by rw [hW]; linarith)
  have hdInf : (hiMIV hI Sf k p₀ t hne).dInf p = infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    show infDist p (whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t)) = _
    exact hEQp
  have hDp : infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) ≤ ‖p‖ + 1 := by
    have := infDist_le_infDist_add_dist (x := p) (y := (0 : E7)) (s := whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀))
    rw [dist_zero_right] at this
    linarith
  have hmin : min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
      (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) =
      infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    refine min_eq_left ?_
    rw [le_div_iff₀ hs0]
    have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := (Is (k + Sf.N₀)).P.LT_pos.trans (fam_LT_lt hI _)
    have h1 : infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) ≤ 4 * hiW t + 1 := by
      rw [hW]; linarith
    calc infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) * hiS hI Sf k p₀
        ≤ (4 * hiW t + 1) * hiS hI Sf k p₀ := by gcongr
      _ ≤ Scales.Lb (Is (k + Sf.N₀)).P := by linarith
  have e : (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) = hiS hI Sf k p₀ := rfl
  rw [hdInf, e]
  rw [hmin] at hcore
  have := hiErr_nonneg Sf k
  have : 2 * τ ≤ ε := by linarith
  linarith

end Approx
end EinsteinSmallDiameter
