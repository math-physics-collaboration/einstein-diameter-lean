import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT8

/-!
# `loV_rho_lb'`, `loIV_rho_lb'`: the weight lower bounds under `4 τ R ≤ 1`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem loV_rho_lb' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R → 4 * τ * R ≤ 1 →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          (hiMV hI Sf k p₀).rad v / 2 ≤ (Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, H⟩ := lo_hiV_weight2 hI hF Yc hY C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ R hRlo hRhi τ hg h4 v hv p hp => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hR0 : 0 < R := by linarith
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  have hτ8 := hg.2.1
  set L := whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) with hL
  have hvd : 1 / R ≤ infDist v L := hv.2
  have hrad : (hiMV hI Sf k p₀).rad v = min 1 (infDist v L / 2) := rfl
  have hRpos' : 0 < 1 / R := by positivity
  have hradpos : 0 < (hiMV hI Sf k p₀).rad v := by
    rw [hrad]; exact lt_min one_pos (by linarith)
  have hw := H Sf hT k p₀ R hRlo hRhi τ hg v hv p (ball_subset_ball (half_le_self hradpos.le) hp)
  have hrd : (hiMV hI Sf k p₀).rad v ≤ infDist v L / 2 := by rw [hrad]; exact min_le_right _ _
  have hr1 : (hiMV hI Sf k p₀).rad v ≤ 1 := by rw [hrad]; exact min_le_left _ _
  have h4' : 4 * τ ≤ 1 / R := by rw [le_div_iff₀ hR0]; linarith
  have h2τ : 2 * τ ≤ (hiMV hI Sf k p₀).rad v := by
    rw [hrad]; exact le_min (by linarith) (by linarith)
  have hpv : ‖p - v‖ < (hiMV hI Sf k p₀).rad v / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hdI : (hiMV hI Sf k p₀).dInf p = min (infDist p L) (max 1 (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀)) := rfl
  have hineq := infDist_le_infDist_add_dist (x := v) (y := p) (s := L)
  rw [dist_comm, dist_eq_norm] at hineq
  have ha : (hiMV hI Sf k p₀).rad v / 2 + 2 * τ ≤ infDist p L := by linarith
  have hb : (hiMV hI Sf k p₀).rad v / 2 + 2 * τ ≤ max 1 (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) :=
    le_trans (by linarith) (le_max_left _ _)
  have hd : (hiMV hI Sf k p₀).rad v / 2 + 2 * τ ≤ (hiMV hI Sf k p₀).dInf p := by
    rw [hdI]; exact le_min ha hb
  have := (abs_le.1 hw).1
  linarith

theorem loIV_rho_lb' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) → 4 * τ * (min R (modelS t)) ≤ 1 →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          (hiMIV hI Sf k p₀ t hne).rad v / 2 ≤ (Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, H⟩ := lo_hiIV_weight2 hI hF Yc hY C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ t ht hr hne R hRlo hRhi τ hg h4 v hv p hp => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hS2 := whl_modelS_ge t ht
  have hm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hS2
  have hR0 : 0 < min R (modelS t) := by linarith
  have hs0 := whn_s_pos hI Sf k p₀
  have hτ8 := hg.2.1
  set L := whLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) with hL
  have hvd : 1 / min R (modelS t) ≤ infDist v L := hv.2
  have hrad : (hiMIV hI Sf k p₀ t hne).rad v = min 1 (infDist v L / 2) := rfl
  have hRpos' : 0 < 1 / min R (modelS t) := by positivity
  have hradpos : 0 < (hiMIV hI Sf k p₀ t hne).rad v := by
    rw [hrad]; exact lt_min one_pos (by linarith)
  have hw := H Sf hT k p₀ t ht hr hne R hRlo hRhi τ hg v hv p (ball_subset_ball (half_le_self hradpos.le) hp)
  have hrd : (hiMIV hI Sf k p₀ t hne).rad v ≤ infDist v L / 2 := by rw [hrad]; exact min_le_right _ _
  have hr1 : (hiMIV hI Sf k p₀ t hne).rad v ≤ 1 := by rw [hrad]; exact min_le_left _ _
  have h4' : 4 * τ ≤ 1 / min R (modelS t) := by rw [le_div_iff₀ hR0]; linarith
  have h2τ : 2 * τ ≤ (hiMIV hI Sf k p₀ t hne).rad v := by
    rw [hrad]; exact le_min (by linarith) (by linarith)
  have hpv : ‖p - v‖ < (hiMIV hI Sf k p₀ t hne).rad v / 2 := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hdI : (hiMIV hI Sf k p₀ t hne).dInf p = infDist p L := rfl
  have hineq := infDist_le_infDist_add_dist (x := v) (y := p) (s := L)
  rw [dist_comm, dist_eq_norm] at hineq
  have ha : (hiMIV hI Sf k p₀ t hne).rad v / 2 + 2 * τ ≤ infDist p L := by linarith
  have := (abs_le.1 hw).1
  rw [hdI] at this
  linarith

end Approx
end EinsteinSmallDiameter
