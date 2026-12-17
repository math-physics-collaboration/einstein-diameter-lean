import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux3

/-!
# T3 `tra_weight_low'`: `ρ(Ψ_v p)/s ≥ c₁ rad v` on the half balls

The scale function at a bulk point is `ρ = min (max rmin g_s) L_b` (`whn_rho_bulk`), so `ρ ≥ min(rmin, L_b)`; `rmin` of the
chart point is bounded below by `arrG_rmin` at the displaced centre `p + e` (`arrG_chart`), `‖e‖ ≤ rad v / 4`.
Constant `c₁ = 1/2` (`rmin/s ≥ (1/2)(1.5 rad − rad/4) ≥ 5/8 rad`, and `L_b/s ≥ 1 ≥ rad`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem tra_weight_low' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (c₁ : ℝ), 0 < c₁ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
        c₁ * (arrM hI Sf k p₀ fr).rad v ≤
          (Sf.datum hI k).ρ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p) / hiS hI Sf k p₀ := by
  obtain ⟨N₁a, Cg, hCg, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨N₁b, Cr, hCr, hr⟩ := arrG_rmin hI C K Kt Cp
  refine ⟨max N₁a N₁b, 1 / 2, by norm_num, fun Sf hT k p₀ fr Rm hA v hv p hp => ?_⟩
  have hTa : TailHyp C K Kt Cp N₁a Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_left _ _) hT.2.2.2⟩
  have hTb : TailHyp C K Kt Cp N₁b Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_right _ _) hT.2.2.2⟩
  set s := hiS hI Sf k p₀ with hs
  set m := arrM hI Sf k p₀ fr with hm
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have hsLb : s ≤ Scales.Lb (Is (k + Sf.N₀)).P := whn_s_le_Lb hI Sf k p₀
  obtain ⟨hfr0, hR2, hRX, hmar, hfar⟩ := hA
  have hA' : ArrHyp hI Sf k p₀ fr Rm := ⟨hfr0, hR2, hRX, hmar, hfar⟩
  have hRm0 : (0 : ℝ) < Rm := by linarith
  obtain ⟨hδ, hw⟩ := hr Sf hTb k p₀ fr Rm hA'
  obtain ⟨hCgf, hchall⟩ := hch Sf hTa k p₀ fr Rm hA'
  obtain ⟨-, hchv⟩ := hchall v hv
  have hrad := arrS_rad_pos m hRm0 hv
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  have hraddist : 2 * m.rad v ≤ infDist v m.L := by
    have : m.rad v ≤ infDist v m.L / 2 := min_le_right _ _
    linarith
  have hpv : ‖p - v‖ < m.rad v / 2 := by rw [← dist_eq_norm]; exact hp
  have hu : ‖p - v‖ ≤ 37 / 20 * m.rad v := by linarith
  obtain ⟨-, h3R, e, he, hbase⟩ := hchv (p - v) hu
  have hpsi : (arrP hI Sf k p₀ fr m Rm) v p = Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀))
      (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s (afVec fr.F (p - v))) := by
    rw [show arrP hI Sf k p₀ fr m Rm v p = arrPsi (Is (k + Sf.N₀)) p₀ fr s m Rm v p from rfl,
      arrPsi_eq_up _ p₀ fr s m Rm hv p]
    unfold arrUp
    rw [acpt_sqBall_eq (by positivity) (by linarith)]
    rfl
  have hvp : v + (p - v) + e = p + e := by abel
  rw [hvp] at hbase
  set q := bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s (afVec fr.F (p - v)) with hq
  set r := rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D q)
    with hrdef
  have hvR : ‖v‖ ≤ Rm := hv.1
  have he1 : ‖e‖ ≤ m.rad v / 4 := by
    have h0 : 0 ≤ ‖p - v‖ := norm_nonneg _
    calc ‖e‖ ≤ Cg * famRatio Sf k * ‖p - v‖ := he
      _ ≤ (1 / 2) * ‖p - v‖ := by gcongr
      _ ≤ m.rad v / 4 := by linarith
  have hpe : ‖p + e‖ ≤ Rm + 3 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by
      calc ‖p‖ = ‖v + (p - v)‖ := by congr 1; abel
        _ ≤ ‖v‖ + ‖p - v‖ := norm_add_le _ _
    have := norm_add_le p e
    linarith
  obtain ⟨hlo, -⟩ := hw (p + e) hpe
  rw [← hbase] at hlo
  -- distances
  have hd1 : infDist v m.L ≤ infDist p m.L + dist v p := infDist_le_infDist_add_dist
  have hvp' : dist v p = ‖p - v‖ := by rw [dist_comm, dist_eq_norm]
  have hd2 : infDist p m.L ≤ infDist (p + e) m.L + dist p (p + e) := infDist_le_infDist_add_dist
  have hpe' : dist p (p + e) = ‖e‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  set d := infDist (p + e) m.L with hddef
  have hd : 5 / 4 * m.rad v ≤ d := by linarith
  have hδ' : Cr * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 2 := hδ
  have hrs : 5 / 8 * m.rad v * s ≤ r := by
    have h1 : (1 / 2) * (s * d) ≤ (1 - Cr * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * d) := by
      have : 0 ≤ s * d := by have := infDist_nonneg (x := p + e) (s := m.L); positivity
      nlinarith
    nlinarith
  have hrho := whn_rho_bulk hI Sf k q
  rw [hpsi, hrho]
  rw [le_div_iff₀ hs0]
  have hmm : min r (Scales.Lb (Is (k + Sf.N₀)).P) ≤
      min (max r (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := by
    gcongr; exact le_max_left _ _
  refine le_trans ?_ hmm
  refine le_min ?_ ?_
  · nlinarith
  · nlinarith

end Approx
end EinsteinSmallDiameter
