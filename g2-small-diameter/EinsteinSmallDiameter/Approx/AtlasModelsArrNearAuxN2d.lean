import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN2c
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux3

/-!
# Near-plane frame, part d: `arrN_frame` for the array charts

The array-level assembly of `nf_frame_point` (part c): smoothness of `arrUp v`, `3R ≤ rmin` and `rmin ≍ s·rad v` from
`arrG_chart`, `arrG_rmin` (as in `tra_weight_low'`), and the scale relations with `Cg = 13`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N2a

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem arrN_frame_main (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 1 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∃ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
          (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Λ : E7 → BulkCover (Is (k + Sf.N₀)).D)
          (h : Pihat) (T : E7 → E7) (U : Set E7),
          NFrameBody (Is (k + Sf.N₀)) (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) p
            Fm n₀ north x₀ ψ₀ s' Φ Λ h T U ∧
          s' ≤ hiS hI Sf k p₀ ∧ hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v ≤ Cg * s' ∧
          s' ≤ Cg * (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v) ∧ hiS hI Sf k p₀ ≤ Cg * Rm * s' ∧
          hiS hI Sf k p₀ ≤ Cg * Rm * ((Is (k + Sf.N₀)).P.gs * ‖x₀‖) := by
  obtain ⟨N₁a, Cg1, hCg1, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨N₁b, Cr, hCr, hr⟩ := arrG_rmin hI C K Kt Cp
  refine ⟨max N₁a N₁b, 32, by norm_num, fun Sf hT k p₀ fr Rm hA v hv p hp hrlt => ?_⟩
  have hTa : TailHyp C K Kt Cp N₁a Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_left _ _) hT.2.2.2⟩
  have hTb : TailHyp C K Kt Cp N₁b Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_right _ _) hT.2.2.2⟩
  set s := hiS hI Sf k p₀ with hs
  set m := arrM hI Sf k p₀ fr with hm
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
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
  have hdistlow : 1 / Rm ≤ infDist v m.L := hv.2
  have hradlow : 1 / (2 * Rm) ≤ m.rad v := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hdistlow hRm0.le
      rw [mul_one_div_cancel hRm0.ne'] at this
      nlinarith
  have hpv : ‖p - v‖ < m.rad v := by rw [← dist_eq_norm]; exact hp
  have hu : ‖p - v‖ ≤ 37 / 20 * m.rad v := by linarith
  obtain ⟨hdom, h3R, e, he, hbase⟩ := hchv (p - v) hu
  -- `arrUp v q` is the chart point with offset `q - v` on the whole ball
  have hup_eq : arrUp (Is (k + Sf.N₀)) p₀ fr s m v p =
      bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s (afVec fr.F (p - v)) := by
    unfold arrUp
    rw [acpt_sqBall_eq (by positivity) (by linarith)]
  -- smoothness of `arrUp v`
  have hΨsm : ContMDiff 𝓘₇ 𝓘₇ ∞ (arrUp (Is (k + Sf.N₀)) p₀ fr s m v) := by
    intro q
    have hu' : ‖sqBall (13 / 10 * m.rad v) (q - v)‖ ≤ 37 / 20 * m.rad v :=
      (arrG_sqBall_norm (by positivity) _).trans (by linarith)
    have hdom' := (((hch Sf hTa k p₀ fr Rm hA').2 v hv).2 _ hu').1 1 ⟨zero_le_one, le_rfl⟩
    have hw' : ContDiff ℝ ∞ (fun q : E7 => afVec fr.F (sqBall (13 / 10 * m.rad v) (q - v))) :=
      (arrS_afVec_contDiff fr.F).comp ((acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const))
    exact abx_chart_smoothAt (Is (k + Sf.N₀)) _ s hw' hdom'
  -- radius of the chart point
  set x := arrUp (Is (k + Sf.N₀)) p₀ fr s m v p with hx
  set r := rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D x)
    with hrdef
  have hR3 : 3 * (Is (k + Sf.N₀)).P.R ≤ r := by
    have := h3R
    rw [← hup_eq] at this
    exact this
  have hvR : ‖v‖ ≤ Rm := hv.1
  have he1 : ‖e‖ ≤ m.rad v / 2 := by
    have h0 : 0 ≤ ‖p - v‖ := norm_nonneg _
    calc ‖e‖ ≤ Cg1 * famRatio Sf k * ‖p - v‖ := he
      _ ≤ (1 / 2) * ‖p - v‖ := by gcongr
      _ ≤ m.rad v / 2 := by linarith
  have hpe : ‖p + e‖ ≤ Rm + 3 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by
      calc ‖p‖ = ‖v + (p - v)‖ := by congr 1; abel
        _ ≤ ‖v‖ + ‖p - v‖ := norm_add_le _ _
    have := norm_add_le p e
    linarith
  obtain ⟨hlo, hhi⟩ := hw (p + e) hpe
  have hvp : v + (p - v) + e = p + e := by abel
  rw [hvp] at hbase
  rw [← hbase] at hlo hhi
  rw [← hup_eq] at hlo hhi
  have hd1 : infDist v m.L ≤ infDist p m.L + dist v p := infDist_le_infDist_add_dist
  have hvp' : dist v p = ‖p - v‖ := by rw [dist_comm, dist_eq_norm]
  have hd2 : infDist p m.L ≤ infDist (p + e) m.L + dist p (p + e) := infDist_le_infDist_add_dist
  have hpe' : dist p (p + e) = ‖e‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hd3 : infDist (p + e) m.L ≤ infDist p m.L + dist (p + e) p := infDist_le_infDist_add_dist
  have hd4 : infDist p m.L ≤ infDist v m.L + dist p v := infDist_le_infDist_add_dist
  have hpe'' : dist (p + e) p = ‖e‖ := by rw [dist_comm]; exact hpe'
  have hpv'' : dist p v = ‖p - v‖ := by rw [dist_eq_norm]
  set d := infDist (p + e) m.L with hddef
  have hdnn : 0 ≤ d := infDist_nonneg
  have hd : 1 / 2 * m.rad v ≤ d := by linarith
  have hdup : d ≤ infDist v m.L + 3 / 2 * m.rad v := by linarith
  have hδ' : Cr * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 2 := hδ
  have hlo2 : (1 - Cr * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * d) ≤ r := hlo
  have hhi2 : r ≤ (1 + Cr * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * d) := hhi
  have hsd0 : 0 ≤ s * d := mul_nonneg hs0.le hdnn
  have hrs : 1 / 4 * (s * m.rad v) ≤ r := by
    have h1 : (1 / 2) * (s * d) ≤ (1 - Cr * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * d) :=
      mul_le_mul_of_nonneg_right (by linarith) hsd0
    have h2 : s * (1 / 2 * m.rad v) ≤ s * d := mul_le_mul_of_nonneg_left hd hs0.le
    have h3 : s * (1 / 2 * m.rad v) = 1 / 2 * (s * m.rad v) := by ring
    linarith
  have hrs' : r ≤ 3 / 2 * (s * d) := by
    have h1 : (1 + Cr * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * d) ≤ (3 / 2) * (s * d) :=
      mul_le_mul_of_nonneg_right (by linarith) hsd0
    linarith
  -- the frame
  have hrc := hI.r1_eq (k + Sf.N₀)
  have hr1 : (Is (k + Sf.N₀)).P.r1 = 2 * Scales.rc (Is (k + Sf.N₀)).P := by
    rw [hrc]; unfold Scales.rc; ring
  have hup : r < (Is (k + Sf.N₀)).P.r1 := by rw [hr1]; exact hrlt
  obtain ⟨Fm, n₀, north, x₀, ψ₀, Φ, Λ, h, T, U, hfr, hlo', hhi'⟩ :=
    nf_frame_point (Is (k + Sf.N₀)) hr1 (arrUp (Is (k + Sf.N₀)) p₀ fr s m v) hΨsm p s hs0 hR3 hup
  have hr0 : 0 < r := by have := (Is (k + Sf.N₀)).P.R_pos; linarith
  have hs'0 : 0 ≤ min s (r / 4) := le_min hs0.le (by linarith)
  have hsrad0 : 0 ≤ s * m.rad v := mul_nonneg hs0.le hrad.le
  have hsr : s * m.rad v ≤ 16 * min s (r / 4) := by
    rcases le_total s (r / 4) with hh | hh
    · rw [min_eq_left hh]
      have : s * m.rad v ≤ s * 1 := mul_le_mul_of_nonneg_left hrad1 hs0.le
      linarith
    · rw [min_eq_right hh]
      linarith
  have hsRm : s ≤ 2 * Rm * (s * m.rad v) := by
    have h1 : s * (1 / (2 * Rm)) ≤ s * m.rad v := mul_le_mul_of_nonneg_left hradlow hs0.le
    calc s = 2 * Rm * (s * (1 / (2 * Rm))) := by field_simp
      _ ≤ 2 * Rm * (s * m.rad v) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hrad_eq : m.rad v = min 1 (infDist v m.L / 2) := rfl
  have hlo'' : 31 / 32 * r ≤ (Is (k + Sf.N₀)).P.gs * ‖x₀‖ := hlo'
  refine ⟨Fm, n₀, north, x₀, ψ₀, min s (r / 4), Φ, Λ, h, T, U, hfr, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · linarith
  · -- `s' ≤ 32 s rad`
    have hsl : min s (r / 4) ≤ s := min_le_left _ _
    have hrl : min s (r / 4) ≤ r / 4 := min_le_right _ _
    rcases le_total (infDist v m.L) 2 with hdd | hdd
    · have hre : m.rad v = infDist v m.L / 2 := by rw [hrad_eq]; exact min_eq_right (by linarith)
      have h1 : r ≤ 3 / 2 * (s * (infDist v m.L + 3 / 2 * m.rad v)) := by
        refine hrs'.trans ?_
        have := mul_le_mul_of_nonneg_left hdup hs0.le
        linarith
      have h2 : s * infDist v m.L = 2 * (s * m.rad v) := by rw [hre]; ring
      have h3 : s * (infDist v m.L + 3 / 2 * m.rad v) = s * infDist v m.L + 3 / 2 * (s * m.rad v) := by ring
      rw [h3, h2] at h1
      linarith
    · have hre : m.rad v = 1 := by rw [hrad_eq]; exact min_eq_left (by linarith)
      rw [hre]
      linarith
  · have := mul_le_mul_of_nonneg_left hsr (by positivity : (0 : ℝ) ≤ 2 * Rm)
    nlinarith
  · have hh2 : s * m.rad v ≤ 128 / 31 * ((Is (k + Sf.N₀)).P.gs * ‖x₀‖) := by linarith
    have := mul_le_mul_of_nonneg_left hh2 (by positivity : (0 : ℝ) ≤ 2 * Rm)
    nlinarith

end N2a
end ArrNear
end Approx
end EinsteinSmallDiameter
