import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1

/-!
# Array lemma A3 `arr_weight`: follows from the geometry lemmas

`arr_weight'` (statement of `arr_weight`): on `B(v, rad v)` the chart point lies over `arrPt(p + e)`, `‖e‖ ≤ Cg (L_T/L_b)`
(`arrG_chart`), its radius is `s · dist(p + e, L)` up to the relative factor `1 ± δ`, `δ = Cr (L_T/L_b)^{1/2}` (`arrG_rmin`),
`ρ = rmin` there (`3R ≤ rmin ≤ (3/2) s (Rm + 4) < L_b`), and `dist(·, L)` is 1-Lipschitz:
`|ρ/s − dist(p, L)| ≤ δ (Rm + 4) + Cg L_T/L_b ≤ (5 Cr + Cg) hiErr` (`(L_T/L_b)^{1/2} Rm ≤ (L_T/L_b)^{7/16} ≤ hiErr`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem arrW_ratio_pos (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    0 < famRatio Sf k ∧ famRatio Sf k ≤ 1 := by
  unfold famRatio
  have hL := (Is (k + Sf.N₀)).P.LT_pos
  have h4 := whn_4LT hI (k + Sf.N₀)
  have hb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by linarith
  exact ⟨div_pos hL hb, (div_le_one hb).2 (by linarith)⟩

/-- The three powers of `f = L_T/L_b` used by the weight: `f ≤ hiErr`, `f^{1/2} ≤ hiErr`, `f^{1/2} Rm ≤ hiErr` for
`Rm ≤ hiRX`. -/
theorem arrW_ratio_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) {Rm : ℝ} (hRm : 0 ≤ Rm)
    (hRX : Rm ≤ hiRX Sf k) :
    famRatio Sf k ≤ hiErr Sf k ∧ famRatio Sf k ^ (1 / 2 : ℝ) ≤ hiErr Sf k ∧
      famRatio Sf k ^ (1 / 2 : ℝ) * Rm ≤ hiErr Sf k := by
  obtain ⟨hf0, hf1⟩ := arrW_ratio_pos hI Sf k
  set f := famRatio Sf k with hf
  have e1 : f ≤ f ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hf0 hf1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have e2 : f ^ (1 / 2 : ℝ) ≤ f ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hf0 hf1 (by norm_num)
  refine ⟨e1, e2, ?_⟩
  have hX : hiRX Sf k = (f ^ (1 / 16 : ℝ))⁻¹ := by
    unfold hiRX; rw [← hf, Real.inv_rpow hf0.le]
  have h16 : 0 < f ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hf0 _
  have h3 : f ^ (1 / 2 : ℝ) ≤ f ^ (1 / 4 : ℝ) * f ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hf0]
    exact Real.rpow_le_rpow_of_exponent_ge hf0 hf1 (by norm_num)
  have hRm' : Rm * f ^ (1 / 16 : ℝ) ≤ 1 := by
    rw [hX] at hRX
    calc Rm * f ^ (1 / 16 : ℝ) ≤ (f ^ (1 / 16 : ℝ))⁻¹ * f ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hRX h16.le
      _ = 1 := inv_mul_cancel₀ h16.ne'
  show f ^ (1 / 2 : ℝ) * Rm ≤ f ^ (1 / 4 : ℝ)
  have h14 : 0 ≤ f ^ (1 / 4 : ℝ) := (Real.rpow_pos_of_pos hf0 _).le
  calc f ^ (1 / 2 : ℝ) * Rm ≤ f ^ (1 / 4 : ℝ) * f ^ (1 / 16 : ℝ) * Rm := mul_le_mul_of_nonneg_right h3 hRm
    _ = f ^ (1 / 4 : ℝ) * (Rm * f ^ (1 / 16 : ℝ)) := by ring
    _ ≤ f ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hRm' h14
    _ = f ^ (1 / 4 : ℝ) := mul_one _

/-- **A3 `arr_weight`** (same statement), follows from `arrG_chart`, `arrG_rmin`. -/
theorem arr_weight' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ E : ℝ, Ca * arrErr hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
          |(Sf.datum hI k).ρ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (arrM hI Sf k p₀ fr).dInf p| ≤ E := by
  obtain ⟨N₁a, Cg, hCg, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨N₁b, Cr, hCr, hr⟩ := arrG_rmin hI C K Kt Cp
  refine ⟨max N₁a N₁b, 6 * Cr + Cg, fun Sf hT k p₀ fr Rm hA E hE v hv p hp => ?_⟩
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
  obtain ⟨hf1, hf2, hf3⟩ := arrW_ratio_le hI Sf k hRm0.le hRX
  obtain ⟨hfpos, hfle⟩ := arrW_ratio_pos hI Sf k
  set f := famRatio Sf k with hfdef
  set δ := Cr * f ^ (1 / 2 : ℝ) with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg hCr (Real.rpow_nonneg hfpos.le _)
  have hrad := arrS_rad_pos m hRm0 hv
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  have hpv : ‖p - v‖ < m.rad v := by rw [← dist_eq_norm]; exact hp
  have hu : ‖p - v‖ ≤ 37 / 20 * m.rad v := by linarith
  obtain ⟨-, h3R, e, he, hbase⟩ := hchv (p - v) hu
  -- the chart point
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
  -- norms
  have hvR : ‖v‖ ≤ Rm := hv.1
  have he1 : ‖e‖ ≤ Cg * f := by
    calc ‖e‖ ≤ Cg * f * ‖p - v‖ := he
      _ ≤ Cg * f * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Cg * f := mul_one _
  have hpe : ‖p + e‖ ≤ Rm + 3 := by
    have : ‖p‖ ≤ ‖v‖ + ‖p - v‖ := by
      calc ‖p‖ = ‖v + (p - v)‖ := by congr 1; abel
        _ ≤ ‖v‖ + ‖p - v‖ := norm_add_le _ _
    have := norm_add_le p e
    linarith
  obtain ⟨hlo, hhi⟩ := hw (p + e) hpe
  rw [← hbase] at hlo hhi
  -- `dist(0, L) ≤ 2`
  have h0 := (hw 0 (by simp; linarith)).1
  rw [arrS_arrPt_zero (Is (k + Sf.N₀)) p₀ fr s hA'.1, arrS_s_eq_rmin hI Sf k p₀ fr Rm hA'] at h0
  set d0 := infDist (0 : E7) m.L with hd0
  have hd00 : 0 ≤ d0 := infDist_nonneg
  have hd0le : d0 ≤ 2 := by
    by_contra hc
    push_neg at hc
    have hδ' : δ ≤ 1 / 2 := hδ
    have h1 : 1 < (1 - δ) * d0 := by nlinarith
    have : s < (1 - δ) * (s * d0) := by
      have := mul_lt_mul_of_pos_left h1 hs0
      linarith
    linarith
  set d := infDist (p + e) m.L with hddef
  have hd_le : d ≤ Rm + 5 := by
    have := infDist_le_infDist_add_dist (s := m.L) (x := p + e) (y := 0)
    rw [dist_zero_right] at this
    linarith
  have hd0' : 0 ≤ d := infDist_nonneg
  -- `ρ = rmin` at the chart point
  have hgR := arrS_two_gs_lt_R (Is (k + Sf.N₀))
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hrho : (Sf.datum hI k).ρ ((arrP hI Sf k p₀ fr m Rm) v p) = r := by
    rw [hpsi, whn_rho_bulk hI Sf k q]
    have hrg : (Is (k + Sf.N₀)).P.gs ≤ r := by linarith
    have hrL : r ≤ Scales.Lb (Is (k + Sf.N₀)).P := by
      have : r ≤ (3 / 2) * (s * (Rm + 5)) := by
        calc r ≤ (1 + δ) * (s * d) := hhi
          _ ≤ (3 / 2) * (s * (Rm + 5)) := by
            apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hd_le hs0.le) (by positivity) (by norm_num)
      nlinarith
    rw [max_eq_left hrg, min_eq_left hrL]
  have hs_eq : (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) = s := rfl
  rw [hrho, hs_eq]
  show |r / s - infDist p m.L| ≤ E
  -- `|r/s − dist(p, L)| ≤ δ d + ‖e‖`
  have hlip : |d - infDist p m.L| ≤ ‖e‖ := by
    have h1 := infDist_le_infDist_add_dist (s := m.L) (x := p + e) (y := p)
    have h2 := infDist_le_infDist_add_dist (s := m.L) (x := p) (y := p + e)
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at h2
    rw [abs_le]; constructor <;> linarith
  have hrs : |r / s - d| ≤ δ * d := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hs0]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hs0]; nlinarith
  have hfin : |r / s - infDist p m.L| ≤ δ * d + ‖e‖ := by
    calc |r / s - infDist p m.L| = |(r / s - d) + (d - infDist p m.L)| := by ring_nf
      _ ≤ |r / s - d| + |d - infDist p m.L| := abs_add_le _ _
      _ ≤ δ * d + ‖e‖ := add_le_add hrs hlip
  refine hfin.trans ?_
  have hb1 : δ * d ≤ 6 * Cr * hiErr Sf k := by
    have hf12 : 0 ≤ f ^ (1 / 2 : ℝ) := Real.rpow_nonneg hfpos.le _
    calc δ * d ≤ Cr * f ^ (1 / 2 : ℝ) * (Rm + 5) := mul_le_mul_of_nonneg_left hd_le hδ0
      _ = Cr * (f ^ (1 / 2 : ℝ) * Rm) + 5 * Cr * f ^ (1 / 2 : ℝ) := by ring
      _ ≤ Cr * hiErr Sf k + 5 * Cr * hiErr Sf k := by gcongr
      _ = 6 * Cr * hiErr Sf k := by ring
  have hb2 : ‖e‖ ≤ Cg * hiErr Sf k := he1.trans (mul_le_mul_of_nonneg_left hf1 hCg)
  have hErr : hiErr Sf k ≤ arrErr hI Sf k p₀ Rm := by
    unfold arrErr
    have : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm / hiS hI Sf k p₀ := by positivity
    linarith
  have hc0 : 0 ≤ 6 * Cr + Cg := by positivity
  calc δ * d + ‖e‖ ≤ 6 * Cr * hiErr Sf k + Cg * hiErr Sf k := add_le_add hb1 hb2
    _ = (6 * Cr + Cg) * hiErr Sf k := by ring
    _ ≤ (6 * Cr + Cg) * arrErr hI Sf k p₀ Rm := mul_le_mul_of_nonneg_left hErr hc0
    _ ≤ E := hE

end Approx
end EinsteinSmallDiameter
