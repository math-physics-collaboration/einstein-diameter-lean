import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5b
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5c
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux5

/-!
# `arrN_theta`, part d: the assembly `arrN_theta'`

`arrN_theta'` has the statement of the lemma `ArrNear.arrN_theta` (`AtlasModelsArrNear2.lean`). Proof: rescale the array
chart to the unit ball at scale `ρ = 13/10·s·rad` (`n5_traErr_jets`), read `θ̃` there from the curvature jets
(`n5_theta_of_FF`), bound the curvature jets at every point of the ball (`n5_FF_jets`: `rmin ≥ 3R` and
`rmin ≥ 0.28 s rad ≥ ρ/64` from `arrG_chart`, `arrG_rmin`), and the arithmetic `n5_arith`
(`(m̃ρ + E)(13/10 rad)^{-j} ≤ 1.3 (2Rm)³(m̃s + 2Rm E) ≤ 47 hiErr` by `hiC_num`, `g_s/ρ·(13/10 rad)^{-j} ≤ g_s/(s rad^{1+j})`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Existence Nil Models BulkTorsion Curv ChartNorm RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The arithmetic of the final bound. -/
theorem n5_arith (K₀ KF m E g s r Rm hE : ℝ) (j : ℕ) (hj : j ≤ 3) (hK₀ : 0 ≤ K₀) (hKF : 0 ≤ KF) (hm : 0 ≤ m)
    (hE0 : 0 ≤ E) (hg : 0 ≤ g) (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hrR : 1 / (2 * Rm) ≤ r) (hRm : 1 ≤ Rm)
    (hnum : (2 * Rm) ^ 3 * (m * s + E * (2 * Rm)) ≤ 36 * hE) :
    K₀ * (13 / 10 * s * r) * (KF * (m + E / (13 / 10 * s * r) + g / (13 / 10 * s * r) ^ 2)) *
      ((13 / 10 * r)⁻¹) ^ j ≤ 48 * K₀ * KF * (hE + g / (s * r ^ (j + 1))) := by
  set a := 13 / 10 * r with ha
  have ha0 : 0 < a := by positivity
  have hra : r ≤ a := by rw [ha]; linarith
  have hR0 : 0 < Rm := by linarith
  -- `a⁻¹ ^ j ≤ (2 Rm)^3`
  have hri : r⁻¹ ≤ 2 * Rm := by
    rw [inv_le_comm₀ hr (by positivity)]
    calc (2 * Rm)⁻¹ = 1 / (2 * Rm) := by rw [one_div]
      _ ≤ r := hrR
  have hr1' : 1 ≤ r⁻¹ := by rw [le_inv_comm₀ one_pos hr, inv_one]; exact hr1
  have hai : a⁻¹ ≤ r⁻¹ := inv_anti₀ hr hra
  have hpow : a⁻¹ ^ j ≤ (2 * Rm) ^ 3 := by
    calc a⁻¹ ^ j ≤ r⁻¹ ^ j := pow_le_pow_left₀ (by positivity) hai j
      _ ≤ r⁻¹ ^ 3 := pow_le_pow_right₀ hr1' hj
      _ ≤ (2 * Rm) ^ 3 := pow_le_pow_left₀ (by positivity) hri 3
  have hρ : 13 / 10 * s * r = a * s := by rw [ha]; ring
  rw [hρ]
  have hexp : K₀ * (a * s) * (KF * (m + E / (a * s) + g / (a * s) ^ 2)) * a⁻¹ ^ j =
      K₀ * KF * ((m * (a * s) + E) * a⁻¹ ^ j + g / (s * a ^ (j + 1))) := by
    rw [inv_pow, pow_succ]
    field_simp
    ring
  rw [hexp]
  -- first group
  have h1 : (m * (a * s) + E) * a⁻¹ ^ j ≤ 47 * hE := by
    have hms : m * (a * s) ≤ 13 / 10 * (m * s) := by
      have : a * s ≤ 13 / 10 * s := by rw [ha]; nlinarith
      nlinarith
    have hE2 : E ≤ E * (2 * Rm) := by nlinarith
    have hgrp : 0 ≤ m * (a * s) + E := by positivity
    calc (m * (a * s) + E) * a⁻¹ ^ j ≤ (m * (a * s) + E) * (2 * Rm) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow hgrp
      _ ≤ 13 / 10 * ((2 * Rm) ^ 3 * (m * s + E * (2 * Rm))) := by
          have hR3 : 0 ≤ (2 * Rm) ^ 3 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (show m * (a * s) + E ≤ 13 / 10 * (m * s + E * (2 * Rm)) by
            nlinarith) hR3]
      _ ≤ 47 * hE := by
          have hX0 : 0 ≤ (2 * Rm) ^ 3 * (m * s + E * (2 * Rm)) := by positivity
          linarith
  -- second group
  have h2 : g / (s * a ^ (j + 1)) ≤ g / (s * r ^ (j + 1)) := by
    apply div_le_div_of_nonneg_left hg (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hra _) hs.le
  have h3 : 0 ≤ g / (s * r ^ (j + 1)) := by positivity
  have hK : 0 ≤ K₀ * KF := by positivity
  have hE' : 0 ≤ hE := by
    have : 0 ≤ (2 * Rm) ^ 3 * (m * s + E * (2 * Rm)) := by positivity
    linarith
  calc K₀ * KF * ((m * (a * s) + E) * a⁻¹ ^ j + g / (s * a ^ (j + 1))) ≤
        K₀ * KF * (47 * hE + g / (s * r ^ (j + 1))) := by gcongr
    _ ≤ 48 * K₀ * KF * (hE + g / (s * r ^ (j + 1))) := by nlinarith

set_option maxHeartbeats 1600000 in
/-- **The lemma `arrN_theta`** (same statement; module docstring). -/
theorem arrN_theta' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 4 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀))
          (ball 0 (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
            (hiS hI Sf k p₀)) y‖ ≤
            Kθ * (hiErr Sf k + (Is (k + Sf.N₀)).P.gs /
              (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v ^ (j + 1))) := by
  obtain ⟨K₀, hK₀, hread⟩ := n5_theta_of_FF
  obtain ⟨KF, NF, hKF, hFF⟩ := n5_FF_jets hI hF
  obtain ⟨Na, Cg1, hCg1, hrmn⟩ := arrG_rmin hI C K Kt Cp
  obtain ⟨Nb, Cg2, hCg2, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨Nn, hnum⟩ := hiC_num hI 8 (by norm_num)
  obtain ⟨Nx, hNx⟩ := whn_hiRX_ge hI (4 * (Cg1 + Cg2) + 1)
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨max (max (max Na Nb) (max Nn Nx)) (max NF ⌈Ne⌉₊), 48 * K₀ * KF, by positivity, ?_⟩
  intro Sf hT k p₀ fr Rm hA v hv
  have hTa : TailHyp C K Kt Cp Na Sf := arrF_tail_mono hT (by omega)
  have hTb : TailHyp C K Kt Cp Nb Sf := arrF_tail_mono hT (by omega)
  have hNN : max (max (max Na Nb) (max Nn Nx)) (max NF ⌈Ne⌉₊) ≤ Sf.N₀ := hT.2.2.2
  have hNn : Nn ≤ Sf.N₀ := by omega
  have hNx' : Nx ≤ Sf.N₀ := by omega
  have hNF : NF ≤ k + Sf.N₀ := by omega
  have hNe : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil Ne
    have h2 : (⌈Ne⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈Ne⌉₊ ≤ k + Sf.N₀ by omega)
    linarith
  obtain ⟨hε0, hε3, hE1⟩ := hε (k + Sf.N₀) hNe
  have hX := hNx Sf hNx' k
  obtain ⟨hδ1, -⟩ := arrF_tail Sf k hCg1 (by linarith)
  obtain ⟨-, hδ2⟩ := arrF_tail Sf k hCg2 (by linarith)
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  have hRm2 : 2 ≤ Rm := hA.2.1
  have hRmX : Rm ≤ hiRX Sf k := hA.2.2.1
  have hfarL : 8 * (Rm + 2) * hiS hI Sf k p₀ ≤ Scales.Lb (Is (k + Sf.N₀)).P := hA.2.2.2.2
  have hRm0 : 0 < Rm := by linarith
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  set m := arrM hI Sf k p₀ fr with hm
  set s := hiS hI Sf k p₀ with hsdef
  set r := m.rad v with hrdef
  have hr0 : 0 < r := arrS_rad_pos m hRm0 hv
  have hr1 : r ≤ 1 := min_le_left _ _
  have hradd : r ≤ infDist v m.L / 2 := min_le_right _ _
  have hvn : ‖v‖ ≤ Rm := hv.1
  have hrb1 : 1 / (2 * Rm) ≤ r := by
    have hd : 1 / Rm ≤ infDist v m.L := hv.2
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; linarith
    · have : 1 / (2 * Rm) = (1 / Rm) / 2 := by field_simp
      rw [this]; linarith
  obtain ⟨-, hallc⟩ := hch Sf hTb k p₀ fr Rm hA
  obtain ⟨-, hu⟩ := hallc v hv
  obtain ⟨-, hwin⟩ := hrmn Sf hTa k p₀ fr Rm hA
  set c := arrCentre (Is (k + Sf.N₀)) p₀ fr s v with hcdef
  set ρ := 13 / 10 * s * r with hρdef
  have hρ0 : 0 < ρ := by positivity
  set u0 : E6 := toE6 (bulkProj (Is (k + Sf.N₀)).D c) with hu0
  -- every point of the unit ball comes from an admissible offset `u` of `arrG_chart`
  have hoff : ∀ z ∈ ball (0 : E7) 1, ∃ u : E7, ‖u‖ < 13 / 10 * r ∧ afVec fr.F u = (13 / 10 * r) • z := by
    intro z hz
    refine ⟨(arrF_afEq fr.F).symm ((13 / 10 * r) • z), ?_, by rw [← arrF_afEq_apply]; simp⟩
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  have hv16 : ∀ z : E7, s • v16 ((13 / 10 * r) • z) = ρ • v16 z := by
    intro z
    have : v16 ((13 / 10 * r) • z) = (13 / 10 * r) • v16 z := by ext i; simp [v16]
    rw [this, smul_smul, hρdef]; congr 1; ring
  have hdomρ : ∀ z ∈ ball (0 : E7) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, c) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (ρ • v16 z)) := by
    intro z hz τ hτ
    obtain ⟨u, hun, hu1⟩ := hoff z hz
    have := (hu u (by linarith)).1 τ hτ
    rwa [hu1, hv16] at this
  have hG : ∀ z ∈ ball (0 : E7) 1, toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) c ρ z)) = abxBase (Is (k + Sf.N₀)).P ρ u0 z :=
    fun z hz => abx_chartUp_base (Is (k + Sf.N₀)) c ρ z (hdomρ z hz 1 ⟨zero_le_one, le_rfl⟩)
  have hΦM : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp (Is (k + Sf.N₀)) c ρ) (ball 0 1) := by
    intro z hz
    have := abx_chart_smoothAt (Is (k + Sf.N₀)) c ρ (w := fun x => x) contDiff_id (v₀ := z) (hdomρ z hz 1 ⟨zero_le_one, le_rfl⟩)
    exact this.contMDiffWithinAt
  -- `rmin` at the base points of the unit ball
  have hδ0 : 0 ≤ Cg1 * famRatio Sf k ^ (1 / 2 : ℝ) := by
    have : 0 ≤ famRatio Sf k := div_nonneg hLT.le (Real.sqrt_nonneg _)
    positivity
  have hrmin : ∀ z ∈ ball (0 : E7) 1,
      (Is (k + Sf.N₀)).P.R < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (toE6.symm (abxBase (Is (k + Sf.N₀)).P ρ u0 z)) ∧
      ρ / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (toE6.symm (abxBase (Is (k + Sf.N₀)).P ρ u0 z)) := by
    intro z hz
    obtain ⟨u, hun, hu1⟩ := hoff z hz
    have hchart : bulkChartUp (Is (k + Sf.N₀)) c s (afVec fr.F u) = bulkChartUp (Is (k + Sf.N₀)) c ρ z := by
      rw [hu1, n5_chartUp_smul, hρdef]; congr 1; ring
    have hbase : toE6.symm (abxBase (Is (k + Sf.N₀)).P ρ u0 z) = bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) c s (afVec fr.F u)) := by
      rw [hchart, ← hG z hz, Equiv.symm_apply_apply]
    obtain ⟨-, h3R, e, he, hb⟩ := hu u (by linarith)
    rw [hbase]
    refine ⟨by linarith, ?_⟩
    have he' : ‖e‖ ≤ 1 / 4 * ‖u‖ := he.trans (by
      have := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg u); linarith)
    have hwu : ‖v + u + e‖ ≤ Rm + 3 := by
      calc ‖v + u + e‖ ≤ ‖v‖ + ‖u‖ + ‖e‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ Rm + 3 := by nlinarith [norm_nonneg u]
    obtain ⟨h1, -⟩ := hwin _ hwu
    have hd1 : infDist v m.L ≤ infDist (v + u + e) m.L + ‖u + e‖ := by
      have := Metric.infDist_le_infDist_add_dist (x := v) (y := v + u + e) (s := m.L)
      rw [dist_eq_norm] at this
      have e2 : v - (v + u + e) = -(u + e) := by abel
      rw [e2, norm_neg] at this
      exact this
    have hn1 : ‖u + e‖ ≤ 5 / 4 * ‖u‖ := (norm_add_le _ _).trans (by linarith)
    have hw' : 3 / 8 * r ≤ infDist (v + u + e) m.L := by nlinarith
    rw [hb]
    have hfac : 3 / 4 ≤ 1 - Cg1 * famRatio Sf k ^ (1 / 2 : ℝ) := by linarith
    have h0 : 0 ≤ s * infDist (v + u + e) m.L := mul_nonneg hs0.le infDist_nonneg
    calc ρ / 64 ≤ 3 / 4 * (s * (3 / 8 * r)) := by rw [hρdef]; nlinarith
      _ ≤ 3 / 4 * (s * infDist (v + u + e) m.L) := by gcongr
      _ ≤ (1 - Cg1 * famRatio Sf k ^ (1 / 2 : ℝ)) * (s * infDist (v + u + e) m.L) :=
          mul_le_mul_of_nonneg_right hfac h0
      _ ≤ _ := h1
  -- scales
  have hR1 : 1 ≤ 2 * Rm := by linarith
  have hRX : 2 * Rm ≤ 2 * hiRX Sf k := by linarith
  obtain ⟨-, hB, hK2⟩ := hnum Sf hNn k s (2 * Rm) hs0 hsLb hR1 hRX
  set E := Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) with hEdef
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hm0 : 0 ≤ Scales.mt (Is (k + Sf.N₀)).P := abx_mt_nonneg _
  have hms : Scales.mt (Is (k + Sf.N₀)).P * s ≤ 1 / 8 := by
    have h8 : 1 ≤ (2 * Rm) ^ 3 := one_le_pow₀ hR1
    have : 0 ≤ (2 * Rm) ^ 3 * (E * (2 * Rm)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h8 (mul_nonneg hm0 hs0.le)]
  have hmρ : Scales.mt (Is (k + Sf.N₀)).P * ρ ≤ 1 / 4 := by
    have : ρ ≤ 13 / 10 * s := by rw [hρdef]; nlinarith
    nlinarith
  have hρL : ρ ≤ Scales.Lb (Is (k + Sf.N₀)).P := by
    have : ρ ≤ 13 / 10 * s := by rw [hρdef]; nlinarith
    nlinarith
  -- curvature jets on the unit ball
  have hFFz := fun z (hz : z ∈ ball (0 : E7) 1) =>
    hFF (k + Sf.N₀) hNF ρ hρ0 hmρ hρL u0 z (mem_ball_zero_iff.1 hz) (hrmin z hz).1 (hrmin z hz).2
  set B := KF * (Scales.mt (Is (k + Sf.N₀)).P + E / ρ + (Is (k + Sf.N₀)).P.gs / ρ ^ 2) with hBdef
  have hB0 : 0 ≤ B := by have := (Is (k + Sf.N₀)).P.gs_pos; positivity
  obtain ⟨hEsm, hEj⟩ := hread (Is (k + Sf.N₀)) c ρ B hρ0 (by linarith) hB0 hΦM hdomρ hG
    (fun z hz => (hFFz z hz).1.contDiffWithinAt) (fun z hz j hj => (hFFz z hz).2 j hj)
  obtain ⟨htsm, htj⟩ := n5_traErr_jets (Is (k + Sf.N₀)) p₀ fr hs0 hr0 v hΦM 4 (hEsm 4)
  refine ⟨htsm, fun y hy j hj => ?_⟩
  refine (htj y hy j (by omega)).trans ?_
  have hEb := hEj _ (by
    rw [mem_ball_zero_iff, norm_smul ((13 / 10 * r)⁻¹) (arrF_afEq fr.F y), Real.norm_eq_abs,
      abs_of_pos (by positivity), LinearIsometryEquiv.norm_map]
    have := mem_ball_zero_iff.1 hy
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith) j hj
  have hcj : 0 ≤ ((13 / 10 * r)⁻¹) ^ j := by positivity
  refine (mul_le_mul_of_nonneg_right hEb hcj).trans ?_
  have hnum' : (2 * Rm) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * s + E * (2 * Rm)) ≤ 36 * hiErr Sf k := hB
  have := n5_arith K₀ KF (Scales.mt (Is (k + Sf.N₀)).P) E (Is (k + Sf.N₀)).P.gs s r Rm (hiErr Sf k) j hj hK₀ hKF hm0 hE0 (Is (k + Sf.N₀)).P.gs_pos.le hs0 hr0
    hr1 (by simpa using hrb1) (by linarith) hnum'
  exact this

end ArrNearN5
end Approx
end EinsteinSmallDiameter
