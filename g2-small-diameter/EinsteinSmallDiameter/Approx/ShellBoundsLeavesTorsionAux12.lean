import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux5
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux6
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux8
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux10
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux11

/-!
# `sblt_torsion_band`

Proof: a core chart `Φc` in the band is lifted (`SBLTAux1.lift_chart`) to a chart `ΦB` of the bulk cover; the
`φ_add`-reading of `ΦB` is the `ω_F`-reading of `Φc` (`SBLTAux2.omega_reading`); it has `C³` norm `≤ A + K_E(A)` (`CoreChartSmall`
of `ω_F − φ_prod`) and, by pointwise closeness (`sbltB_close`, uniform in `A`) and `sbltB_chart_metric`, is positive with metric
`≥ (4A)⁻¹`: so `ΦB` is `BulkAdmB` and `SBLTAux5.bulk_torsion_chart` applies; the torsion readings agree
(`sbltB_torsion_reading`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sbltB_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kω : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kω A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kω (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P)
        (fun q ↦ torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  obtain ⟨KE, hKE0, hKE⟩ := sbltB_E_small hI K C hC
  obtain ⟨Kb, Nb, hKb0, hKb⟩ := SBLTAux5.bulk_torsion_chart hI hF
  obtain ⟨δ₀, hδ₀, hpc⟩ := sbltP_pos_close1
  obtain ⟨Nc, hNc⟩ := sbltB_close hI hY K C hC δ₀ hδ₀
  have hC0 : 0 < C := by linarith
  obtain ⟨Ne, hε⟩ := bt_eps_small hI (min (1 / C) (1 / 64)) (by positivity)
  set A' : ℝ → ℝ := fun A ↦ max (4 * A) (A + KE A) with hA'
  refine ⟨fun A ↦ Kb (A' A), max (max Nb Nc) Ne, fun A ↦ hKb0 _, ?_⟩
  intro N hN S hS hL F Φ s A hs hΦ hr hA1 hA2 hP
  have hNb : Nb ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNc' : Nc ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hrc := sr_rc_pos (Is N)
  obtain ⟨hε0, hε3, hεδ⟩ := hε N hNe
  have hεlog : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) :=
    mul_nonneg hε0.le (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith))
  have hS' : S.err = C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by rw [hS]; ring
  have herr : S.err ≤ 1 := by
    rw [hS']
    calc _ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (hεδ.trans (min_le_left _ _)) hC0.le
      _ = 1 := by field_simp
  have herr0 : 0 ≤ S.err := by rw [hS']; positivity
  have hε64 : Scales.ε (Is N).P ≤ 1 / 64 :=
    (ChartNorm.cn_eps_le_log hε0 hε3).trans (hεδ.trans (min_le_right _ _))
  have hgs64 : (Is N).P.gs ≤ (Is N).P.LT / 64 := by
    have hLT := (Is N).P.LT_pos
    have h := hε64
    unfold Scales.ε at h
    rw [div_le_iff₀ hLT] at h
    linarith
  have hrcLT : Scales.rc (Is N).P = (Is N).P.LT / 8 := rfl
  have hLTpos := (Is N).P.LT_pos
  have hlev : ∀ p ∈ ball (0 : E7) 1, 7 * Scales.rc (Is N).P / 8 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ∧
      (Is N).P.gs * (Is N).AH.r (Φ p).1.2 < 2 * Scales.rc (Is N).P ∧
      s ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hr p hp
    refine ⟨h1, sbltB_level_lt hI N _, ?_⟩
    rcases le_max_iff.1 h3 with h | h
    · rw [hrcLT] at h1; linarith
    · exact h
  have hA : 0 < A := by
    have hmem0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
    have hne := apa_pos_ne_zero (hP 0 hmem0)
    have h0 := AtlasPartsAux4.apa4_it_le 3 0 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p)
      (j := 0) (by norm_num) hmem0
    have h0' := h0.trans hA1
    rw [enorm_iteratedFDeriv_zero'] at h0'
    by_contra hneg
    push_neg at hneg
    rw [ENNReal.ofReal_of_nonpos hneg, le_zero_iff, enorm_eq_zero] at h0'
    exact hne h0'
  have hclose : ∀ p ∈ ball (0 : E7) 1, formNorm (atPoint (phiProd (Is N).P (Is N).AH) (Φ p))
      (atPoint (omegaOf S F) (Φ p) - atPoint (phiProd (Is N).P (Is N).AH) (Φ p)) ≤ δ₀ :=
    fun p hp ↦ hNc N hNc' S hS hL F (Φ p) (hlev p hp).1
  have hmet := sbltB_chart_metric (Is N) Φ s A δ₀ hs hpc (omegaOf S F) hA hA2 hP hclose
  -- lift
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep ((Is N).N.ν F (Φ 0))
  have hR : ∀ p ∈ ball (0 : E7) 1, (Is N).P.R < (Is N).P.gs * (Is N).AH.r (Φ p).1.2 := by
    intro p hp
    have h1 := (hlev p hp).1
    have h2 := hI.R_small N
    rw [hrcLT] at h1
    linarith
  obtain ⟨ΦB, hΦBs, hΦB0, hcomm⟩ := SBLTAux1.lift_chart (Is N) F Φ hΦ.contMDiffOn hR p₀ hp₀.symm
  have hreg3 : ∀ p ∈ ball (0 : E7) 1, 3 * Scales.rc (Is N).P / 4 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 := by
    intro p hp
    have := (hlev p hp).1
    linarith
  have hom := SBLTAux2.omega_reading S hL F Φ ΦB hΦ.contMDiffOn hΦBs hreg3 hcomm
  have hrmin : ∀ p ∈ ball (0 : E7) 1, rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (ΦB p)) =
      (Is N).P.gs * (Is N).AH.r (Φ p).1.2 := by
    intro p hp
    have h1 := bulkMap_radius (Is N) (ΦB p)
    have h2 := coreMap_radius (Is N) F (Φ p)
    rw [hcomm p hp] at h1
    rw [← h1, h2]
  -- C³ norm of the φ_add reading
  have hA'1 : 4 * A ≤ A' A := le_max_left _ _
  have hA'2 : A + KE A ≤ A' A := le_max_right _ _
  have hA'pos : 0 < A' A := by linarith
  have hr' : ∀ p ∈ Metric.ball (0 : E7) 1, 3 * Scales.rc (Is N).P / 4 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ∧
      (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (Is N).P ∧
      s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r (Φ p).1.2) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hlev p hp
    refine ⟨by linarith, h2.le, le_max_of_le_right h3⟩
  have hE := hKE N S hS hL F Φ s A hs hΦ hr' hA1 hA2 hP
  have hsmE := sbltB_E_smooth hI N S F
  have hsmP := phiProd_smooth (Is N).P (Is N).AH
  have c1 : ContDiff ℝ 3 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p) :=
    ((ss_contDiff_chartReading Φ hΦ _ hsmP).const_smul _).of_le (by norm_cast)
  have c2 : ContDiff ℝ 3 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ
      (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) p) :=
    ((ss_contDiff_chartReading Φ hΦ _ hsmE).const_smul _).of_le (by norm_cast)
  have hsplit : (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p) =
      (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p) +
      (fun p ↦ s⁻¹ ^ 3 • chartReading Φ
        (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) p) := by
    funext p
    simp only [Pi.add_apply]
    rw [← smul_add]
    congr 1
    have hcr : ∀ om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3, chartReading Φ om p =
        (atPoint om (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) := fun om => rfl
    rw [hcr, hcr (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)), hcr]
    have hadd : atPoint (omegaOf S F) (Φ p) = atPoint (phiProd (Is N).P (Is N).AH) (Φ p) +
        atPoint (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) (Φ p) := by
      show _ = _ + (_ - _)
      abel
    rw [hadd]
    exact sblo_aux_pullAlt_add (mfderiv 𝓘₇ 𝓘₇ Φ p) _ _
  have hC3 : holderENormOn 3 0 (ball (0 : E7) 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p) ≤
      ENNReal.ofReal (A' A) := by
    rw [hsplit]
    refine (holderENormOn_add_le_of 3 0 _ _ _ (fun i hi x _ ↦ iteratedFDeriv_add_of_contDiff c1 c2 i hi x trivial)).trans ?_
    refine (add_le_add hA1 hE).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg (hKE0 A) herr0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : KE A * S.err ≤ KE A := by nlinarith [hKE0 A]
    linarith
  have hposB : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading ΦB (phiAdd (Is N)) p) := by
    intro p hp; rw [hom p hp]; exact (hmet p hp).1
  have hposC : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p) :=
    fun p hp ↦ (hmet p hp).1
  have hadm : BulkAdmB (Is N) ((Is N).P.LT / 64) ΦB s (A' A) := by
    refine ⟨hs, hΦBs, fun p hp ↦ ?_, ?_, fun p hp v ↦ ?_, hposB⟩
    · rw [hrmin p hp]
      obtain ⟨h1, -, h3⟩ := hlev p hp
      rw [hrcLT] at h1
      exact ⟨by linarith, h3⟩
    · rw [holderENormOn_congr_open 3 0 isOpen_ball (g := fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p)
        (fun p hp ↦ by rw [hom p hp])]
      exact hC3
    · have h1 := (hmet p hp).2 v
      rw [← hom p hp] at h1
      refine le_trans ?_ h1
      have : (A' A)⁻¹ ≤ (4 * A)⁻¹ := inv_anti₀ (by linarith) hA'1
      gcongr
  have hT := hKb N hNb ΦB s (A' A) hadm
  have hrd := sbltB_torsion_reading hI N S hL F s hs Φ ΦB hΦ.contMDiffOn hΦBs hreg3 hcomm hposB hposC
  rw [holderENormOn_congr_open 2 0 isOpen_ball (g := fun p ↦ s⁻¹ ^ 4 •
      chartReading ΦB (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) (fun p hp ↦ by
        show s⁻¹ ^ 4 • chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F)) p = _
        rw [hrd p hp])]
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  have hτ0 := abs_nonneg (Scales.τ₀ (Is N).P)
  have hKb' := hKb0 (A' A)
  have : Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ≤ S.err := by
    rw [hS']; nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hτ0) hKb'

end Approx
end EinsteinSmallDiameter
