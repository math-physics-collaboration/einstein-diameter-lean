import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlue
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTube
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesData

/-!
# Assembly of `coverFormsT_of_shellData`

Assembled here from the lemmas of the files
`ShellBoundsLeaves{Data,Cut,Loc,Torsion,Tube,Core,ShellGlue,Glue}.lean`:

* `sbla_coverFormsT` — the statement of `ShellBounds.coverFormsT_of_shellData` with the hypothesis strengthened to shell
  data WITH the lower band (`ShellLow`) and `C ≥ 1`;
* `sbla_coverFormsT_family` — the statement of `ShellBounds.coverFormsT_of_shellData` itself: its hypothesis `hS` is not
  used, the shell data are taken from `sbld_exists_shellData3` (the conclusion only asks for existence, and the theorem
  has `hI`, `hF`, `hY`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Cover forms with band data from shell data with the lower band** (from the lemmas). `C' = C_big·C`,
`K' = K_c + K_t`, `Kt` from `sblu_tubeData_bounds`; the cover forms are `φB = bulkMap^*φ_M`, `φC F = phiC S F`. -/
theorem sbla_coverFormsT {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) {C N₀ : ℝ} {K : ℝ → ℝ} (hC : 1 ≤ C)
    (hS : ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ ShellLow S) :
    ∃ (C' N₀' : ℝ) (K' Kt : ℝ → ℝ), ∀ N : ℕ, N₀' ≤ N → ∃ Cf : CoverForms (Is N) K',
      Cf.err = C' * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeData (Is N) Cf.φB Cf.err Kt := by
  obtain ⟨N1, hglue⟩ := sblsg_glue_shell hI hF hY K
  obtain ⟨Kc, N2, hKc, hc3⟩ := sblk_close3 hI hF hY K C hC
  obtain ⟨Kt3, N3, hKt3, ht3⟩ := sblk_torsion3 hI hF hY K C hC
  obtain ⟨X1, N4, hX1, hpt⟩ := sblk_pointwise hI hF hY K C hC
  obtain ⟨X2, N5, hX2, htB⟩ := sbla_torsionB hI hF hY K C hC
  obtain ⟨N6, hpos⟩ := sbla_phiM_pos hI hF hY K C hC
  obtain ⟨Kg, N7, hKg, htube⟩ := sblu_tubeData_bounds hI hF hY K C hC
  obtain ⟨N8, hid⟩ := sbla_tube_identity hI hF hY K
  set Cb : ℝ := 1 + X1 + X2 with hCb
  have hCb1 : 1 ≤ Cb := by rw [hCb]; linarith
  set M₀ : ℝ := max (max (max N₀ N1) (max N2 N3)) (max (max N4 N5) (max N6 (max N7 N8))) with hM₀
  refine ⟨Cb * C, M₀, fun A ↦ Kc A + Kt3 A, Kg, fun N hN ↦ ?_⟩
  have h0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have h1 : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have h2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have h3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have h4 : N4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have h5 : N5 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have h6 : N6 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hN)
  have h7 : N7 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    (le_trans (le_max_right _ _) hN)
  have h8 : N8 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    (le_trans (le_max_right _ _) hN)
  obtain ⟨S, hSe, hL⟩ := hS N h0
  have hSerr : 0 ≤ S.err := by
    rw [hSe, mul_assoc]
    exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have hle : S.err ≤ Cb * S.err := le_mul_of_one_le_left hSerr hCb1
  obtain ⟨φM, GM, EM, hφs, hGs, hEs, hB, hCo⟩ := hglue N h1 S hL
  have hC' : ∀ F, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM = phiC S F :=
    fun F ↦ funext fun q ↦ (hCo F q).1
  have hposM := hpos N h6 S hSe hL φM (fun p hp ↦ (hB p hp).1) (fun F q ↦ (hCo F q).1)
  have hrc : 0 < Scales.rc (Is N).P := sr_rc_pos (Is N)
  have hτ : 0 ≤ |Scales.τ₀ (Is N).P| := abs_nonneg _
  refine ⟨{ φB := TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM
            φC := fun F ↦ phiC S F
            smoothB := sbla_pull_smooth (bulkMap_smooth (Is N)) hφs
            smoothC := fun F ↦ (sblk_smooth hI N S F).1
            positiveB := fun p ↦ sbla_pull_pos (bulkMap_localDiffeo (Is N)) hposM p
            positiveC := fun F q ↦ (hpt N h4 S hSe hL F q).2.1
            invB := fun g p ↦ sbla_invB (Is N) φM g p
            invC := fun F g q ↦ (sblk_inv hI N S F g q).1
            compat := fun F q p hq hν ↦ ?_
            φ₁ := S.φ₁
            φ₁_eq := S.φ₁_eq
            bulk_eq := fun p hp ↦ (hB p (by linarith)).1
            core_eq := fun F q hq ↦ sblk_core_eq (Is N) S F q hq
            err := Cb * S.err
            close := fun F q _ ↦ ?_
            shell_torsionC := fun F q hq ↦ ?_
            shell_torsionB := fun p hp1 hp2 ↦ ?_
            close3 := fun F ↦ sbla_close3_field (Is N) S F (hc3 N h2 S hSe hL F) (fun A ↦ ?_)
            shell_torsion3 := fun F ↦ sbla_torsion3_field (Is N) S F (ht3 N h3 S hSe hL F) (fun A ↦ ?_) },
    ?_, ?_⟩
  · obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hν', hpull⟩ := sblg_compat_of_M (Is N) φM F q p hq hν
    exact ⟨U, hU, hqU, ℓ, hℓ, hℓq, hν', fun q' hq' ↦ (hpull q' hq').trans (hCo F q').1⟩
  · have hX : X1 * S.err ≤ Cb * S.err := mul_le_mul_of_nonneg_right (by rw [hCb]; linarith) hSerr
    exact (hpt N h4 S hSe hL F q).1.trans hX
  · have hX : X1 * S.err ≤ Cb * S.err := mul_le_mul_of_nonneg_right (by rw [hCb]; linarith) hSerr
    exact ((hpt N h4 S hSe hL F q).2.2 hq).trans (mul_le_mul_of_nonneg_left hX hτ)
  · have hX : X2 * S.err ≤ Cb * S.err := mul_le_mul_of_nonneg_right (by rw [hCb]; linarith) hSerr
    exact (htB N h5 S hSe hL φM hφs (fun p hp ↦ (hB p hp).1) (fun F q ↦ (hCo F q).1) p hp1 hp2).trans
      (mul_le_mul_of_nonneg_left hX hτ)
  · -- close3 constant
    have h1' : Kc A * S.err ≤ (Kc A + Kt3 A) * S.err :=
      mul_le_mul_of_nonneg_right (by linarith [hKt3 A]) hSerr
    exact h1'.trans (mul_le_mul_of_nonneg_left hle (by linarith [hKc A, hKt3 A]))
  · -- shell_torsion3 constant
    have h1' : Kt3 A * (|Scales.τ₀ (Is N).P| * S.err) ≤ (Kc A + Kt3 A) * (|Scales.τ₀ (Is N).P| * S.err) :=
      mul_le_mul_of_nonneg_right (by linarith [hKc A]) (mul_nonneg hτ hSerr)
    have h2' : (Kc A + Kt3 A) * (|Scales.τ₀ (Is N).P| * S.err) ≤
        (Kc A + Kt3 A) * (|Scales.τ₀ (Is N).P| * (Cb * S.err)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hτ) (by linarith [hKc A, hKt3 A])
    calc Kt3 A * (|Scales.τ₀ (Is N).P| * S.err) ≤ _ := h1'.trans h2'
      _ = (Kc A + Kt3 A) * |Scales.τ₀ (Is N).P| * (Cb * S.err) := by ring
  · show Cb * S.err = Cb * C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)
    rw [hSe]; ring
  · obtain ⟨hG, hE⟩ := htube N h7 S hSe hL GM EM hGs hEs (fun p hp ↦ (hB p hp).2)
      (fun F q ↦ (hCo F q).2)
    refine ⟨TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM,
      TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM,
      sbla_pull_smooth (bulkMap_smooth (Is N)) hGs, sbla_pull_smooth (bulkMap_smooth (Is N)) hEs,
      hid N h8 S hL φM GM EM hφs hGs hEs hB hCo, ?_, ?_⟩
    · exact sbla_bcs_mono hKg (mul_le_mul_of_nonneg_left hle hrc.le) hG
    · exact sbla_bcs_mono hKg (mul_le_mul_of_nonneg_left hle (mul_nonneg hτ hrc.le)) hE

/-- **The statement of `ShellBounds.coverFormsT_of_shellData`** (from `sbld_exists_shellData3` and
`sbla_coverFormsT`; the hypothesis `hS` is not needed, see the module docstring). -/
theorem sbla_coverFormsT_family {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C' N₀' : ℝ) (K' Kt : ℝ → ℝ), ∀ N : ℕ, N₀' ≤ N → ∃ Cf : CoverForms (Is N) K',
      Cf.err = C' * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeData (Is N) Cf.φB Cf.err Kt := by
  obtain ⟨C, N₀, K, hC, h⟩ := sbld_exists_shellData3 hI hF hY
  exact sbla_coverFormsT hI hF hY hC h

end Approx
end EinsteinSmallDiameter
