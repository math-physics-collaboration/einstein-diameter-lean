import EinsteinSmallDiameter.Approx.ShellBoundsTube4Aux4
import EinsteinSmallDiameter.Approx.ShellBoundsDefs4
import EinsteinSmallDiameter.Approx.ShellBounds
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesAssembly

/-!
# Aux5 of `ShellBoundsTube4`: the assembly of `exists_approxSolutionT4`

`st4_coverFormsT4` is `ShellBoundsLeavesAssembly.sbla_coverFormsT` with in addition the order-4 band data `TubeData4`
(same cover forms, same `G = bulkMap^*G_M`, `E = bulkMap^*E_M`; the two chart bounds are taken with the sum of the two
band functions); `st4_exists` is the statement of `exists_approxSolutionT4`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- Monotonicity of `BulkChartSmall` in the band function. -/
theorem st4_bcs_monoK {I : ConstructionInput} {K K' : ℝ → ℝ} {lo : ℝ} {k : ℕ}
    {om : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k} {j : ℕ} {e : ℝ} (hK : ∀ A, K A ≤ K' A) (he : 0 ≤ e)
    (h : BulkChartSmall I K lo om j e) : BulkChartSmall I K' lo om j e := by
  intro Φ s A hs hΦ hr h1 h2 h3
  exact (h Φ s A hs hΦ hr h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK A) he))

/-- **Cover forms with band data from shell data with the lower band** (from the lemmas). `C' = C_big·C`,
`K' = K_c + K_t`, `Kt` from `sblu_tubeData_bounds`; the cover forms are `φB = bulkMap^*φ_M`, `φC F = phiC S F`. -/
theorem st4_coverFormsT4 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) {C N₀ : ℝ} {K : ℝ → ℝ} (hC : 1 ≤ C)
    (hS : ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ ShellLow S) :
    ∃ (C' N₀' : ℝ) (K' Kt : ℝ → ℝ) (Cp : ℝ), ∀ N : ℕ, N₀' ≤ N → ∃ Cf : CoverForms (Is N) K',
      Cf.err = C' * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeData (Is N) Cf.φB Cf.err Kt ∧
        TubeData4 (Is N) Cf.φB Cf.err Kt Cp := by
  obtain ⟨N1, hglue⟩ := sblsg_glue_shell hI hF hY K
  obtain ⟨Kc, N2, hKc, hc3⟩ := sblk_close3 hI hF hY K C hC
  obtain ⟨Kt3, N3, hKt3, ht3⟩ := sblk_torsion3 hI hF hY K C hC
  obtain ⟨X1, N4, hX1, hpt⟩ := sblk_pointwise hI hF hY K C hC
  obtain ⟨X2, N5, hX2, htB⟩ := sbla_torsionB hI hF hY K C hC
  obtain ⟨N6, hpos⟩ := sbla_phiM_pos hI hF hY K C hC
  obtain ⟨Kg, N7, hKg, htube⟩ := sblu_tubeData_bounds hI hF hY K C hC
  obtain ⟨N8, hid⟩ := sbla_tube_identity hI hF hY K
  obtain ⟨K4, N9, hK4, hbcs4⟩ := st4_bcs hI hF hY K C hC
  obtain ⟨Cp0, N10, hCp0, hpt4⟩ := st4_point hI hF hY K C hC
  set Cb : ℝ := 1 + X1 + X2 with hCb
  have hCb1 : 1 ≤ Cb := by rw [hCb]; linarith
  set M₀ : ℝ := max (max (max N₀ N1) (max N2 N3)) (max (max N4 N5) (max N6 (max N7 (max N8 (max N9 N10))))) with hM₀
  refine ⟨Cb * C, M₀, fun A ↦ Kc A + Kt3 A, fun A ↦ Kg A + K4 A, Cp0, fun N hN ↦ ?_⟩
  have h0 : N₀ ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h1 : N1 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h2 : N2 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h3 : N3 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h4 : N4 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h5 : N5 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h6 : N6 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h7 : N7 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h8 : N8 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h9 : N9 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
  have h10 : N10 ≤ N := le_trans (by rw [hM₀]; simp [le_max_iff]) hN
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
    ?_, ?_, ?_⟩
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
    · exact st4_bcs_monoK (fun A ↦ le_add_of_nonneg_right (hK4 A)) (mul_nonneg hrc.le (hSerr.trans hle))
        (sbla_bcs_mono hKg (mul_le_mul_of_nonneg_left hle hrc.le) hG)
    · exact st4_bcs_monoK (fun A ↦ le_add_of_nonneg_right (hK4 A))
        (mul_nonneg (mul_nonneg hτ hrc.le) (hSerr.trans hle))
        (sbla_bcs_mono hKg (mul_le_mul_of_nonneg_left hle (mul_nonneg hτ hrc.le)) hE)
  · have hG4 := hbcs4 N h9 S hSe hL GM EM hGs hEs (fun p hp ↦ (hB p hp).2) (fun F q ↦ (hCo F q).2)
    have hpt := hpt4 N h10 S hSe hL GM EM hGs hEs (fun p hp ↦ (hB p hp).2) (fun F q ↦ (hCo F q).2)
    obtain ⟨hG, hE⟩ := htube N h7 S hSe hL GM EM hGs hEs (fun p hp ↦ (hB p hp).2)
      (fun F q ↦ (hCo F q).2)
    refine ⟨TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM,
      TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM,
      sbla_pull_smooth (bulkMap_smooth (Is N)) hGs, sbla_pull_smooth (bulkMap_smooth (Is N)) hEs,
      hid N h8 S hL φM GM EM hφs hGs hEs hB hCo, ?_, ?_, ?_⟩
    · exact st4_bcs_monoK (fun A ↦ le_add_of_nonneg_left (hKg A)) (hSerr.trans hle)
        (sbla_bcs_mono hK4 hle hG4)
    · exact st4_bcs_monoK (fun A ↦ le_add_of_nonneg_right (hK4 A))
        (mul_nonneg (mul_nonneg hτ hrc.le) (hSerr.trans hle))
        (sbla_bcs_mono hKg (mul_le_mul_of_nonneg_left hle (mul_nonneg hτ hrc.le)) hE)
    · intro p hp
      exact (hpt p hp).trans (mul_le_mul_of_nonneg_left hle hCp0)

theorem tubeData4_congr (I : ConstructionInput) {φ φ' : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3}
    {err : ℝ} {Kt : ℝ → ℝ} {Cp : ℝ} (h : TubeData4 I φ err Kt Cp) (he : ∀ p, atPoint φ' p = atPoint φ p) :
    TubeData4 I φ' err Kt Cp := by
  obtain ⟨G, E, hG, hE, heq, h1, h2, h3⟩ := h
  exact ⟨G, E, hG, hE, fun p hp ↦ (he p).trans (heq p hp), h1, h2, h3⟩

/-- **`exists_approxSolutionT4`** (the statement of the lemma in `ShellBoundsTube4.lean`). -/
theorem st4_exists {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ), ∀ N : ℕ, N₀ ≤ N → ∃ S : ApproxSolution (Is N) (l4Inputs (Is N)) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeBounds S Kt ∧ TubeBounds4 S Kt Cp := by
  obtain ⟨C, N₀, K, hC, h⟩ := sbld_exists_shellData3 hI hF hY
  obtain ⟨C', N₀', K', Kt, Cp, h'⟩ := st4_coverFormsT4 hI hF hY hC h
  refine ⟨C', N₀', K', Kt, Cp, fun N hN ↦ ?_⟩
  obtain ⟨Cf, hCf, hT, hT4⟩ := h' N hN
  obtain ⟨S, hS1, hS2⟩ := approxSolution_of_coverForms_pull (Is N) Cf
  refine ⟨S, hS1.trans hCf, ?_, ?_⟩
  · unfold TubeBounds
    rw [hS1]
    exact tubeData_congr _ hT hS2
  · unfold TubeBounds4
    rw [hS1]
    exact tubeData4_congr _ hT4 hS2

end Approx
end EinsteinSmallDiameter
