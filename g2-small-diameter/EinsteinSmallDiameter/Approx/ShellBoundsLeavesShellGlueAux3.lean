import EinsteinSmallDiameter.Approx.ShellBoundsLeavesShellGlueAux2

/-!
# `sblsg_glue_shell` and `sbla_phiM_pos`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblsga_scales (I : ConstructionInput) (hr1 : I.P.r1 = I.P.LT / 4) :
    0 < Scales.rc I.P ∧ I.P.R ≤ 3 * Scales.rc I.P / 2 ∧ 3 * Scales.rc I.P / 2 < I.P.r1 ∧
      I.P.r1 = 2 * Scales.rc I.P := by
  have h1 := I.P.LT_pos
  have h2 := I.P.R_lt_LT
  unfold Scales.rc
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sblsga_glue_shell {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K, ShellLow S →
      ∃ (φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3)
        (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φM ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM ∧
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM ∧
        (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
            (bulkProj (Is N).D p) →
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) ∧
        ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q := by
  refine ⟨0, fun N _ S hL ↦ ?_⟩
  obtain ⟨hrc, ha, ha1, hr1⟩ := sblsga_scales (Is N) (hI.r1_eq N)
  have h23 := hI.L2_eq_L3 N
  have hz2 : ∀ (g : Pihat) (p : BulkCover (Is N).D),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover (Is N).D ↦ g • p')
        (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 2)) p =
        atPoint (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 2) p := by
    intro g p; rw [TauCeti.mpullback_zero]
  have hz3 : ∀ (g : Pihat) (p : BulkCover (Is N).D),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover (Is N).D ↦ g • p')
        (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 3)) p =
        atPoint (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 3) p := by
    intro g p; rw [TauCeti.mpullback_zero]
  -- the shrunken lift of `ShellLow.split`
  have hcompat : ∀ (F : Fam) (q : CoreCover (Is N).P (Is N).AH) (p : BulkCover (Is N).D),
      3 * Scales.rc (Is N).P / 2 < (Is N).P.gs * (Is N).AH.r q.1.2 → (Is N).N.ν F q = Quotient.mk _ p →
      ∃ U : Set (CoreCover (Is N).P (Is N).AH), IsOpen U ∧ q ∈ U ∧
        ∃ ℓ : CoreCover (Is N).P (Is N).AH → BulkCover (Is N).D,
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, (Is N).N.ν F q' = Quotient.mk _ (ℓ q')) ∧
        ∀ q' ∈ U, 3 * Scales.rc (Is N).P / 2 < (Is N).P.gs * (Is N).AH.r q'.1.2 ∧
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd (Is N))) q' = atPoint (omegaOf S F) q' := by
    intro F q p hq hν
    obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hsp⟩ := hL.split F q p (by linarith) hν
    have hopen : IsOpen {q' : CoreCover (Is N).P (Is N).AH |
        3 * Scales.rc (Is N).P / 2 < (Is N).P.gs * (Is N).AH.r q'.1.2} :=
      isOpen_lt continuous_const (continuous_const.mul
        (((Is N).AH.r_continuous).comp (continuous_snd.comp continuous_subtypeVal)))
    exact ⟨U ∩ {q' | 3 * Scales.rc (Is N).P / 2 < (Is N).P.gs * (Is N).AH.r q'.1.2}, hU.inter hopen,
      ⟨hqU, hq⟩, ℓ, hℓ.mono Set.inter_subset_left, hlq, fun q' h ↦ hνU q' h.1,
      fun q' h ↦ ⟨h.2, hsp q' h.1⟩⟩
  obtain ⟨φM, hφs, hφB, hφC⟩ := sblg_glue (Is N) (3 * Scales.rc (Is N).P / 2) ha ha1 (phiAdd (Is N))
    (fun F ↦ phiC S F) (phiAdd_smooth hI N) (fun F ↦ (sblk_smooth hI N S F).1)
    (fun g p _ ↦ by rw [phiAdd_pihat_inv (Is N) h23 g]) (fun F g q ↦ (sblk_inv hI N S F g q).1)
    (fun F q p hq hν ↦ by
      obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hsp⟩ := hcompat F q p hq hν
      exact ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, fun q' h ↦ (hsp q' h).2.trans (sblk_eq_omega (Is N) S F q' (hsp q' h).1).1.symm⟩)
  obtain ⟨GM, hGs, hGB, hGC⟩ := sblg_glue (Is N) (3 * Scales.rc (Is N).P / 2) ha ha1
    (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 2) (fun F ↦ shellG S F)
    (TauCeti.IsSmoothForm.zero ∞) (fun F ↦ (sblk_smooth hI N S F).2.1)
    (fun g p _ ↦ hz2 g p) (fun F g q ↦ (sblk_inv hI N S F g q).2.1)
    (fun F q p hq hν ↦ by
      obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hsp⟩ := hcompat F q p hq hν
      refine ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, fun q' h ↦ ?_⟩
      rw [(sblk_eq_omega (Is N) S F q' (hsp q' h).1).2.1]
      rw [TauCeti.mpullback_zero]; rfl)
  obtain ⟨EM, hEs, hEB, hEC⟩ := sblg_glue (Is N) (3 * Scales.rc (Is N).P / 2) ha ha1
    (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ 3) (fun F ↦ shellE S F)
    (TauCeti.IsSmoothForm.zero ∞) (fun F ↦ (sblk_smooth hI N S F).2.2)
    (fun g p _ ↦ hz3 g p) (fun F g q ↦ (sblk_inv hI N S F g q).2.2)
    (fun F q p hq hν ↦ by
      obtain ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, hsp⟩ := hcompat F q p hq hν
      refine ⟨U, hU, hqU, ℓ, hℓ, hlq, hνU, fun q' h ↦ ?_⟩
      rw [(sblk_eq_omega (Is N) S F q' (hsp q' h).1).2.2]
      rw [TauCeti.mpullback_zero]; rfl)
  exact ⟨φM, GM, EM, hφs, hGs, hEs, fun p hp ↦ ⟨hφB p hp, (hGB p hp).trans rfl, (hEB p hp).trans rfl⟩,
    fun F q ↦ ⟨hφC F q, hGC F q, hEC F q⟩⟩

theorem sblsga_phiM_pos {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ φM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3,
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) φM) p = atPoint (phiAdd (Is N)) p) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) φM) q = atPoint (phiC S F) q) →
      ∀ x, IsPositive (φM x) := by
  obtain ⟨X, N₁, hX, hpt⟩ := sblk_pointwise hI hF hY K C hC
  obtain ⟨Cb, N₂, hbt⟩ := BulkTorsion.bulk_torsion_pointwise' hI hF
  refine ⟨max N₁ N₂, fun N hN S hS hL φM hB hCo x ↦ ?_⟩
  obtain ⟨hrc, ha, ha1, hr1⟩ := sblsga_scales (Is N) (hI.r1_eq N)
  by_cases hx : (Is N).rM x < (Is N).P.r1
  · obtain ⟨F, q, rfl⟩ := coreMap_onto (Is N) x hx
    have hpos := (hpt N (le_trans (le_max_left _ _) hN) S hS hL F q).2.1
    obtain ⟨B0, hB0⟩ := (coreMap_localDiffeo (Is N) F).isInvertible_mfderiv (by simp) q
    have h := sblsga_pull_apply (coreMap (Is N) F) φM q B0 hB0
    rw [hCo F q] at h
    rw [h] at hpos
    exact sblsga_pos_descent B0 hpos
  · push_neg at hx
    obtain ⟨p, rfl⟩ := bulkMap_onto (Is N) x (lt_of_lt_of_le (Is N).P.R_lt_r1 hx)
    rw [bulkMap_radius] at hx
    have hp := (hbt N (le_trans (le_max_right _ _) hN) p (by linarith)).1
    obtain ⟨B0, hB0⟩ := (bulkMap_localDiffeo (Is N)).isInvertible_mfderiv (by simp) p
    have h := sblsga_pull_apply (bulkMap (Is N)) φM p B0 hB0
    rw [hB p (by linarith)] at h
    rw [h] at hp
    exact sblsga_pos_descent B0 hp

end Approx
end EinsteinSmallDiameter
