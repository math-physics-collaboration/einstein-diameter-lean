import EinsteinSmallDiameter.Approx.AtlasFamily
import EinsteinSmallDiameter.Approx.ReducedSplit
import EinsteinSmallDiameter.Approx.ShellBoundsTube4

/-!
# The chain to L2's hypotheses

`fam_L2Hyps3` is assembled from:
* atlas: `AtlasFamily.exists_famAtlas_models3` (`CoverAtlas3`: bulk charts in `{r ≥ r_c}`);
* torsion: `ShellBounds.fam_torsion3` (band data `TubeBounds` for bulk charts straddling `r = 2r_c`);
* kernel: `fam_kernel3` (with `kernel_volume'`, `kernel_dkappa''`, package fixed by `Yc`, `hY`);
* reduced: `ReducedSplit.fam_reduced3` (bound `redBound''`).
The family of approximate solutions comes with band data: `ShellBounds.exists_solFamilyT`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- **The approximate-kernel assumption for the explicit atlas, package fixed** (from
`kernel_volume'`, `kernel_dkappa''`). -/
theorem fam_kernel3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (G : HGeometry (Sf.datum hI) α₀) (hK : KernelAtlas hI Sf G) : Models.HKernel (Sf.datum hI) α₀ G δ₀ κ := by
  obtain ⟨C1, h1⟩ := kernel_norm2 hI hF Sf κ hκ G hK
  obtain ⟨C2, h2⟩ := kernel_volume' hI hF Sf Yc hY
  obtain ⟨C3, h3⟩ := kernel_dkappa'' hI hF Sf Yc hY κ hκ
  set C := max (max C1 C2) (max C3 0) with hC
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : C3 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC0 : 0 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨fun k a ↦ (hκ k a).1, C, hC0, fun k a ↦ (h1 k a).trans (ENNReal.ofReal_le_ofReal hC1),
    fun k σ hσ ↦ (h2 k σ hσ).trans (ENNReal.ofReal_le_ofReal ?_),
    fun k a ↦ (h3 k a).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right hC2 (sq_nonneg σ)
  · exact mul_le_mul_of_nonneg_right hC3 (abs_nonneg _)

/-- **The family of approximate solutions with band data, starting as late as wanted** (as
`ShellBounds.exists_solFamilyT` (from `ShellBoundsTube4.exists_approxSolutionT4`, also order-4 band data), with the constants `C`, `K`, `Kt` chosen BEFORE the starting index, so that a threshold
`N₁` computed from them (`AtlasFamilyLeavesBulk.exists_bulkTail`) can be imposed: `N₁ ≤ Sf.N₀`). -/
theorem exists_solFamilyT_ge (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ), ∀ N₁ : ℕ, ∃ Sf : SolFamily Is,
      Sf.C = C ∧ Sf.K = K ∧ N₁ ≤ Sf.N₀ ∧ (∀ k, TubeBounds (Sf.S k) Kt) ∧ ∀ k, TubeBounds4 (Sf.S k) Kt Cp := by
  obtain ⟨C, N₀, K, Kt, Cp, h⟩ := exists_approxSolutionT4 hI hF hY
  refine ⟨C, K, Kt, Cp, fun N₁ ↦ ?_⟩
  have hN : ∀ k : ℕ, N₀ ≤ ((k + max ⌈N₀⌉₊ N₁ : ℕ) : ℝ) := fun k ↦ by
    have h1 := Nat.le_ceil N₀
    have h2 : ((⌈N₀⌉₊ : ℕ) : ℝ) ≤ ((k + max ⌈N₀⌉₊ N₁ : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left ⌈N₀⌉₊ N₁).trans (Nat.le_add_left _ k)
    linarith
  choose S hS hT hT4 using fun k : ℕ ↦ h (k + max ⌈N₀⌉₊ N₁) (hN k)
  exact ⟨⟨max ⌈N₀⌉₊ N₁, K, C, S, hS⟩, rfl, rfl, le_max_right _ _, hT, hT4⟩

/-- **L2's hypotheses for the family** (from `ShellBounds`, `AtlasFamily`,
`ReducedSplit`, `AtlasParts`). Hypothesis `hB : BulkTail hI Sf` (bulk atlas statements hold for late
members only; supplied at the top by choosing `Sf.N₀` large, `exists_solFamilyT_ge` + `exists_bulkTail`). -/
theorem fam_L2Hyps3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (Sf : SolFamily Is) {Kt : ℝ → ℝ} (hT : ∀ k, TubeBounds (Sf.S k) Kt)
    (hB : BulkTail hI Sf) :
    Nonempty (L2Hyps (Sf.datum hI) α₀ δ₀) := by
  obtain ⟨κ, hκ⟩ := exists_kernelForms hI Sf
  obtain ⟨G, kb, K, hTr, hP, hC, hKA, hM⟩ := exists_famAtlas_models3 hI hF Yc hY Sf κ hκ hB
  exact ⟨{ Yc := Yc, κ := κ, kb := kb, K := K
           hα := by unfold α₀; norm_num
           hα1 := by unfold α₀; norm_num
           hδ := by unfold δ₀; norm_num
           hδ0 := by unfold δ₀; norm_num
           scales := fam_scales hI Sf
           G := G
           trans := hTr
           torsion := fam_torsion3 hI hF Sf G hC hT
           kernel := fam_kernel3 hI hF Sf Yc hY κ hκ G hKA
           reduced := fam_reduced3 hI hF Sf Yc hY κ hκ
           models := hM.some
           smoothFinite := fun i ↦ fam_smoothFinite' _ (by unfold α₀; norm_num) (hP i) }⟩

end Approx
end EinsteinSmallDiameter
