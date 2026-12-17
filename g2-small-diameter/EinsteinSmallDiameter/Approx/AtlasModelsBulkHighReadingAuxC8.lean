import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC7

/-!
# Reading lemmas, L7 part 4: the three lemmas of `AtlasModelsBulkHighReading.lean`
under the names `hiC_hiV_reading`, `hiC_hiIV_reading`, `hiC_hiV_kernel` (same statements).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem hiC_hiV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cr * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, holderENormOn 1 α₀ (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiC_phi_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ hreg R hRlo hRhi ε hε v hv => ?_⟩
  have hR : 0 < R := by linarith [four_lt_modelRlo Yc.ah]
  exact (h Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R hR v hv
    (hiC_mar_V hI Sf k p₀ hR hRhi v hv)).trans (ENNReal.ofReal_le_ofReal hε)

theorem hiC_hiIV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cr * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), holderENormOn 1 α₀ (ball v ((hiMIV hI Sf k p₀ t hne).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiC_phi_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ hreg t ht hc hne R hRlo hRhi ε hε v hv => ?_⟩
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hR : 0 < R := by linarith
  have hS2 := whl_modelS_ge t ht
  have hRm : 0 < min R (modelS t) := lt_min hR (by linarith)
  exact (h Sf hT.2.2.2 k p₀ hreg (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) hRm v hv
    (hiC_mar_IV hI Sf k p₀ t ht hne hR hRhi (by linarith) v hv)).trans (ENNReal.ofReal_le_ofReal hε)

theorem hiC_hiV_kernel (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Ck * hiErr Sf k ≤ ε →
        ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ a, holderENormOn 1 0 (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (κ k a) p - kbStd a) ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cr, hCr, h⟩ := hiC_kern_main hI hF
  refine ⟨N₁, Cr, fun Sf hT k p₀ hreg R hRlo hRhi ε hε κ hκ v hv a => ?_⟩
  have hR : 0 < R := by linarith [four_lt_modelRlo Yc.ah]
  exact (h Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R hR v hv
    (hiC_mar_V hI Sf k p₀ hR hRhi v hv) κ hκ a).trans (ENNReal.ofReal_le_ofReal hε)

end Approx
end EinsteinSmallDiameter
