import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3l

/-!
# Near-plane coframe, file m: `n3_end` (the end coframe bound), from jets (file j) and lower bound (file l)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **(E) the end coframe bound.** -/
theorem n3_end (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) : N3End Is := by
  obtain ⟨B1, N1, hB1, hj⟩ := n3_end_jets hI hF
  obtain ⟨B2, N2, hB2, hl⟩ := n3_end_lower hI hF Yc hY
  have hB0 : 0 < max B1 B2 := lt_of_lt_of_le one_pos (le_trans hB1 (le_max_left _ _))
  refine ⟨max B1 B2, max N1 N2, le_trans hB1 (le_max_left _ _), fun N hN Fm n₀ north x₀ ψ₀ s' Φ Λ hΦ hGH h2s hΦe hΛ hΛl => ?_⟩
  have hG := n3_ghptG_of _ _ _ _ _ _ hGH
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hc, hjet⟩ := hj N hN1 Fm n₀ north x₀ ψ₀ s' Φ Λ hG hΦe hΛ hΛl
  have htube : ∀ w ∈ ball (0 : E7) 1, ghChartW (Is N).P n₀ north x₀ ψ₀ s' w ∈ tubeDom (Is N).P := fun w hw =>
    n3_tube (Is N).P (Is N).AH north x₀ ψ₀ s' _ n₀ hG Φ hΦe hw
  refine ⟨hc, fun w hw j hj' => (hjet w hw j hj').trans (le_max_left _ _), fun w hw v => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) (hl N hN2 Fm n₀ north x₀ ψ₀ s' Λ hG htube hΛ hΛl w hw v)
  exact inv_anti₀ (by linarith) (le_max_right _ _)

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
