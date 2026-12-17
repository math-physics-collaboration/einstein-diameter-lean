import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW2c
import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx

/-!
# AtlasModelsCoreReadingCrudeAuxW6a: CR1 `coC_target_close`

`dt¹²³ − coreReading = −κ² Σ dtʲ ∧ ẑ_j` (`w2_coreReading`), `κ = 1/R`; jets of `ẑ_j = zTerm` from `zTerm_props`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW6

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingW2 ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem coC_target_close' (Yc : CoreY) :
    ∀ Cy : ℝ, ∃ Cq₀ : ℝ, ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ R : ℝ, 4 ≤ R → ∀ y : Yc.ah.Y,
        ContDiff ℝ 2 (fun p ↦ coreReading (coMC Yc chartY hc R) y p) ∧
        holderENormOn 1 α₀ (ball 0 (1 / 2))
          (fun p ↦ elemForm ![1, 2, 3] - coreReading (coMC Yc chartY hc R) y p) ≤ ENNReal.ofReal (Cq₀ / R ^ 2) := by
  intro Cy
  obtain ⟨CY, hCY0, hCY⟩ := zTerm_props Cy
  set b : Fin 7 → ℝ := fun m => ‖wedgeL 2 (tfm m : Alt 1)‖ * CY with hb
  refine ⟨4 * (b 1 + b 2 + b 3), fun chartY hc R hR y => ?_⟩
  have hR0 : 0 < R := by linarith
  have hκ : (coMC Yc chartY hc R).κ = 1 / R := by
    unfold coMC
    exact coreMdl_κ Yc.ah chartY hc (by positivity) (by rw [div_le_one hR0]; linarith)
  have hch : (coMC Yc chartY hc R).chartY = chartY := rfl
  have hread : ∀ p, coreReading (coMC Yc chartY hc R) y p = (elemForm ![1, 2, 3] : Alt 3) + (1 / R) ^ 2 •
      ((ContinuousAlternatingMap.wedge (tfm 1) (zTerm Yc.ah (chartY y) 0 p) +
        ContinuousAlternatingMap.wedge (tfm 2) (zTerm Yc.ah (chartY y) 1 p)) +
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm Yc.ah (chartY y) 2 p)) := fun p => by
    rw [w2_coreReading, hκ, hch]
  set G : E7 → Alt 3 := fun p =>
      (ContinuousAlternatingMap.wedge (tfm 1) (zTerm Yc.ah (chartY y) 0 p) +
        ContinuousAlternatingMap.wedge (tfm 2) (zTerm Yc.ah (chartY y) 1 p)) +
        ContinuousAlternatingMap.wedge (tfm 3) (zTerm Yc.ah (chartY y) 2 p) with hG
  have hz := fun j => hCY Yc.ah chartY hc y j
  have hGcd : ContDiff ℝ ∞ G := by
    have h1 := fun (m : Fin 7) (j : Fin 3) =>
      (wedgeL 2 (tfm m : Alt 1)).contDiff.comp (hz j).1
    exact ((h1 1 0).add (h1 2 1)).add (h1 3 2)
  constructor
  · have : (fun p ↦ coreReading (coMC Yc chartY hc R) y p) = fun p => (elemForm ![1, 2, 3] : Alt 3) + (1 / R) ^ 2 • G p :=
      funext hread
    rw [this]
    exact (contDiff_const.add (hGcd.const_smul _)).of_le (by simp)
  · have hJ : JB 3 (ball (0 : E7) 1) G (b 1 + b 2 + b 3) := by
      have h1 := fun (m : Fin 7) (j : Fin 3) => ((hz j).2).clm isOpen_ball (wedgeL 2 (tfm m : Alt 1))
      exact ((h1 1 0).add isOpen_ball (h1 2 1)).add isOpen_ball (h1 3 2)
    have hJ2 := hJ.smul_const isOpen_ball (-((1 / R) ^ 2))
    have hf : (fun p ↦ elemForm ![1, 2, 3] - coreReading (coMC Yc chartY hc R) y p) =
        fun p => (-((1 / R) ^ 2)) • G p := by
      funext p; rw [hread p, sub_add_cancel_left]; exact (neg_smul _ _).symm
    rw [hf]
    refine (lawTerm_holder (hGcd.const_smul _) hJ2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have : (1 / R) ^ 2 * (4 * (b 1 + b 2 + b 3)) = 4 * (b 1 + b 2 + b 3) / R ^ 2 := by field_simp
    nlinarith [this]

end CrudeW6
end Approx
end EinsteinSmallDiameter
