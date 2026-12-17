import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2

/-!
# Array geometry helpers, part 5: G1 `tra_geo` from `arrG_chart` (i), (ii)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem arrGE_geo (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) =
          arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) v ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ τ ∈ Icc (0 : ℝ) 1,
          (τ, arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) ∈
            TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (hiS hI Sf k p₀ • v16 (afVec fr.F y))) := by
  obtain ⟨N₁, Cg, -, hch⟩ := arrG_chart hI C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ fr Rm hA v hv => ?_⟩
  obtain ⟨-, hv'⟩ := hch Sf hT k p₀ fr Rm hA
  obtain ⟨hcent, hu⟩ := hv' v hv
  refine ⟨hcent, fun y hy τ hτ => ?_⟩
  have hrad0 : 0 ≤ (arrM hI Sf k p₀ fr).rad v := by
    unfold FlatModel.rad
    exact le_min zero_le_one (by have := Metric.infDist_nonneg (x := v) (s := (arrM hI Sf k p₀ fr).L); linarith)
  have hy' : ‖y‖ ≤ 37 / 20 * (arrM hI Sf k p₀ fr).rad v := by
    have := mem_ball_zero_iff.1 hy
    linarith
  exact (hu y hy').1 τ hτ

end Approx
end EinsteinSmallDiameter
