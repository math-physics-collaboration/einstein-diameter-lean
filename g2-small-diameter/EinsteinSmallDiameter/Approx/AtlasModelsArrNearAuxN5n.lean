import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5h

/-!
# `arrN_theta`, part n: THE NEAR-PLANE CURVATURE BOUND along a bulk chart

`n5_FF_near`: at a chart point `q` (`‖q‖ < 1`, scale `ρ`, `m̃ρ ≤ 1/4`) whose base point is at distance
`r = rmin ∈ [ρ/64, L_T/16)` from the planes (and `> R`), the frame components of the curvature along the chart satisfy
`‖Dʲ_q (FF ∘ abxBase ρ u)(q)‖ ≤ K (m̃ + g_s/ρ²)`, `j ≤ 3`, `K` before the family.
Mathematics: translate the nearest plane to the
base plane of its family by `L_γ`, `γ ∈ Γ` (`FF` and `abxBase` are `L_γ`-equivariant: left-invariant frame, `Γ`-invariant
curvature); in the frame-normalised chart `Ψ̂ = psiHat Fm n₀` of the base plane
`FF(Ψ̂ ξ) = Σ_{a<b} (frameCoef_{ab}(Ψ̂ ξ) − 2g_s Ω(ξ.2)(vD_a.2, vD_b.2)) e^{ab}` (`ngB_formula`), with
`|∇ᵏ frameCoef| ≤ C m̃ L_T^{−k}` (`frameCoef_jets`) and `|∇ᵏ Ω-part| ≤ C g_s |X|^{−2−k}`; the chart transition
`κ = Ψ̂⁻¹ ∘ abxBase` solves `Dκ = Σ_a abxLam_a ⊗ vD_a(κ)` (`abx_base_coframe`, `coframe_dual`), so `‖Dᵐκ‖ ≤ Cρ`
(`ODEAux1.main_aux`); Faà di Bruno with `|X| ≥ ρ/64`, `ρ ≤ 4L_T`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- **The near-plane bound of the curvature along a bulk chart** (module docstring). -/
theorem n5_FF_near (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ρ : ℝ, 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 4 →
      ∀ (u : E6) (q : E7), ‖q‖ < 1 →
      (Is N).P.R < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      ρ / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) < (Is N).P.LT / 16 →
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q‖ ≤
        K * (Scales.mt (Is N).P + (Is N).P.gs / ρ ^ 2) := by
  exact n5_FF_near' hI hF

end ArrNearN5
end Approx
end EinsteinSmallDiameter
