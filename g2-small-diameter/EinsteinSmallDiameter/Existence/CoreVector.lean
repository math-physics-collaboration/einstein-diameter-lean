import EinsteinSmallDiameter.Existence.CoreKernel
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.CoreVectorAux

/-!
# Bochner on Ricci-flat `Y` and the core Liouville proposition for gauge pairs in components

Contents: `prodHodgeHarmonic1_eq_zero` (Bochner for families of 1-forms + `cylinder`). For
`corevector_u_prodHarmonic` and `corevector_V_zero` see
`CoreStep1.corevector_u_prodHarmonic'`, `CoreVectorV.corevector_V_zero'`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreVector

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- **Lemma (Bochner step).** A family `x ↦ β x` of smooth 1-forms on `Y` (`x ∈ ℝ³`),
`C²` in `x`, with `∑ᵢ ∂²_{xᵢ} β = Δ^H_Y β` (Hodge Laplacian of `Y`, nonnegative convention), with
`(x,y) ↦ |β x|²_y` continuous and `|β x|_y ≤ C(1+r)^δ`, `δ < 0`, vanishes.
Proof plan: `u(x,y) = |β x|²_y` satisfies `prodLaplacian u ≥ 0`:
`∑∂ᵢ²u = 2∑|∂ᵢβ|² + 2⟨β, ∑∂ᵢ²β⟩` (pointwise, in a `g_y`-orthonormal basis), and the Bochner formula
on `Y`, `Δ_Y|β|² = 2|∇β|² − 2⟨Δ^Hβ, β⟩ + 2Ric(β♯,β♯)` with `Ric = 0` (`CoreY.ricciFlat`). Tau Ceti
has Bochner only for gradients (`TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient`); route: write
`β = β♯` via the metric and prove the 1-form Weitzenböck formula with the Levi-Civita connection
(`CovariantDerivative.leviCivitaConnection`), or reduce to gradients locally when `dβ = 0`. Then
`cylinder` with `u` (bounded by `C²`, `ω(t) = (C(1+t)^δ)²`). -/
theorem prodHodgeHarmonic1_eq_zero (β : E3 → TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 1)
    (hx : ∀ y (v : TangentSpace 𝓘₄ y), ContDiff ℝ 2 (fun x => (β x).val y ![v]))
    (hjoint : Continuous fun q : E3 × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) 1 ((β q.1).val q.2) ((β q.1).val q.2))
    (heq : ∀ x y (v : TangentSpace 𝓘₄ y),
      ∑ i, iteratedFDeriv ℝ 2 (fun x' => (β x').val y ![v]) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 1 + 3 = 4 by norm_num) (β x)).val
          y ![v])
    {C δ : ℝ} (hδ : δ < 0)
    (hdecay : ∀ x y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 ((β x).val y)
      ((β x).val y) ≤ (C * (1 + Y.ah.r y) ^ δ) ^ 2) :
    ∀ x, β x = 0 :=
  -- Stages (all proved except the Bochner inequality `hodgeBochner1`, see `CoreVectorAux.lean`):
  -- `CoreVectorAux.xpart`, `CoreVectorAux.cond` (uses `cylinder`).
  CoreVectorAux.cond Y (CoreVectorAux.hodgeBochner1 Y) β hx hjoint heq hδ hdecay

end CoreVector
end Existence
end EinsteinSmallDiameter
