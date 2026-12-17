import EinsteinSmallDiameter.Existence.Data

/-!
# Smooth forms have finite weighted norms: a hypothesis on the scale atlas

The lemma G1 `ScaleAtlas.weightedNorm_ne_top_of_smooth`
(`SpacesLeaves.lean`) is not proved from the abstract axioms of `ScaleAtlas` (that would need the
Riemannian geometry of the charts `Φ_x`: uniform bounds on `D²Φ_x`, `D³Φ_x` from the isometry
identity, estimated 1500+ lines). Instead it is a hypothesis `ScaleAtlas.SmoothFinite` on the atlas,
carried by `exists_spaces`, `existence_main`, `existence_main_solv`, and proved for
the concrete atlas (where the charts come from one jointly smooth map on a compact parameter set,
so the weighted norm of a fixed smooth form is a supremum of a continuous function over a compact
set).
-/

open scoped ContDiff Manifold NNReal ENNReal

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

/-- **Smooth forms have finite weighted norms in the atlas `A`**: for every degree `k`, order `j ≤ 1`, weight `δ`, power `m`
and smooth `k`-form `u` on `M`, `‖u‖_{C^{j,α}_{δ;m}} < ∞`. -/
def SmoothFinite (A : ScaleAtlas D c₀ C₀ α) : Prop :=
  ∀ (k j : ℕ), j ≤ 1 → ∀ (δ m : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k),
    TauCeti.IsSmoothForm 𝓘₇ ∞ u → A.weightedNorm j δ m u ≠ ⊤

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
