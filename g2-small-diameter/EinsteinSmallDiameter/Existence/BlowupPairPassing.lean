import EinsteinSmallDiameter.Existence.PairContra
import EinsteinSmallDiameter.Existence.BlowupPairFlat
import EinsteinSmallDiameter.Existence.BlowupPairCore

/-!
# The uniform estimate for the gauge pairs `(V,u)` assembled from the pair lemmas (pair analogue of `BlowupCorePassing.lean`)

 `thm_Eg''` has the statement of `thm_Eg`
(`UniformEstimates.lean`), which is proved by reference to it. This file sits downstream of all
pair lemmas and upstream of `UniformEstimates.lean` (nothing here imports `UniformEstimates` or
`PackageFields`), so there is no import cycle.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Uniform estimate for the gauge pairs `(V,u)` (from `Eg_contra_seq'`, `select_models`, `pair_flat_absurd''`,
`pair_core_absurd''`; same statement as `thm_Eg`).** -/
theorem thm_Eg'' (H : L2Hyps D α δ) :
    ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∀ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
        C * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ENNReal.ofReal |(D i).intU u|) := by
  by_contra hfail
  obtain ⟨i, x, hi, ⟨P⟩⟩ := Eg_contra_seq' H hfail
  obtain ⟨φ, hφ, hsel⟩ := select_models H i hi x
  have hiφ : Tendsto (i ∘ φ) atTop atTop := hi.comp hφ.tendsto_atTop
  rcases hsel with hS | hS
  · obtain ⟨S⟩ := hS
    exact pair_flat_absurd'' H hiφ S (P.comp φ hφ)
  · obtain ⟨S⟩ := hS
    exact pair_core_absurd'' H hiφ S (P.comp φ hφ)

end Existence
end EinsteinSmallDiameter
