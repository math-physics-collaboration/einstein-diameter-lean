import EinsteinSmallDiameter.Existence.BlowupEg
import EinsteinSmallDiameter.Existence.BlowupFlat

/-!
# Coefficients of pairs on `ℝ⁷` (`pairCoef`)

The pair cases of the uniform estimate for the gauge pairs `(V,u)` are in `BlowupPairFlat.lean`, `BlowupPairCore.lean`; this file keeps `pairCoef` and its two proved lemmas.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The 8 coefficients `(V⁰, …, V⁶, u)` of a pair on `ℝ⁷` (the ordering of `dhatSymbol`: index `7`
is `u`). -/
noncomputable def pairCoef (V : E7 → E7) (u : E7 → ℝ) (p : E7) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 => if h : k.val < 7 then E7.coord ⟨k.val, h⟩ (V p) else u p

/-- **Lemma.** Equal coefficients give equal pairs. Proof: components `k < 7` give the coordinates of
`V` (`E7.coord`, `EuclideanSpace` ext), component `7` gives `u`. -/
theorem pairCoef_inj {V : E7 → E7} {u : E7 → ℝ} {p q : E7}
    (h : pairCoef V u p = pairCoef V u q) : V p = V q ∧ u p = u q := by
  have h' : ∀ k : Fin 8, (pairCoef V u p) k = (pairCoef V u q) k := fun k => by rw [h]
  refine ⟨E7.ext fun i => ?_, ?_⟩
  · have := h' ⟨i.val, by omega⟩
    simpa [pairCoef, i.isLt] using this
  · simpa [pairCoef] using h' 7

/-- **Lemma.** The zero pair has zero coefficients. -/
theorem pairCoef_zero {V : E7 → E7} {u : E7 → ℝ} {p : E7} (hV : V p = 0) (hu : u p = 0) :
    pairCoef V u p = 0 := by
  ext k
  by_cases hk : k.val < 7
  · simp [pairCoef, hk, hV]
  · simp [pairCoef, hk, hu]

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

-- The pair passing lemmas are `lem_passing_flat_pair'`,
-- `pair_flat_absurd''` (`BlowupPairFlat.lean`) and `lem_passing_core_pair''`, `pair_core_absurd''`
-- (`BlowupPairCore.lean`).

end Existence
end EinsteinSmallDiameter
