import EinsteinSmallDiameter.Existence.BlowupSelect

/-!
# The contradiction pairs of the uniform estimate for the gauge pairs `(V,u)` (`ContraPairs`)

Only the structure `ContraPairs` and its restriction to subsequences remain here. The decomposition of
`thm_Eg` is in `PairContra.lean`, `BlowupPairFlat.lean`, `BlowupPairCore.lean` and
`BlowupPairPassing.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **The pairs of the contradiction argument of the uniform estimate for the gauge pairs `(V,u)`** along indices `i`, points `x`: `C¹` pairs
`(V n, u n)` with `‖V♭‖_{C^{1,α}_δ} + ‖u‖_{C^{1,α}_δ} ≤ 1`, the two `C^{0,α}_{δ;1}` norms of `𝔻̂(V,u)`
and `|∫u dμ|` tending to `0`, and `w_δ(x n)⁻¹(|V♭(x n)| + |u(x n)|) ≥ c > 0`. -/
structure ContraPairs (H : L2Hyps D α δ) (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M) where
  V : ∀ n, (y : (D (i n)).M) → TangentSpace 𝓘₇ y
  u : ∀ n, (D (i n)).M → ℝ
  smoothV : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D (i n)).φ (V n))
  smoothu : ∀ n, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (u n)
  bound : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (flatφ (D (i n)).φ (V n)) +
    (H.G.atlas (i n)).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (u n)) ≤ 1
  hD : Tendsto (fun n => (H.G.atlas (i n)).weightedNorm 0 δ 1 (diracForm (D (i n)).φ (V n) (u n)) +
    (H.G.atlas (i n)).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i n)).φ (flatφ (D (i n)).φ (V n))))) atTop (𝓝 0)
  hInt : Tendsto (fun n => |(D (i n)).intU (u n)|) atTop (𝓝 0)
  c : ℝ
  c_pos : 0 < c
  hx : ∀ n, c ≤ ((D (i n)).w δ (x n))⁻¹ *
    (formNorm ((D (i n)).φ (x n)) (flatφ (D (i n)).φ (V n) (x n)) + |u n (x n)|)

/-- Restriction of `ContraPairs` to a subsequence. -/
def ContraPairs.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (P : ContraPairs H i x) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ContraPairs H (i ∘ φ) (fun n => x (φ n)) where
  V n := P.V (φ n)
  u n := P.u (φ n)
  smoothV n := P.smoothV (φ n)
  smoothu n := P.smoothu (φ n)
  bound n := P.bound (φ n)
  hD := P.hD.comp hφ.tendsto_atTop
  hInt := P.hInt.comp hφ.tendsto_atTop
  c := P.c
  c_pos := P.c_pos
  hx n := P.hx (φ n)

-- The corresponding lemmas are `Eg_contra_seq'` (`PairContra.lean`),
-- `pair_flat_absurd''` (`BlowupPairFlat.lean`), `pair_core_absurd''` (`BlowupPairCore.lean`) and
-- `thm_Eg''` (`BlowupPairPassing.lean`, same statement as `thm_Eg`).

end Existence
end EinsteinSmallDiameter
