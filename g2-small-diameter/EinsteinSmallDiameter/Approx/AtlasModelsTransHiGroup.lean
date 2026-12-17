import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGroupAux2

/-!
# Transitions of the bulkHigh model charts: deck elements on the base

Every `h ∈ Π̂` is `L_γ ∘ Q_k` (`Pihat_subset_Aset`; the lemma on the groups `Π ⊂ Π̂`, (c)): a left translation composed with one of eight
coordinate sign automorphisms `g_k` of `H`. On the base curves this gives `TrhSign` (left translations commute with the
left-invariant flows; `g_k` maps the frame `E_a` to `±E_a`), and on the base coordinates `y², …, y⁵` the affine action
`y ↦ ε y + 2γ + s_k` of `inducedMaps`. Conversely every induced map is realised up to the central mesh.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **D1 (group theory).** Every deck element has a sign class `k` (in the order of `sgnV`/`sK`:
`1, g₃, g₂, g₁, g_σ, g_σg₃, g_σg₂, g_σg₁`; note `Ix` is ordered `1, g₁, g₂, g₃, …`: the classes `i1`, `i3` (and
`i5`, `i7`) are swapped), a lattice vector `γ` with the parities of `inducedMaps`, `TrhSign`, and the base action.
Plan: `Pihat_subset_Aset` (`h = L_c ∘ Q_k'`, `c ∈ Γ`, `mem_Gamma_iff`/`gam`); `TrhSign` part 1: for `L_c` the group
law of `H` (`Nil/Group.lean`) and `abxCFt` (`ext`, `fin_cases`, `ring`), for `g_k` (`signMap`, `Nil/Group.lean:154`) the
sign identities `ε₁ = ε₂ε₃ = ε₄ε₅`, `ε₆ = ε₃ε₄ = ε₂ε₅` (E6 indices shifted by one) checked per class; part 2:
`wPihat h = 1` iff `h ∈ Π` iff `k ≤ 3` (`Q_mem_Pi`, and `Π̂ ∖ Π` for the σ-classes: `mem_Pi_mul_iff`), and
`sgnV k 0 = true` iff `k ≥ 4` (`decide`); base action from the formulas of `L` and `g_k` (base of `H` abelian). -/
theorem trh_sign_exists (P : Params) (h : Pihat) :
    ∃ (k : Fin 8) (γ : Fin 4 → ℤ), Even (γ 0 - γ 2) ∧ Even (γ 1 - γ 3) ∧ TrhSign P h (sgnV k) ∧
      ∀ (y : H) (i : Fin 4), hY ((h.1 : Equiv.Perm H) y) (bIdx i) =
        sgnR k (bIdx i) * hY y (bIdx i) + (2 * γ i + sK k i) := by
  exact TrhGroupAux.sign_exists_aux P h

/-- **D2.** Base offset of a deck element in model coordinates: for `h` with base action
`y ↦ ε y + 2γ + s_k` (D1), the base coordinates of `trhDelta P s h (toE6 y₀)` are
`(ε_i L_i y₀ⁱ − L_i y₀ⁱ + L_i(2γ_i + s_{k,i}))/s`, i.e. those of the induced map of class `k` and lattice vector `γ`
(`inducedMaps`). Plan: `trhDelta` coordinates `bIdx i` are `s⁻¹ · L_i (h(y₀)ⁱ − y₀ⁱ)` (`trhCfInv`, `toE6`), then D1's
base action; `coordL` is `L₂` on `2, 4` and `L₃` on `3, 5`. -/
theorem trh_delta_base (P : Params) {s : ℝ} (hs : 0 < s) (h : Pihat) (y₀ : H) (k : Fin 8) (γ : Fin 4 → ℤ)
    (hbase : ∀ (y : H) (i : Fin 4), hY ((h.1 : Equiv.Perm H) y) (bIdx i) =
        sgnR k (bIdx i) * hY y (bIdx i) + (2 * γ i + sK k i)) (i : Fin 4) :
    E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y₀ (bIdx i)) - coordL P (bIdx i) * hY y₀ (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s := by
  exact TrhGroupAux.delta_base_aux P h y₀ k γ hbase i

/-- **D3.** Realisation of an induced map by a deck element, up to the central mesh: for
`g ∈ inducedMaps P y₀ s` (class `k`, lattice `γ`) there is `h = L_c ∘ Q_k'` (`c = γ`-base part plus a CENTRAL element
`(2u, 0, 0, 0, 0, 2v)`, `u ≡ v mod 2`, chosen to put the fibre coordinates of `trhDelta` within `2L_T/s` of those of
`g.b`: they move by `2u L_T/s`, `2v L_T/s` — the lattice `{(2u, 2v) : u ≡ v (2)}` has sup-covering radius `2`) with
`TrhSign P h ε`, `g.A = signIso ε`, base coordinates of `trhDelta` equal to those of `g.b` (D2 and the base formula of
`inducedMaps`). The circle coordinate of `g.b` is not matched here (it is prescribed in `mdl_transition`). -/
theorem trh_realize_exists (P : Params) (y₀ : H) {s : ℝ} (hs : 0 < s) (g : AllowedMap)
    (hg : g ∈ inducedMaps P y₀ s) :
    ∃ (h : Pihat) (ε : Fin 7 → Bool), TrhSign P h ε ∧ g.A = signIso ε ∧
      (∀ i : Fin 4, E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) = E7.coord (bIdx i) g.b) ∧
      |E7.coord 1 (trhDelta P s h (toE6 y₀)) - E7.coord 1 g.b| ≤ 2 * P.LT / s ∧
      |E7.coord 6 (trhDelta P s h (toE6 y₀)) - E7.coord 6 g.b| ≤ 2 * P.LT / s := by
  exact TrhGroupAux.realize_aux P y₀ hs g hg

end Approx
end EinsteinSmallDiameter
