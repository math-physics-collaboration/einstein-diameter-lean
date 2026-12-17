import EinsteinSmallDiameter.Approx.AtlasModelsDefs
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux3
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux4

/-!
# Structure-field lemmas of the concrete flat models

The fields of `FlatModel` for `mdlV` (type (v), all base planes,
`inducedMaps`) and `mdlIV` (coarse type (iv), the cluster `mdlLcl`, `clusterMaps`) are these lemmas; the models are built
from them in `AtlasModelsDefsModels.lean`. All finite algebra / elementary geometry of `ℝ⁷`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **F1.** A plane `cylPlane i j a b` with `i ≠ j` has a direction of dimension `5`, so
`finrank + 2 ≤ 7`. Plan: the direction is `ker coordᵢ ⊓ ker coordⱼ` (`AffineSubspace.direction_of_nonempty`, a point:
`a • eᵢ + b • eⱼ`); its finrank is `≤ 5` since it misses `span{eᵢ, eⱼ}` (`Submodule.finrank_add_le_finrank_add_finrank`, or
`LinearMap.finrank_range_add_finrank_ker` for `p ↦ (pⁱ, pʲ)`, surjective onto `ℝ²`). -/
theorem cylPlane_codim (i j : Fin 7) (hij : i ≠ j) (a b : ℝ) :
    Module.finrank ℝ (cylPlane i j a b).direction + 2 ≤ 7 := by
  exact FieldsAux.cylPlane_codim' i j hij a b

/-- **F2.** The collapsed directions lie in the direction of every base plane: for `u ∈ fibreV` and `p` in
the plane, `p + u` is in the plane (`u²..u⁵ = 0`, and `famIJ f` consists of base indices); `AffineSubspace.vadd_mem_iff_mem_direction`.
(The direction is computed for the NONEMPTY plane: `a • e_i + b • e_j` is a point.) -/
theorem bplane_transl (P : Params) (y : H) (s : ℝ) : ∀ Q ∈ mdlLall P y s, fibreV ≤ Q.direction := by
  exact fun Q => by
    rintro ⟨q, rfl⟩
    exact FieldsAux.cyl_transl _ _ (FieldsAux.famIJ_prop q.1).1 (FieldsAux.famIJ_prop q.1).2.1
      (FieldsAux.famIJ_prop q.1).2.2 _ _

/-- **F3.** Local finiteness with `N₀ = 16` when `0 < s ≤ L_b`, `L₂ = L₃`: two disjoint base planes are
`≥ L_b/s ≥ 1` apart and parallel planes of one family `≥ 2L_b/s ≥ 2`, so a unit ball meets at most `2 × 2` planes of each of
the four families (at most 4 in total). Plan: a plane `(f, m, n)` meeting `ball x 1` has
`|L(2m + δ)/s − c₁| < 1` and `|L(2n + δ')/s − c₂| < 1` for the two normal coordinates `c₁, c₂` of `x` shifted by `y`; at most
two integers `m` (resp. `n`) satisfy this; the set is the image of a subset of `Fin 4 × Finset.Icc … ×ˢ Finset.Icc …`
(`Set.Finite.subset`, `Set.ncard_le_ncard`, `Set.ncard_image_le`). -/
theorem mdlLall_locFin (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (x : E7) :
    {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ 16 := by
  exact FieldsAux.mdlLall_locFin' P y s hs x

/-- **F4.** The induced maps preserve the deleted set of type (v) EXACTLY: `g(L) = L` for
`L = ⋃ mdlLall`. Plan: in base coordinates `u = Lᵢ yⁱ + s vⁱ`, `g` acts by `u ↦ G_k u + L(2γ + s_k)` (`G_k` the base signs);
the image of the plane `(f, m, n)` is a plane `(f, m', n')` with the same normal coordinates (the signs preserve the pairs
`famIJ f`, and `2γ + s_k` has the parities that keep each family's offsets in their classes: `γ₀ ≡ γ₂`, `γ₁ ≡ γ₃` mod 2;
); `⊆` and `⊇` (apply to `g⁻¹`, which is again induced). Needs `s ≠ 0`. -/
theorem inducedMaps_L (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) :
    ∀ g ∈ inducedMaps P y s,
      g.toFun '' (⋃ Q ∈ mdlLall P y s, (Q : Set E7)) = ⋃ Q ∈ mdlLall P y s, (Q : Set E7) := by
  exact FieldsAux.inducedMaps_L' P y s hs.pos.ne'

/-- **F5.** Every translation by `u ∈ fibreV` is induced: class `k = 0` (`sgnV 0` is all `false`, so
`signIso (sgnV 0) = refl`, `LinearIsometryEquiv.ext`), `γ = 0`, base part of `b = u` zero. The `fix_phi` field of the
`AllowedMap` is `pullAlt id stdPhi = stdPhi` (or `signFg_fix_phi` for `signIso (sgnV 0) ∈ signFg`). -/
theorem inducedMaps_transl (P : Params) (y : H) (s : ℝ) :
    ∀ u ∈ fibreV, ∃ g ∈ inducedMaps P y s, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  exact FieldsAux.inducedMaps_transl' P y s

/-- **F6.** No non-zero vector is fixed by the linear parts of all induced maps: for each `k` the map with
`γ = 0` (and the base part of `b` prescribed, other parts `0`) is induced, with `fix_phi` from `signFg_fix_phi`
(`signIso (sgnV k) ∈ signFg`: `List.getD`, `List.mem_map`); then `signFg_noFixed` (`AtlasModelsLeavesGroup`, lemma G2). -/
theorem inducedMaps_noFixed (P : Params) (y : H) (s : ℝ) :
    ∀ u : E7, (∀ g ∈ inducedMaps P y s, g.A u = u) → u = 0 := by
  exact FieldsAux.inducedMaps_noFixed' P y s

/-- **F7.** Every translation by `u ∈ fibreV` preserves the cluster: as F5, and `p ↦ p + u` maps each plane
`cylPlane i j a b` (`i, j` base indices) onto itself (`AffineSubspace.vadd_mem_iff_mem_direction` with F2). -/
theorem clusterMaps_transl (P : Params) (y : H) (s W : ℝ) :
    ∀ u ∈ fibreV, ∃ g ∈ clusterMaps P y s W, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  exact FieldsAux.clusterMaps_transl' P y s W
    (fun Q hQ => bplane_transl P y s Q hQ.1)

/-- The base planes have codimension 2 (from F1: the two indices of `famIJ f` differ). -/
theorem bplane_codim (P : Params) (y : H) (s : ℝ) :
    ∀ Q ∈ mdlLall P y s, Module.finrank ℝ Q.direction + 2 ≤ 7 := by
  rintro _ ⟨⟨f, m, n⟩, rfl⟩
  exact cylPlane_codim _ _ (by fin_cases f <;> simp [famIJ]) _ _

end Approx
end EinsteinSmallDiameter
