import EinsteinSmallDiameter.Approx.AtlasModelsDefsNear
import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux4

/-!
# Structure-field lemmas of the array model and the trivial model

The fields of `FlatModel` for `mdlArr` (own + partner array, circle
direction, `arrAllowed`) and `mdlTriv` (one plane, identity).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **NF1.** A coordinate 3-plane with distinct indices has a direction of dimension `4`:
`finrank + 2 ≤ 7` (indeed `+ 3 = 7`). Plan as F1 (`cylPlane_codim`): the direction is `ker coordᵢ ⊓ ker coordⱼ ⊓ ker coordₖ`
(point `a eᵢ + b eⱼ + c eₖ`), and `p ↦ (pⁱ, pʲ, pᵏ)` is onto `ℝ³`. -/
theorem cylPlane3_codim (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) :
    Module.finrank ℝ (cylPlane3 i j k a b c).direction + 2 ≤ 7 := by
  exact NearAux.cylPlane3_codim' i j k hij hik hjk a b c

/-- **NF2.** The circle direction lies in the direction of every plane of the array model (the planes
constrain coordinates among `2..6` only; `AffineSubspace.vadd_mem_iff_mem_direction`, nonempty plane). -/
theorem arrL_transl (P : Params) (fr : ArrFrame) (s : ℝ) : ∀ Q ∈ arrL P fr s, circV ≤ Q.direction := by
  exact NearAux.arrL_transl' P fr s

/-- **NF3.** Local finiteness with `N₀ = arrN₀ P s = 2(⌈s/L_T⌉ + 1)` for `s > 0`: the planes of one array are
`2L_T/s` apart in `v⁶` (parallel), so a unit ball (`|v⁶ − c| < 1`) meets at most `⌈s/L_T⌉ + 1` of them; same for the
partner array. Plan as F3 (`mdlLall_locFin`): the set is the image of a subset of `Finset.Icc` in `j`. -/
theorem arrL_locFin (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (x : E7) :
    {Q ∈ arrL P fr s | ((Q : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {Q ∈ arrL P fr s | ((Q : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ arrN₀ P s := by
  exact NearAux.arrL_locFin' P fr s hs x

/-- **NF4 (exact invariance).** Every allowed map preserves the deleted set: `g(L) = L`.
Plan: `h ∘ arrPt = arrPt ∘ g` with `h ∈ Π̂`. (1) `h` maps planes to planes, family by family (`Pihat` normalises the
plane stabilisers: Lean `Nil.PlanesProps`/`Lattice` — the fixed sets of `hτh⁻¹`); (2) `arrPt⁻¹` of the own plane
`Φ_F L_γ σ(0,0,c₀+2j)` is `arrOwn j`, of the partner plane `Φ_F L_γ σθ₃(a₁,b₁,c₀+2j+1)` is `arrPar j` (explicit group law,
one direction: `hExpAt` closed form; other: solve for `w`); (3) since `g` is an isometry, `h`
fixes the base point of `o` (the base part of the induced map is `w_b ↦ G w_b + (base of o⁻¹h(o))`, isometric with a
sign-matrix linear part only if that base offset vanishes); (4) a deck element fixing the base point of `o`
maps the planes whose base projection contains it onto themselves, and these are exactly the two arrays (other families'
base planes `{y²=a, y⁵=b}`, `{y³=a, y⁴=b}` have the wrong parities). `⊆` and `⊇` (apply to `g⁻¹`, induced by
`h⁻¹`). -/
theorem arrAllowed_L (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (hP : P.L2 = P.L3) :
    ∀ g ∈ arrAllowed P fr s,
      g.toFun '' (⋃ Q ∈ arrL P fr s, (Q : Set E7)) = ⋃ Q ∈ arrL P fr s, (Q : Set E7) := by
  exact NearAux.arrAllowed_L' P fr s hs

/-- **NF5.** Every circle translation is allowed: `h = 1 ∈ Π̂`, `k = 0` (`signIso (sgnV 0)` is the identity),
`arrPt (v + u) = arrPt v` for `u ∈ circV` (`v16 u = 0`); `fix_phi` from `signFg_fix_phi` or `pullAlt id`. -/
theorem arrAllowed_transl (P : Params) (fr : ArrFrame) (s : ℝ) :
    ∀ u ∈ circV, ∃ g ∈ arrAllowed P fr s, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  exact NearAux.arrAllowed_transl' P fr s

/-- **NF6.** The identity is an allowed map of the trivial model: an `AllowedMap` with `A = refl`, `b = 0`
(`fix_phi`: `pullAlt` of the identity, or `signFg_fix_phi` for `sgnV 0`); the only `u ∈ ⊥` is `0`. -/
theorem trivMaps_transl : ∀ u ∈ (⊥ : Submodule ℝ E7), ∃ g ∈ trivMaps, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  exact NearAux.trivMaps_transl'

/-- The trivial model's plane has codimension 2 (from F1 `cylPlane_codim`). -/
theorem trivQ_codim : ∀ Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)), Module.finrank ℝ Q.direction + 2 ≤ 7 := by
  intro Q hQ
  rw [Set.mem_singleton_iff] at hQ
  subst hQ
  exact cylPlane_codim 4 5 (by decide) 1 0

/-- The identity preserves the plane of the trivial model. -/
theorem trivMaps_L : ∀ g ∈ trivMaps,
    g.toFun '' (⋃ Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)), (Q : Set E7)) =
      ⋃ Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)), (Q : Set E7) := by
  intro g hg
  have hid : g.toFun = id := by
    funext p
    simp [AllowedMap.toFun, hg.1, hg.2]
  rw [hid, Set.image_id]

/-- Local finiteness of the trivial model with `N₀ = 1` (one component). -/
theorem trivQ_locFin (x : E7) :
    {Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)) | ((Q : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)) | ((Q : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ 1 := by
  have hsub : {Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)) | ((Q : Set E7) ∩ ball x 1).Nonempty} ⊆ {trivQ} :=
    fun Q hQ => hQ.1
  exact ⟨(Set.finite_singleton _).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩

end Approx
end EinsteinSmallDiameter
