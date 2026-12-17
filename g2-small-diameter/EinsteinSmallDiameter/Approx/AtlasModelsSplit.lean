import EinsteinSmallDiameter.Approx.AtlasParts

/-!
# First split of `fam_atlas_models2` (the charts lemma, the blow-up models lemma,
clauses (A1′)–(A8))

* `kbStd` — the seven monomials of `φ₀`, which are the frame readings of the kernel forms `k_a` (`kForm`:
  `θ∧e¹⁶, θ∧e²⁴, θ∧e³⁵, e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶` with `θ = e⁰`, `eC i = e^{i+1}`), in the order of `kForm`;
* `typeVGroup_std` — (A3): the eight diagonal sign matrices fixing `φ₀` form a `TypeVGroup kbStd`
  (finite algebra: order 8, no common fixed
  vector, invariant 3-forms = span of the seven monomials);
* `exists_famAtlas_models` — the concrete atlas and the models (outline below);
* `fam_atlas_models2'` — the statement of `fam_atlas_models2`.

**Outline of `exists_famAtlas_models` (chart families of the regimes are glued into one `ScaleAtlas`):**
(a) bulk charts `Φ̃(v) = p·exp(s vᵃE_a)·rot(s v⁰/g_s)` (`p` in a compact fundamental domain of `Π̂`, `s = c₀ρ`),
   for centres with `r_M ≥ L_T/32`: `CoverAtlas` bulk clause, `KernelAtlas` (b), `ParamAtlas`
   (`q = (p, s)`, `s ∈ [g_s, L_b]`);
(b) core charts: centres with `g_s r_Y ≤ 3R₁g_s` from a finite atlas of `{r_Y ≤ 4R₁}` dilated by `g_s`
   (`KernelAtlas` (a)); centres on the end from `endMap` and dilations, `Φ̃ = (n, endMap ∘ …)`
   (`KernelAtlas` (b) through `NearPlaneData'.lift`); inner/shell choice of `CoreRegion` by `g_s r_Y ≶ 0.6r_c`;
(c) transitions (A5) with the `ContDiffOn ℝ 2` clause: compositions of the explicit charts (group operations of
   `H`, `endMap` local inverses), `C^{2,α}` bounds from the joint smoothness of `Ψ` on compact parameter sets;
(d) models per regime (types (i)–(v) of the blow-up models lemma) with (A1′) threshold bounds, (A2) `chartY` from (b), (A4)/(A8)
   compatibility (model charts = atlas charts rescaled), (A6) `‖b‖ ≤ Dc t`, (A7) `Cu = 6` (grid argument);
(e) `grp := typeVGroup_std` for type (v) (`kb := kbStd`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The seven monomials of `φ₀` (`e⁰¹⁶, e⁰²⁴, e⁰³⁵, e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶`, unsigned), in the order of `kForm`. -/
noncomputable def kbStd : Fin 7 → Alt 3 :=
  ![elemForm ![0, 1, 6], elemForm ![0, 2, 4], elemForm ![0, 3, 5], elemForm ![1, 2, 3],
    elemForm ![1, 4, 5], elemForm ![3, 4, 6], elemForm ![2, 5, 6]]

end Approx
end EinsteinSmallDiameter
