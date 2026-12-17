import EinsteinSmallDiameter.Construction.Assembly
import EinsteinSmallDiameter.Construction.Tubes

/-!
# Scales of the family and the inputs needed from the construction

* `Params` derived scales: `m̃ = L_T/(2L₂L₃)`,
  `τ₀ = −2m̃`, `ε = g_s/L_T`, `L_b = √(L₂L₃)`, `r_c = L_T/8`.
* `FamilyScales I`: the scale relations for a sequence `I N` of construction inputs with
  `k₂ = k₃ = N + N₁` (`L₂ = L₃`, `g_s = 5m̃L_T²/π`, `L₂² = (5/3)(N+N₁)L_T²`, `r₁ = L_T/4`, `16R ≤ L_T`).
  Satisfiable together with `Params` (shift `N₁` large enough for `4L_T ≤ L₂` and `16R₁g_s ≤ L_T`).
* `L4Inputs I`: as explicit structure fields (delivered by
  the construction in `Maps.lean`): the maps of the bulk cover and of the cores into `M` with their compatibility with the
  radius and the gluing; the horizontal-lift property of `θ` (D6).
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil

namespace Scales

variable (P : Params)

/-- `m̃ = L_T/(2 L₂ L₃)` (`2m̃ = L_T/(L₂L₃)`). -/
noncomputable def mt : ℝ := P.LT / (2 * P.L2 * P.L3)
/-- `τ₀ = −2m̃`. -/
noncomputable def τ₀ : ℝ := -2 * mt P
/-- `ε = g_s/L_T`. -/
noncomputable def ε : ℝ := P.gs / P.LT
/-- `L_b = √(L₂L₃)`. -/
noncomputable def Lb : ℝ := Real.sqrt (P.L2 * P.L3)
/-- `r_c = L_T/8`. -/
noncomputable def rc : ℝ := P.LT / 8

end Scales

/-- **The family of scales**, `k₂ = k₃ = N + N₁` (the scale relations; `R = R₁ g_s` with a
fixed `R₁`, and the radius relation `16 R ≤ L_T` needed by `Assembly.isPathConnected_rmin_gt`). -/
structure FamilyScales (I : ℕ → ConstructionInput) : Prop where
  L2_eq_L3 : ∀ N, (I N).P.L2 = (I N).P.L3
  gs_eq : ∀ N, (I N).P.gs = 5 * Scales.mt (I N).P * (I N).P.LT ^ 2 / Real.pi
  /-- `k₂ = k₃ = N + N₁` (the shift `N₁` makes the family compatible with `Params`: `4L_T ≤ L₂` and
  `16 R₁ g_s ≤ L_T` hold from the first member on). -/
  L2_sq : ∃ N₁ : ℕ, ∀ N, (I N).P.L2 ^ 2 = 5 / 3 * ((N + N₁ : ℕ) : ℝ) * (I N).P.LT ^ 2
  r1_eq : ∀ N, (I N).P.r1 = (I N).P.LT / 4
  R_eq : ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ N, (I N).P.R = R₁ * (I N).P.gs
  R_small : ∀ N, 16 * (I N).P.R ≤ (I N).P.LT

/-- **What the approximate-solution part needs from the construction** (the covering maps and
the horizontal lift D6). Each field is a statement about the glued construction. -/
structure L4Inputs (I : ConstructionInput) where
  /-- The covering of the bulk part of `M` by the bulk cover. -/
  bulkMap : BulkCover I.D → I.sevenManifold.M
  bulkMap_smooth : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ bulkMap
  bulkMap_localDiffeo : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ bulkMap
  bulkMap_invariant : ∀ (g : Pihat) p, bulkMap (g • p) = bulkMap p
  bulkMap_radius : ∀ p, I.rM (bulkMap p) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)
  bulkMap_onto : ∀ x : I.sevenManifold.M, I.P.R < I.rM x → ∃ p, bulkMap p = x
  /-- The coverings of the four cores. -/
  coreMap : Fam → CoreCover I.P I.AH → I.sevenManifold.M
  coreMap_smooth : ∀ F, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (coreMap F)
  coreMap_localDiffeo : ∀ F, IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (coreMap F)
  coreMap_invariant : ∀ F (g : coreGroup) q, coreMap F (g • q) = coreMap F q
  coreMap_radius : ∀ F q, I.rM (coreMap F q) = I.P.gs * I.AH.r q.1.2
  coreMap_onto : ∀ x : I.sevenManifold.M, I.rM x < I.P.r1 → ∃ F q, coreMap F q = x
  /-- Compatibility with the gluing map `ν` of `NearPlaneData`. -/
  coreMap_bulkMap : ∀ F q p, I.P.R < I.P.gs * I.AH.r q.1.2 →
    I.N.ν F q = Quotient.mk _ p → coreMap F q = bulkMap p
  /-- **D6, horizontal lifts** (`θ̃` is a connection form): every continuous path in `H° ∩ {r > R}`
  lifts to a continuous path in the bulk cover starting at any prescribed point over its origin
  (horizontality is what bounds the length; only existence of a lift is stated here). -/
  lift : ∀ (γ : C(unitInterval, H)) (p : BulkCover I.D), bulkProj I.D p = γ 0 →
    (∀ t, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (γ t)) →
    ∃ γ' : C(unitInterval, BulkCover I.D), γ' 0 = p ∧ ∀ t, bulkProj I.D (γ' t) = γ t

end Approx
end EinsteinSmallDiameter
