import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasFamilyLeavesBulk
import EinsteinSmallDiameter.Approx.AtlasFamilyLeavesEnd
import EinsteinSmallDiameter.Approx.AtlasFamilyLeavesCpt
import EinsteinSmallDiameter.Approx.AtlasTransGeneric

/-!
# Lemmas of the atlas chart families

Per family type (bulk `B*`, core end `CE*`, core compact `CC*`): smoothness
of the raw family on valid pieces, compactness of the parameter set, the scale-atlas clauses (`GoodScaleChart`), the
clauses of `CoverAtlas3` and `KernelAtlas`, and the existence of finitely many valid pieces covering the regime
(`r ≥ 3r_c/2`, `3R/2 ≤ r ≤ 3r_c/2`, `r ≤ 3R/2`). Then transitions (A5) and models (A1′)–(A8) for every atlas all of
whose charts are family charts (`IsFamChart`): the lemmas `famAtlas_transitions`, `famAtlas_models`
(the blow-up models lemma). Monotonicity in the constants: `GoodScaleChart.mono`,
`CoverClause3.mono`, `KernelClause.mono`.

Constants: `c₀` is common to all families (each lemma gives a threshold, the parent takes the minimum); `C₀`, `A₀`, `A₁`
may depend on `c₀` (and on the bound `Cy` of the core compact pieces), never on the member `k` or the piece.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-! ### Transitions and models for atlases made of family charts -/

/-- A chart `Φ` of member `k` is a **family chart**: a bulk, core end or core compact chart of a valid piece, with
parameter in the parameter set. -/
def IsFamChart (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (c₀ Cy : ℝ) (Φ : E7 → (Sf.datum hI k).M) : Prop :=
  (∃ B : BulkPiece (Is (k + Sf.N₀)), BulkPieceOK _ c₀ B ∧ ∃ q ∈ bulkKp _ c₀ B, Φ = bulkPsi _ c₀ B q) ∨
  (∃ B : CoreEndPiece (Is (k + Sf.N₀)), CoreEndPieceOK _ c₀ B ∧ ∃ q ∈ coreEndKp _ c₀ B, Φ = coreEndPsi _ c₀ B q) ∨
  (∃ B : CoreCptPiece (Is (k + Sf.N₀)), CoreCptPieceOK _ c₀ Cy B ∧ ∃ q ∈ coreCptKp _ c₀ B, Φ = coreCptPsi _ c₀ B q)

/-- **Every family chart has a raw chart** (from `bulk_raw`, `coreEnd_raw`, `coreCpt_raw`), with one constant. -/
theorem isFamChart_raw (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hB : BulkTail hI Sf) :
    ∃ cR > 0, ∀ c₀ ∈ Set.Ioc 0 cR, ∀ Cy : ℝ, ∃ A, 0 < A ∧ ∀ k (Φ : E7 → (Sf.datum hI k).M),
      IsFamChart hI Sf k c₀ Cy Φ → ∃ raw, RawChart (Sf.datum hI k) c₀ A (Φ 0) Φ raw := by
  obtain ⟨c1, hc1, h1⟩ := bulk_raw hI hF Sf Yc hY hB
  obtain ⟨c2, hc2, h2⟩ := coreEnd_raw hI hF Sf Yc hY
  obtain ⟨c3, hc3, h3⟩ := coreCpt_raw hI hF Sf Yc hY
  refine ⟨min c1 (min c2 c3), lt_min hc1 (lt_min hc2 hc3), fun c₀ hc₀ Cy => ?_⟩
  obtain ⟨A1, hA1, k1⟩ := h1 c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩
  obtain ⟨A2, hA2, k2⟩ := h2 c₀ ⟨hc₀.1, hc₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨A3, hA3, k3⟩ := h3 c₀ ⟨hc₀.1, hc₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ Cy
  refine ⟨max A1 (max A2 A3), lt_max_of_lt_left hA1, fun k Φ hΦ => ?_⟩
  rcases hΦ with ⟨B, hB, q, hq, rfl⟩ | ⟨B, hB, q, hq, rfl⟩ | ⟨B, hB, q, hq, rfl⟩
  · exact (k1 k B hB q hq).imp fun _ hr => hr.mono hA1 (le_max_left _ _)
  · exact (k2 k B hB q hq).imp fun _ hr => hr.mono hA2 ((le_max_left _ _).trans (le_max_right _ _))
  · exact (k3 k B hB q hq).imp fun _ hr => hr.mono hA3 ((le_max_right _ _).trans (le_max_right _ _))

/-- **(A5) Transitions for every scale atlas all of whose charts are family charts** (from
`isFamChart_raw` and the generic `transition_of_rawChart` (`AtlasTransGeneric.lean`), with the comparison of `ρ` at `x` and at
`y = Φ_x(p)` from the atlas clause `rho_compare`). -/
theorem famAtlas_transitions (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hB : BulkTail hI Sf) :
    ∃ cT > 0, ∀ c₀ ∈ Set.Ioc 0 cT, ∀ Cy : ℝ, ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
      (∀ k x, IsFamChart hI Sf k c₀ Cy ((G.atlas k).chart x)) → AtlasTransitions G := by
  obtain ⟨cR, hcR, hR⟩ := isFamChart_raw hI hF Sf Yc hY hB
  refine ⟨min cR (1 / 2), lt_min hcR (by norm_num), fun c₀ hc₀ Cy G hG hfam => ?_⟩
  have hc1 : c₀ < 1 := lt_of_le_of_lt (hc₀.2.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨A, hA, hraw⟩ := hR c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ Cy
  obtain ⟨r₁, hr₁, CT, hT⟩ := transition_of_rawChart c₀ A α₀ alpha0_le_one hc₀.1 hc1 hA
  refine ⟨r₁, hr₁, CT, fun i x p hp => ?_⟩
  have hp' : p ∈ ball (0 : E7) c₀ := hG ▸ hp
  obtain ⟨rx, hrx⟩ := hraw i _ (hfam i x)
  obtain ⟨ry, hry⟩ := hraw i _ (hfam i ((G.atlas i).chart x p))
  rw [(G.atlas i).chart_zero] at hrx hry
  have hρ := (G.atlas i).rho_compare x p hp
  have h := hT _ x _ _ _ rx ry hrx hry hρ.1 hρ.2 p hp' rfl
  rw [← hG] at h
  exact h

/-- **Lemma M (the blow-up models lemma, (A1′)–(A4), (A6)–(A8)).** Models in threshold form for every scale atlas all of whose
charts are family charts. The regime decomposition is as follows (the flat model charts are
(types (ii)–(v) of the blow-up models lemma) exponential charts around the nearest plane point `o_i` in the radial gauge, one per ball
`U' ⋐ ℝⁿ ∖ L'`, and the deleted sets `L'` are `FlatModel`s). Regimes (threshold `t`, `s = ρ(x)`):
core `g_s/s ≥ max(t, C/R_i)` (`GoodCore`, explicit `Ψ(t, y) = coreMap F (n_x·nScale(s t), y)`, common `chartY` = unit-scale
normalised compact charts and unit-scale unwrapped end charts `endMap ∘ ghZ(x(y) + c·w_x, ψ(y) + c·w⁰)`; uniform bounds of `Y`
needed by L4 itself although (A2) asks none); coarse uncapped (types (ii)–(iv) outside the good ranges, error `≲ t^{1/2}`,
size `S(t) = t^{-1/4}`); good type (iii) (`t ≤ r/L_T ≤ 1/t`, `N₀ ≤ Nc t`); good type (v) (`r/L_b ≥ t`, cap `L_b/s ≤ 1/t`,
`typeVGroup_std`). (A8) and (A4) follow the route of `transition_of_rawChart` (raw model charts + `isometry_transfer'`). -/
theorem famAtlas_models (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hB : BulkTail hI Sf)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ cM > 0, ∀ c₀ ∈ Set.Ioc 0 cM, ∀ Cy : ℝ, ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
      (∀ k x, IsFamChart hI Sf k c₀ Cy ((G.atlas k).chart x)) →
      ∃ K : ℝ → ℝ, Nonempty (ModelAmendments (Sf.datum hI) α₀ Yc.ah κ kbStd K G) := by
  -- From the field `models` of `BulkTail` (lemmas: `AtlasModelsLeaves*.lean`) and `isFamChart_raw`.
  obtain ⟨cR, hcR, hR⟩ := isFamChart_raw hI hF Sf Yc hY hB
  obtain ⟨cM, hcM, hM⟩ := hB.models Yc.ah hY κ hκ
  refine ⟨min cR cM, lt_min hcR hcM, fun c₀ hc₀ Cy G hG hfam => ?_⟩
  obtain ⟨A, hA, hraw⟩ := hR c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ Cy
  refine hM c₀ ⟨hc₀.1, hc₀.2.trans (min_le_right _ _)⟩ A hA G hG fun k x => ?_
  have h := hraw k _ (hfam k x)
  rwa [(G.atlas k).chart_zero] at h

end Approx
end EinsteinSmallDiameter
