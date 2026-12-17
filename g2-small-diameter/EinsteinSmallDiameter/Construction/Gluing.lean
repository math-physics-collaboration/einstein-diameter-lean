import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph

/-!
# Gluing two manifolds along a partial diffeomorphism, controlled by a radius function

Generic (G).

`M` is obtained by gluing the bulk `X` and the cores `Y` along a partial diffeomorphism
`Φ : Y ⇀ X` (Tau Ceti `OpenPartialHomeomorph.glueData`, `PartialDiffeomorph.isManifold_glueData`).
Both pieces carry a radius (`r`): on `X` it is `> a`, on `Y` it is `< b`, `Φ` is
defined exactly on `{a < r_Y}`, its image is exactly `{r_X < b}`, and `Φ` preserves the radius.
This file proves (modulo lemmas) that the glued space is Hausdorff, compact, connected and second
countable under natural hypotheses on the pieces, and defines the glued radius.
-/

open scoped ContDiff Manifold
open Set Topology

namespace EinsteinSmallDiameter.Construction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace E Y]

/-- Radius data for a gluing along `Φ : Y ⇀ X`: continuous radii with
`r_X > a` on `X`, `r_Y < b` on `Y`, `source Φ = {a < r_Y}`, `target Φ = {r_X < b}`,
`r_X ∘ Φ = r_Y` on the source. -/
structure RadiusGluing (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Y X ∞) where
  rX : X → ℝ
  rY : Y → ℝ
  rX_cont : Continuous rX
  rY_cont : Continuous rY
  a : ℝ
  b : ℝ
  a_lt_b : a < b
  rX_gt : ∀ x, a < rX x
  rY_lt : ∀ y, rY y < b
  source_eq : Φ.source = {y | a < rY y}
  target_eq : Φ.target = {x | rX x < b}
  r_compat : ∀ y ∈ Φ.source, rX (Φ y) = rY y

variable {Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Y X ∞}

/-- The glued space `X ∪_Φ Y`. -/
abbrev Glued (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Y X ∞) : Type :=
  Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued

/-- The atlas of the glued space (Tau Ceti `TopCat.GlueData.chartedSpace`). -/
noncomputable abbrev gluedChartedSpace (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Y X ∞) :
    ChartedSpace E (Glued Φ) :=
  Φ.toOpenPartialHomeomorph.glueData.chartedSpace E

/-- The glued space is a smooth manifold (Tau Ceti `PartialDiffeomorph.isManifold_glueData`). -/
theorem glued_isManifold [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y] :
    letI := gluedChartedSpace Φ
    IsManifold 𝓘(ℝ, E) ∞ (Glued Φ) :=
  PartialDiffeomorph.isManifold_glueData Φ

/-- With radius data, the graph of `Φ` on its source is closed.

Proof plan: let `(yₙ, Φ yₙ) → (y, x)` with `yₙ ∈ source`. Then
`r_Y y = lim r_Y yₙ = lim r_X (Φ yₙ) = r_X x > a` (`r_compat`, continuity, `rX_gt`), so
`y ∈ source` (`source_eq`); `Φ` is continuous at `y` (`Φ.toOpenPartialHomeomorph.continuousAt`),
so `Φ yₙ → Φ y`, and `x = Φ y` by uniqueness of limits in `X` (`[T2Space X]`). Use
`isClosed_iff_clusterPt` or `isClosed_of_closure_subset` with sequences replaced by filters
(`Filter.Tendsto`, `nhds_prod_eq`); `Set.graphOn`. -/
theorem isClosed_graphOn_of_radius [T2Space X] (R : RadiusGluing Φ) :
    IsClosed (Φ.toOpenPartialHomeomorph.source.graphOn Φ.toOpenPartialHomeomorph) := by
  have hs : Φ.toOpenPartialHomeomorph.source = {y | R.a < R.rY y} := R.source_eq
  have hc : ∀ y ∈ Φ.toOpenPartialHomeomorph.source,
      R.rX (Φ.toOpenPartialHomeomorph y) = R.rY y := R.r_compat
  rw [← closure_subset_iff_isClosed]
  rintro ⟨y, x⟩ hyx
  have hsub : closure (Φ.toOpenPartialHomeomorph.source.graphOn Φ.toOpenPartialHomeomorph) ⊆
      {p : Y × X | R.rY p.1 = R.rX p.2} := by
    apply closure_minimal _ (isClosed_eq (R.rY_cont.comp continuous_fst) (R.rX_cont.comp continuous_snd))
    rintro _ ⟨y', hy', rfl⟩
    exact (hc y' hy').symm
  have h1 : R.rY y = R.rX x := hsub hyx
  have hys : y ∈ Φ.toOpenPartialHomeomorph.source := by
    rw [hs]; show R.a < R.rY y; rw [h1]; exact R.rX_gt x
  have hxy : Φ.toOpenPartialHomeomorph y = x := by
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
    have hcont := Φ.toOpenPartialHomeomorph.continuousAt hys
    have hW : Φ.toOpenPartialHomeomorph ⁻¹' U ∩ Φ.toOpenPartialHomeomorph.source ∈ 𝓝 y :=
      Filter.inter_mem (hcont.preimage_mem_nhds (hU.mem_nhds hxU))
        (Φ.toOpenPartialHomeomorph.open_source.mem_nhds hys)
    have hN : (Φ.toOpenPartialHomeomorph ⁻¹' U ∩ Φ.toOpenPartialHomeomorph.source) ×ˢ V ∈ 𝓝 (y, x) :=
      prod_mem_nhds hW (hV.mem_nhds hxV)
    obtain ⟨_, hmemN, y', hy', rfl⟩ := mem_closure_iff_nhds.1 hyx _ hN
    exact Set.disjoint_left.1 hUV hmemN.1.1 hmemN.2
  exact ⟨y, hys, by simp [hxy]⟩

/-- The glued space is Hausdorff (Tau Ceti `OpenPartialHomeomorph.t2Space_glueData`). -/
theorem glued_t2 [T2Space X] [T2Space Y] (R : RadiusGluing Φ) : T2Space (Glued Φ) :=
  OpenPartialHomeomorph.t2Space_glueData (isClosed_graphOn_of_radius R)

/-- If for some `c ∈ (a, b)` the sets `{c ≤ r_X}` and `{r_Y ≤ c}` are compact,
the glued space is compact.

Proof plan: the glued space is the union of `glueInl '' {c ≤ r_X}` and `glueInr '' {r_Y ≤ c}`: a
point `glueInl x` with `r_X x < c < b` lies in `target`, so it is `glueInr` of `Φ.symm x`
(`glueInl_apply_eq_glueInr` / `glueInr_eq_glueInl_iff`), whose radius is `< c`; symmetrically. Use
`OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq`, `IsCompact.image`,
`IsCompact.union`, `isCompact_univ_iff`. -/
theorem glued_compact (R : RadiusGluing Φ) {c : ℝ} (hac : R.a < c) (hcb : c < R.b)
    (hX : IsCompact {x | c ≤ R.rX x}) (hY : IsCompact {y | R.rY y ≤ c}) :
    CompactSpace (Glued Φ) := by
  have hs : Φ.toOpenPartialHomeomorph.source = {y | R.a < R.rY y} := R.source_eq
  have ht : Φ.toOpenPartialHomeomorph.target = {x | R.rX x < R.b} := R.target_eq
  have hc : ∀ y ∈ Φ.toOpenPartialHomeomorph.source,
      R.rX (Φ.toOpenPartialHomeomorph y) = R.rY y := R.r_compat
  refine ⟨?_⟩
  have : (univ : Set (Glued Φ)) ⊆ Φ.toOpenPartialHomeomorph.glueInl '' {x | c ≤ R.rX x} ∪
      Φ.toOpenPartialHomeomorph.glueInr '' {y | R.rY y ≤ c} := by
    intro z _
    rcases OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq Φ.toOpenPartialHomeomorph z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : c ≤ R.rX x
      · exact Or.inl ⟨x, hx, rfl⟩
      · push Not at hx
        have hxt : x ∈ Φ.toOpenPartialHomeomorph.target := by
          rw [ht]; show R.rX x < R.b; linarith
        right
        refine ⟨Φ.toOpenPartialHomeomorph.symm x, ?_, ?_⟩
        · have := hc _ (Φ.toOpenPartialHomeomorph.map_target hxt)
          rw [Φ.toOpenPartialHomeomorph.right_inv hxt] at this
          show R.rY _ ≤ c; rw [← this]; exact hx.le
        · rw [← OpenPartialHomeomorph.glueInl_apply_eq_glueInr (Φ.toOpenPartialHomeomorph.map_target hxt),
            Φ.toOpenPartialHomeomorph.right_inv hxt]
    · by_cases hy : R.rY y ≤ c
      · exact Or.inr ⟨y, hy, rfl⟩
      · push Not at hy
        have hys : y ∈ Φ.toOpenPartialHomeomorph.source := by
          rw [hs]; show R.a < R.rY y; linarith
        left
        exact ⟨Φ.toOpenPartialHomeomorph y, by
          show c ≤ R.rX _; rw [hc y hys]; exact hy.le,
          OpenPartialHomeomorph.glueInl_apply_eq_glueInr hys⟩
  exact (IsCompact.of_isClosed_subset ((hX.image Φ.toOpenPartialHomeomorph.glueInl.continuous).union
    (hY.image Φ.toOpenPartialHomeomorph.glueInr.continuous)) isClosed_univ this)

/-- If `X` is connected and every point of `Y` lies in a preconnected
subset of `Y` meeting the source of `Φ`, the glued space is connected.

Proof plan: `glueInl '' univ` is connected (`isPreconnected_univ.image`); every point
`glueInr y` lies in `glueInr '' S` with `S` preconnected meeting the source, hence meeting
`range glueInl`; conclude with `isPreconnected_of_forall_pair`/`IsPreconnected.union` and
`range_glueInl_union_range_glueInr`; `ConnectedSpace` needs `Nonempty` (from `X`). -/
theorem glued_connected [ConnectedSpace X]
    (hY : ∀ y : Y, ∃ S : Set Y, IsPreconnected S ∧ y ∈ S ∧ (S ∩ Φ.source).Nonempty) :
    ConnectedSpace (Glued Φ) := by
  let e := Φ.toOpenPartialHomeomorph
  have : Nonempty (Glued Φ) := ⟨e.glueInl (Classical.arbitrary X)⟩
  have hA : IsPreconnected (range e.glueInl) := by
    rw [← image_univ]; exact isPreconnected_univ.image _ e.glueInl.continuous.continuousOn
  have hpre : IsPreconnected (univ : Set (Glued Φ)) := by
    refine isPreconnected_of_forall (e.glueInl (Classical.arbitrary X)) ?_
    intro z _
    rcases e.exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨range e.glueInl, subset_univ _, mem_range_self _, mem_range_self _, hA⟩
    · obtain ⟨S, hS, hyS, s, hsS, hss⟩ := hY y
      have hS' : IsPreconnected (e.glueInr '' S) := hS.image _ e.glueInr.continuous.continuousOn
      refine ⟨range e.glueInl ∪ e.glueInr '' S, subset_univ _, Or.inl (mem_range_self _),
        Or.inr ⟨y, hyS, rfl⟩, hA.union (e.glueInl (e s)) (mem_range_self (e s)) ⟨s, hsS, ?_⟩ hS'⟩
      exact (OpenPartialHomeomorph.glueInl_apply_eq_glueInr hss).symm
  exact { isPreconnected_univ := hpre, toNonempty := this }

/-- The glued space of two second-countable spaces is second countable.

Proof plan: it is the union of the two open images `range glueInl`, `range glueInr`
(`isOpenEmbedding_glueInl`, `isOpenEmbedding_glueInr`, `range_glueInl_union_range_glueInr`), each
homeomorphic to a second-countable space; use
`TopologicalSpace.SecondCountableTopology.of_countable_cover` or
`Topology.IsOpenEmbedding.secondCountableTopology`-type lemmas with a countable open cover. -/
theorem glued_secondCountable [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (Glued Φ) := by
  let e := Φ.toOpenPartialHomeomorph
  have h1 : SecondCountableTopology (range e.glueInl) :=
    (e.isOpenEmbedding_glueInl.isEmbedding.toHomeomorph.symm.isEmbedding).secondCountableTopology
  have h2 : SecondCountableTopology (range e.glueInr) :=
    (e.isOpenEmbedding_glueInr.isEmbedding.toHomeomorph.symm.isEmbedding).secondCountableTopology
  let U : Bool → Set (Glued Φ) := fun b => cond b (range e.glueInl) (range e.glueInr)
  have : ∀ i, SecondCountableTopology (U i) := by
    intro i; cases i
    · exact h2
    · exact h1
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) ?_ ?_
  · intro i; cases i
    · exact e.isOpenEmbedding_glueInr.isOpen_range
    · exact e.isOpenEmbedding_glueInl.isOpen_range
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases e.exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨true, x, rfl⟩
    · exact ⟨false, y, rfl⟩

/-- The radius on the glued space (Tau Ceti `OpenPartialHomeomorph.glueDesc`). -/
noncomputable def gluedRadius (R : RadiusGluing Φ) : C(Glued Φ, ℝ) :=
  Φ.toOpenPartialHomeomorph.glueDesc ⟨R.rX, R.rX_cont⟩ ⟨R.rY, R.rY_cont⟩
    (fun y hy => R.r_compat y hy)

end EinsteinSmallDiameter.Construction
