import EinsteinSmallDiameter.MainStatement
import EinsteinSmallDiameter.Construction.Params
import EinsteinSmallDiameter.Construction.Tubes
import EinsteinSmallDiameter.Construction.Prequantum
import EinsteinSmallDiameter.Assembly.DiameterH
import TauCeti.Geometry.Manifold.Instances.Quotient

/-!
# The bulk of `M`: the quotient `Π̃ \ P̃|_{r > R}`

This is the part of `M` over `(X₆ ∖ ⋃{r_P ≤ R})/σ`.

**Input** (`BulkDatum`): an equivariant prequantum datum (`EqPrequantumDatum`)
over `H°` for the group `Π̂` acting by `actPihat` with orientation character `wPihat`, with total
space modelled on `ℝ⁷`. Its existence for the curvature `F` is not treated here.

**Construction.** `BulkCover = {p ∈ P̃ : r(π̃ p) > R}` (an open subset of `P̃`), on which `Π̂` acts by
the lifts; `Bulk = Π̂ \ BulkCover` (Tau Ceti `TauCeti.instIsManifoldQuotient`). The radius
`rBulk` descends from `r ∘ π̃`.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

/-- The bulk input: an equivariant prequantum circle bundle over `H°` for the curvature `F`, with
the action of `Π̂`. -/
abbrev BulkDatum (P : Params) (F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2) :=
  EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F Pihat actPihat wPihat P.gs 𝓘(ℝ, E7)

variable {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F)

/-- The radius `r ∘ π̃` on the total space. -/
noncomputable def rTot (p : D.P) : ℝ := rmin P.L2 P.L3 P.LT ((D.proj p : HcircOpens) : H)

theorem continuous_rTot : Continuous (rTot D) :=
  (continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp
    (continuous_subtypeVal.comp D.proj_smooth.continuous)

/-- `r ∘ π̃` is invariant under the lifted action. -/
theorem rTot_lift (g : Pihat) (p : D.P) : rTot D (D.lift g p) = rTot D p := by
  simp only [rTot, D.proj_lift, actPihat_apply_coe]
  exact rmin_Pihat g.2 _

/-- The open set `{p : r(π̃ p) > R}` of the total space. -/
def bulkCoverOpens : TopologicalSpace.Opens D.P :=
  ⟨{p | P.R < rTot D p}, isOpen_lt continuous_const (continuous_rTot D)⟩

/-- `BulkCover = P̃|_{r > R}`. -/
abbrev BulkCover : Type := bulkCoverOpens D

instance : SMul Pihat (BulkCover D) :=
  ⟨fun g p => ⟨D.lift g p, by
    show P.R < rTot D (D.lift g p)
    rw [rTot_lift]; exact p.2⟩⟩

@[simp] theorem coe_smul_bulkCover (g : Pihat) (p : BulkCover D) :
    ((g • p : BulkCover D) : D.P) = D.lift g p := rfl

instance : MulAction Pihat (BulkCover D) where
  one_smul p := Subtype.ext (D.lift_one p)
  mul_smul g h p := Subtype.ext (D.lift_mul g h p)

/-- The projection `BulkCover → H` (interface: the coordinates `y` of the bulk). -/
def bulkProj (p : BulkCover D) : H := ((D.proj p.1 : HcircOpens) : H)

/-- The lifted action is by smooth maps.

Proof plan: `ContMDiffConstSMul` asks `ContMDiff (g • ·)` on `BulkCover`; it is the restriction of
`D.lift_smooth g` to the open subset, with values in the open subset: `ContMDiff.comp`,
`contMDiff_subtypeVal` and `ContMDiff.codRestrict`-type lemmas for `Opens`
(`TopologicalSpace.Opens.contMDiff_iff`-style, or `contMDiff_inclusion`). -/
instance bulk_contMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, E7) ∞ Pihat (BulkCover D) := by
  
  refine ⟨fun g => ?_⟩
  have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : BulkCover D => D.lift g p.1) :=
    (D.lift_smooth g).comp contMDiff_subtypeVal
  exact (ContMDiff.subtypeVal_comp_iff (bulkCoverOpens D) _).1 h

/-- The action is by homeomorphisms (each `g • ·` is continuous).

Proof plan: `ContMDiff.continuous` of the maps of `bulk_contMDiffConstSMul`, or directly
`(D.lift_smooth g).continuous` restricted (`Continuous.subtype_mk`). -/
instance bulk_continuousConstSMul : ContinuousConstSMul Pihat (BulkCover D) := by
  
  refine ⟨fun g => ?_⟩
  exact (bulk_contMDiffConstSMul D).contMDiff_const_smul g |>.continuous

/-- The action is free.

Proof plan: if `g • p = p` then `g` fixes `π̃ p ∈ H°` (`D.proj_lift`, `actPihat_apply_coe`), so
`g = 1` by `Pihat_free_on_Hcirc`. `IsCancelSMul` from freeness: `g • p = h • p ⇒ (h⁻¹g) • p = p`. -/
instance bulk_isCancelSMul : IsCancelSMul Pihat (BulkCover D) := by
  
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  intro p
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h : g • p = p := MulAction.mem_stabilizer_iff.1 hg
  have h1 : D.lift g p.1 = p.1 := congrArg Subtype.val h
  have h2 := congrArg (fun q => ((D.proj q : HcircOpens) : H)) h1
  simp only [D.proj_lift, actPihat_apply_coe] at h2
  exact Subtype.ext (Pihat_free_on_Hcirc g.2 (D.proj p.1).2 h2)

/-- The action is properly discontinuous.

Proof plan: for compact `K, L ⊂ BulkCover`, the images `π̃ K, π̃ L` in `H` are compact, and
`g • K ∩ L ≠ ∅` implies `g '' π̃K ∩ π̃L ≠ ∅` (`D.proj_lift`); apply `Pihat_properlyDiscontinuous` to
the compact `π̃K ∪ π̃L` (finitely many `g ∈ Π̂`), and use injectivity of `g ↦ g.1`. -/
instance bulk_properlyDiscontinuousSMul : ProperlyDiscontinuousSMul Pihat (BulkCover D) := by
  
  refine ⟨fun {K L} hK hL => ?_⟩
  have hf : Continuous (bulkProj D) :=
    continuous_subtypeVal.comp (D.proj_smooth.continuous.comp continuous_subtypeVal)
  have hKL : IsCompact (bulkProj D '' K ∪ bulkProj D '' L) :=
    (hK.image hf).union (hL.image hf)
  have hfin := Pihat_properlyDiscontinuous hKL
  have hinj : Set.InjOn (fun g : Pihat => (g : Equiv.Perm H))
      ((fun g : Pihat => (g : Equiv.Perm H)) ⁻¹'
        {π : Equiv.Perm H | π ∈ Pihat ∧ ((π : H → H) '' (bulkProj D '' K ∪ bulkProj D '' L) ∩
          (bulkProj D '' K ∪ bulkProj D '' L)).Nonempty}) :=
    fun a _ b _ h => Subtype.ext h
  refine (hfin.preimage hinj).subset ?_
  rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
  have h : (g.1 : H → H) (bulkProj D p) = bulkProj D (g • p) := by
    simp [bulkProj, D.proj_lift]
  refine ⟨g.2, g.1 (bulkProj D p), ⟨bulkProj D p, Or.inl ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
  rw [h]
  exact Or.inr ⟨g • p, hq, rfl⟩

instance : LocallyCompactSpace (BulkCover D) := ChartedSpace.locallyCompactSpace E7 _

/-- The bulk of `M`: `Π̂ \ P̃|_{r > R}`. A smooth 7-manifold by
`TauCeti.instIsManifoldQuotient`, Hausdorff by `t2Space_of_properlyDiscontinuousSMul_of_t2Space`. -/
abbrev Bulk : Type := MulAction.orbitRel.Quotient Pihat (BulkCover D)

example : IsManifold 𝓘(ℝ, E7) ∞ (Bulk D) := inferInstance
example : T2Space (Bulk D) := inferInstance

/-- The radius on the bulk (`r` away from the cores). -/
noncomputable def rBulk : Bulk D → ℝ :=
  Quotient.lift (fun p : BulkCover D => rTot D p) (by
    rintro p q ⟨g, rfl⟩
    exact rTot_lift D g q)

theorem continuous_rBulk : Continuous (rBulk D) :=
  continuous_quot_lift _ ((continuous_rTot D).comp continuous_subtypeVal)

theorem rBulk_gt (x : Bulk D) : P.R < rBulk D x := by
  induction x using Quotient.inductionOn with
  | h p => exact p.2

/-- `rot (n * 2π) = id` for integers `n`. -/
theorem rot_int_mul_two_pi (n : ℤ) (p : D.P) : D.rot ((n : ℝ) * (2 * Real.pi)) p = p := by
  have hnat : ∀ m : ℕ, ∀ p : D.P, D.rot ((m : ℝ) * (2 * Real.pi)) p = p := by
    intro m
    induction m with
    | zero => intro p; simpa using D.rot_zero p
    | succ k ih =>
      intro p
      have : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, D.rot_add, ih, D.rot_two_pi]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnat m p
  · have h := D.rot_add ((m : ℝ) * (2 * Real.pi)) (-((m : ℝ) * (2 * Real.pi))) p
    rw [add_neg_cancel, D.rot_zero, hnat] at h
    simpa [neg_mul] using h.symm

/-- Every point of a fibre is `rot t q` with `t ∈ [0, 2π]`. -/
theorem exists_rot_Icc {p q : D.P} (h : D.proj p = D.proj q) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), p = D.rot t q := by
  obtain ⟨t, ht⟩ := D.fibre_orbit q p h.symm
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hp 0 t, ?_, ?_⟩
  · have := toIcoMod_mem_Ico hp 0 t
    exact ⟨this.1, by linarith [this.2]⟩
  · have h1 : t = toIcoMod hp 0 t + (toIcoDiv hp 0 t : ℝ) * (2 * Real.pi) := by
      have := self_sub_toIcoMod hp 0 t
      rw [zsmul_eq_mul] at this
      linarith
    rw [ht]
    conv_lhs => rw [h1]
    rw [D.rot_add, rot_int_mul_two_pi]

/-- The projection of the circle bundle is proper over compact sets of the base (the fibres are
circles, and the bundle is locally trivial). -/
theorem isCompact_proj_preimage {K0 : Set HcircOpens} (hK0 : IsCompact K0) :
    IsCompact (D.proj ⁻¹' K0) := by
  have : T2Space H := isOpenEmbedding_toE6.isEmbedding.t2Space
  have hT2 : T2Space HcircOpens := inferInstance
  have hlc : LocallyCompactSpace HcircOpens := ChartedSpace.locallyCompactSpace E6 _
  choose U hU s hs hsec using D.local_section
  have hV : ∀ b, ∃ V ∈ 𝓝 b, V ⊆ U b ∧ IsCompact V := fun b => by
    obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds (hU b)
    exact ⟨V, hV, hVU, hVc⟩
  choose V hVn hVU hVc using hV
  obtain ⟨t, -, htc⟩ := hK0.elim_nhds_subcover V (fun b _ => hVn b)
  have hcomp : IsCompact (⋃ i ∈ t, (fun q : ℝ × HcircOpens => D.rot q.1 (s i q.2)) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ (K0 ∩ V i))) := by
    refine t.isCompact_biUnion fun i _ => ?_
    refine (isCompact_Icc.prod (hK0.inter_right (hVc i).isClosed)).image_of_continuousOn ?_
    refine D.rot_smooth_joint.continuous.comp_continuousOn
      (continuousOn_fst.prodMk (((hs i).continuousOn).comp continuousOn_snd ?_))
    intro q hq
    exact hVU i hq.2.2
  refine hcomp.of_isClosed_subset (hK0.isClosed.preimage D.proj_smooth.continuous) ?_
  intro p hp
  have hp' : D.proj p ∈ K0 := hp
  obtain ⟨i, hi, hiV⟩ := Set.mem_iUnion₂.1 (htc hp')
  obtain ⟨τ, hτ, hpτ⟩ := exists_rot_Icc D (q := s i (D.proj p)) (p := p)
    (by rw [hsec i _ (hVU i hiV)])
  exact Set.mem_iUnion₂.2 ⟨i, hi, (τ, D.proj p), ⟨hτ, hp', hiV⟩, hpτ.symm⟩

/-- The parts `{r ≥ c}` of the bulk are compact for `c > R`.

Proof plan: by `exists_compact_fundamental` every point of `H` is moved into a compact `K` by
`Π̂`; the set `K ∩ {r ≥ c}` is compact (closed in compact, `continuous_rmin`) and contained in `H°`
(`rmin_pos_iff`); its preimage under the principal bundle `π̃` is compact (fibres are circles:
cover by local sections `D.local_section`, finitely many, and use the compact image of
`(s, t) ↦ rot t (sec s)` on `[0, 2π]`); its image in `Bulk` contains `{rBulk ≥ c}` and is compact
(`IsCompact.image`, `continuous_quot_mk`); a closed subset of a compact set is compact. -/
theorem bulk_isCompact_ge {c : ℝ} (hc : P.R < c) : IsCompact {x : Bulk D | c ≤ rBulk D x} := by
  
  have : T2Space H := isOpenEmbedding_toE6.isEmbedding.t2Space
  have hrc := continuous_rmin P.L2_pos P.L3_pos P.LT_pos
  obtain ⟨K, hK, hKf⟩ := exists_compact_fundamental
  set K'' : Set H := K ∩ {y | c ≤ rmin P.L2 P.L3 P.LT y} with hK''
  have hK''c : IsCompact K'' := hK.inter_right (isClosed_le continuous_const hrc)
  set K0 : Set HcircOpens := (Subtype.val : HcircOpens → H) ⁻¹' K'' with hK0
  have hK0c : IsCompact K0 := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hK''c using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      refine ⟨⟨y, ?_⟩, hy, rfl⟩
      exact (rmin_pos_iff P.L2_pos P.L3_pos P.LT_pos y).1 (lt_of_lt_of_le (lt_trans P.R_pos hc) hy.2)
  have hC : IsCompact {p : BulkCover D | c ≤ rTot D p ∧ bulkProj D p ∈ K} := by
    have hcomp := isCompact_proj_preimage D hK0c
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hcomp using 1
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, h1⟩
    · intro hp
      have hp1 : ((D.proj p : HcircOpens) : H) ∈ K := hp.1
      have hp2 : c ≤ rTot D p := hp.2
      exact ⟨⟨p, lt_of_lt_of_le hc hp2⟩, ⟨hp2, hp1⟩, rfl⟩
  have himg : IsCompact (Quotient.mk (MulAction.orbitRel Pihat (BulkCover D)) ''
      {p : BulkCover D | c ≤ rTot D p ∧ bulkProj D p ∈ K}) := hC.image continuous_quot_mk
  refine himg.of_isClosed_subset (isClosed_le continuous_const (continuous_rBulk D)) ?_
  intro x hx
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨π, hπ, hπK⟩ := hKf (bulkProj D p)
    refine ⟨(⟨π, hπ⟩ : Pihat) • p, ⟨?_, ?_⟩, Quotient.sound (a := (⟨π, hπ⟩ : Pihat) • p) (b := p) ⟨(⟨π, hπ⟩ : Pihat), rfl⟩⟩
    · show c ≤ rTot D (D.lift _ p)
      rw [rTot_lift]; exact hx
    · show ((D.proj (D.lift _ p.1) : HcircOpens) : H) ∈ K
      rw [D.proj_lift]; exact hπK

/-- The bundle projection is open. -/
theorem proj_isOpenMap : IsOpenMap D.proj := by
  rw [isOpenMap_iff_nhds_le]
  intro p
  obtain ⟨U, hU, s, hs, hsec⟩ := D.local_section (D.proj p)
  obtain ⟨t, ht⟩ := D.fibre_orbit p (s (D.proj p)) (by rw [hsec _ (mem_of_mem_nhds hU)])
  have hc : ContinuousAt (fun x => D.rot (-t) (s x)) (D.proj p) := by
    have h1 : ContinuousAt s (D.proj p) := hs.continuousOn.continuousAt hU
    exact (D.rot_smooth (-t)).continuous.continuousAt.comp h1
  have h0 : D.rot (-t) (s (D.proj p)) = p := by
    rw [ht, ← D.rot_add, neg_add_cancel, D.rot_zero]
  intro W hW
  rw [Filter.mem_map] at hW
  have h2 : {x | D.rot (-t) (s x) ∈ D.proj ⁻¹' W} ∈ nhds (D.proj p) :=
    hc.preimage_mem_nhds (by rw [h0]; exact hW)
  filter_upwards [h2, hU] with x hx hxU
  have := hx
  simp only [Set.mem_preimage, D.proj_rot, hsec x hxU] at this
  exact this


/-- Fibre of the bundle through `p` is preconnected. -/
theorem isPreconnected_fibre (b : HcircOpens) : IsPreconnected (D.proj ⁻¹' {b}) := by
  obtain ⟨p, hp⟩ := D.proj_surjective b
  have : D.proj ⁻¹' {b} = Set.range (fun t : ℝ => D.rot t p) := by
    ext q
    constructor
    · intro hq
      obtain ⟨t, ht⟩ := D.fibre_orbit p q (hp.trans hq.symm)
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, rfl⟩
      simp [D.proj_rot, hp]
  rw [this]
  exact isPreconnected_range ((D.rot_smooth_joint.continuous.comp
    (continuous_id.prodMk continuous_const)))

theorem isPreconnected_preimage_proj {B0 : Set HcircOpens} (hB : IsPreconnected B0) :
    IsPreconnected (D.proj ⁻¹' B0) := by
  intro u v hu hv hsuv hsu hsv
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨b, hbB, ⟨p, hpu, hpb⟩, ⟨q, hqv, hqb⟩⟩ := hB (D.proj '' u) (D.proj '' v)
    ((proj_isOpenMap D) u hu) ((proj_isOpenMap D) v hv)
    (by
      intro b hb
      obtain ⟨p, hp⟩ := D.proj_surjective b
      rcases hsuv (show p ∈ D.proj ⁻¹' B0 by simpa [hp] using hb) with h | h
      · exact Or.inl ⟨p, h, hp⟩
      · exact Or.inr ⟨p, h, hp⟩)
    (by
      obtain ⟨p, hp, hpu⟩ := hsu
      exact ⟨D.proj p, hp, p, hpu, rfl⟩)
    (by
      obtain ⟨p, hp, hpv⟩ := hsv
      exact ⟨D.proj p, hp, p, hpv, rfl⟩)
  have hfib := isPreconnected_fibre D b
  have hp' : p ∈ D.proj ⁻¹' B0 := by show D.proj p ∈ B0; rw [hpb]; exact hbB
  have hq' : q ∈ D.proj ⁻¹' B0 := by show D.proj q ∈ B0; rw [hqb]; exact hbB
  obtain ⟨r, hr, hru, hrv⟩ := hfib u v hu hv
    (fun x hx => hsuv (show x ∈ D.proj ⁻¹' B0 by
      have : D.proj x = b := hx
      show D.proj x ∈ B0; rw [this]; exact hbB))
    ⟨p, hpb, hpu⟩ ⟨q, hqb, hqv⟩
  have : r ∈ D.proj ⁻¹' B0 ∩ (u ∩ v) := by
    refine ⟨?_, hru, hrv⟩
    have : D.proj r = b := hr
    show D.proj r ∈ B0; rw [this]; exact hbB
  rw [hne] at this
  exact this

/-- The bulk is connected.

Proof plan: `{y ∈ H : r(y) > R}` is path connected for `R < L_T/4` (the complement of disjoint
thin tubes around affine 3-planes in `ℝ⁶`: a path can be pushed off a tube radially, `tubes_disjoint`;
or: every point joins `{r ≥ r₁}` along `t ↦ g·n·s(tx)`, and `{r ≥ r₁}` is path connected), the
fibres `rot ℝ p` are connected, a principal bundle with connected fibres over a connected base
is connected (local sections), and a quotient of a connected space is connected
(`Quotient.instConnectedSpace`-type lemma, `IsConnected.image`).

(route: `Assembly.isPathConnected_rmin_gt`, which needs `Params.R_lt_LT`; the
bundle projection is open (`proj_isOpenMap`), fibres are connected, so preimages of preconnected
sets are preconnected (`isPreconnected_preimage_proj`); the quotient is a continuous image).
The argument needs the explicit tube geometry (`Xpl`, `tubes_disjoint`) and the nonemptiness of `{r > R}`. -/
theorem bulk_connected : ConnectedSpace (Bulk D) := by
  have : T2Space H := isOpenEmbedding_toE6.isEmbedding.t2Space
  have hR : P.R < P.LT / 16 := by linarith [P.R_lt_LT]
  have hS := EinsteinSmallDiameter.Assembly.isPathConnected_rmin_gt P.LT_pos P.L2_ge P.L3_ge hR
  set B0 : Set HcircOpens := (Subtype.val : HcircOpens → H) ⁻¹'
    {y : H | P.R < rmin P.L2 P.L3 P.LT y} with hB0
  have hrange : {y : H | P.R < rmin P.L2 P.L3 P.LT y} ⊆ Set.range (Subtype.val : HcircOpens → H) := by
    intro y hy
    exact ⟨⟨y, (rmin_pos_iff P.L2_pos P.L3_pos P.LT_pos y).1 (lt_trans P.R_pos hy)⟩, rfl⟩
  have hB : IsPreconnected B0 := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : (Subtype.val : HcircOpens → H) '' B0 = {y : H | P.R < rmin P.L2 P.L3 P.LT y} :=
      Set.image_preimage_eq_of_subset hrange
    convert hS.isConnected.isPreconnected using 1
  have hT : IsPreconnected (D.proj ⁻¹' B0) := isPreconnected_preimage_proj D hB
  have hne : (D.proj ⁻¹' B0).Nonempty := by
    obtain ⟨y, hy⟩ := hS.nonempty
    obtain ⟨b, hb⟩ := hrange hy
    obtain ⟨p, hp⟩ := D.proj_surjective b
    have hbB : b ∈ B0 := by rw [hB0, Set.mem_preimage, hb]; exact hy
    exact ⟨p, by show D.proj p ∈ B0; rw [hp]; exact hbB⟩
  have hcov : PreconnectedSpace (BulkCover D) :=
    (Subtype.preconnectedSpace (s := D.proj ⁻¹' B0) hT)
  have hne' : Nonempty (BulkCover D) := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, hp⟩⟩
  have : ConnectedSpace (BulkCover D) := { toPreconnectedSpace := hcov, toNonempty := hne' }
  exact Function.Surjective.connectedSpace (Quotient.mk_surjective) continuous_quot_mk

/-- The bulk is second countable.

Proof plan: `BulkCover` is second countable (open subset of `D.P`, `D.secondCountable`); the
orbit map is an open quotient map (`MulAction.isOpenQuotientMap_quotientMk`), and the image of a
countable basis is a countable basis (`IsOpenQuotientMap.secondCountableTopology`-type lemma). -/
theorem bulk_secondCountable : SecondCountableTopology (Bulk D) := by
  
  have : SecondCountableTopology (BulkCover D) :=
    inferInstanceAs (SecondCountableTopology (bulkCoverOpens D : Set D.P))
  exact ContinuousConstSMul.secondCountableTopology (Γ := Pihat) (T := BulkCover D)

/-- The connection form `θ̃` restricted to `BulkCover` (interface). -/
noncomputable def thetaCover : TauCeti.SmoothForm 𝓘(ℝ, E7) (BulkCover D) ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : BulkCover D → D.P) contMDiff_subtypeVal D.θ

end EinsteinSmallDiameter.Construction
