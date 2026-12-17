import EinsteinSmallDiameter.Construction.CoreModel
import EinsteinSmallDiameter.Construction.Params
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# The core of `M`: `Π_σ \ (N × Y_{< r₁})`

The pieces `(N_F × {r < r₁})/Π_P`, with the action of `Π_P` on
`N_F` and on `Y` through `D₂`.

`CoreCover = {(n, y) ∈ ℝ³ × Y : g_s r_Y(y) < r₁}` (open), with `Π_σ` (`coreGroup`) acting by
`(n, y) ↦ (coreN π n, rho π · y)`; `Core = Π_σ \ CoreCover`. All four cores of `M` are copies of
`Core`. The radius on the core is `g_s r_Y` (the AH manifold is used at unit scale,
scaled by `g_s`).
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

variable (P : Params) (AH : AtiyahHitchinData)

/-- The open set `{g_s r_Y < r₁}` of `ℝ³ × Y`. -/
def coreCoverOpens : TopologicalSpace.Opens (E3 × AH.Y) :=
  ⟨{q | P.gs * AH.r q.2 < P.r1},
    isOpen_lt (continuous_const.mul (AH.r_continuous.comp continuous_snd)) continuous_const⟩

/-- `CoreCover = N × Y_{< r₁}` (`CoreModel`). -/
abbrev CoreCover : Type := coreCoverOpens P AH

instance : SMul coreGroup (CoreCover P AH) :=
  ⟨fun g q => ⟨(coreN g.1 q.1.1, AH.rot (rho g) q.1.2), by
    show P.gs * AH.r (AH.rot (rho g) q.1.2) < P.r1
    rw [AH.r_rot]; exact q.2⟩⟩

@[simp] theorem coe_smul_coreCover (g : coreGroup) (q : CoreCover P AH) :
    ((g • q : CoreCover P AH) : E3 × AH.Y) = (coreN g.1 q.1.1, AH.rot (rho g) q.1.2) := rfl

instance : MulAction coreGroup (CoreCover P AH) where
  one_smul q := Subtype.ext <| Prod.ext ((coreN_mul (one_mem _) (one_mem _) q.1.1).2)
    (by simp [map_one, AH.rot_one])
  mul_smul g h q := Subtype.ext <| Prod.ext ((coreN_mul g.2 h.2 q.1.1).1)
    (by simp [map_mul, AH.rot_mul])

/-- `coreN π` is smooth (polynomial in the coordinates, from `Pi_form`). -/
theorem coreN_contDiff {π : Equiv.Perm H} (hπ : π ∈ coreGroup) : ContDiff ℝ ∞ (coreN π) := by
  obtain ⟨δ, t1, t2, t3, t4, t5, t6, hc, hs, hf⟩ := Pi_form hπ.1
  rw [contDiff_piLp]
  intro i
  have hx : ∀ j : Fin 3, ContDiff ℝ ∞ (fun n : E3 => n j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i
  · show ContDiff ℝ ∞ fun n : E3 => (π (nPoint n)).y1
    simp only [nPoint, prodChart, hf, H.mul_y1, H.signMap_y1, H.signMap_y3, H.signMap_y5]
    fun_prop
  · show ContDiff ℝ ∞ fun n : E3 => (π (nPoint n)).y2
    simp only [nPoint, prodChart, hf, H.mul_y2, H.signMap_y2]
    fun_prop
  · show ContDiff ℝ ∞ fun n : E3 => (π (nPoint n)).y3
    simp only [nPoint, prodChart, hf, H.mul_y3, H.signMap_y3]
    fun_prop


/-- The model diffeomorphism `ℝ³ × ℝ⁴ ≃ ℝ⁷` induced by `e37`. -/
noncomputable def Φ37 : ModelProd E3 E4 ≃ₘ^∞⟮𝓘(ℝ, E3).prod 𝓘(ℝ, E4), 𝓘(ℝ, E7)⟯ E7 :=
    { toEquiv := e37.toEquiv
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, E3 × E4) 𝓘(ℝ, E7) ∞ e37 := e37.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h
      contMDiff_invFun := by
        have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3 × E4) ∞ e37.symm := e37.symm.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h }

/-- The charted space `coreChartedSpace` is `Φ37.toHomeomorph.chartedSpaceComp`. -/
theorem coreChartedSpace_eq :
    coreChartedSpace AH = Φ37.toHomeomorph.chartedSpaceComp (E3 × AH.Y) := by
  have hE : chartedSpace_E34 =
      (Φ37.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)) := by
    have : (e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7)).toOpenPartialHomeomorph _ = Φ37.toHomeomorph.toOpenPartialHomeomorph := by
      refine OpenPartialHomeomorph.ext _ _ (fun x => rfl) (fun x => ?_) rfl
      obtain ⟨y, rfl⟩ := e37.toHomeomorph.surjective x
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact (e37.toHomeomorph.symm_apply_apply y).symm
    unfold chartedSpace_E34 Topology.IsOpenEmbedding.singletonChartedSpace
    congr 1
  unfold coreChartedSpace Homeomorph.chartedSpaceComp
  rw [hE]

/-- Smoothness for the product charts gives smoothness for the `ℝ⁷`-charts. -/
theorem contMDiff_comp_aux (M : Type) [TopologicalSpace M] [ChartedSpace (ModelProd E3 E4) M]
    [IsManifold (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) ∞ M] (F : M → M)
    (key : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) ∞ F) :
    letI := Φ37.toHomeomorph.chartedSpaceComp M
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ F := by
  let _ := Φ37.toHomeomorph.chartedSpaceComp M
  let D := Φ37.chartedSpaceCompDiffeomorph M
  exact D.symm.contMDiff.comp (key.comp D.contMDiff)

/-- A product `f × g` of smooth maps is smooth on `ℝ³ × Y` for the `ℝ⁷`-charts. -/
theorem contMDiff_coreMap (f : E3 → E3) (hf : ContDiff ℝ ∞ f) (g : AH.Y → AH.Y)
    (hg : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ g) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Prod.map f g : E3 × AH.Y → E3 × AH.Y) := by
  have key : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) ∞
      (Prod.map f g : E3 × AH.Y → E3 × AH.Y) := hf.contMDiff.prodMap hg
  have h := contMDiff_comp_aux (E3 × AH.Y) _ key
  rw [← coreChartedSpace_eq] at h
  exact h

/-- `Π_σ` acts on `CoreCover` by smooth maps.

Proof plan: the map is `coreN π × rot (rho π)` restricted to an open set. `coreN π` is affine in
`n` (`stab_prodChart`, group law: `π(n) = δ·g(n)` with `δ ∈ N_σ`), hence `ContDiff` on `E3`
(polynomial in coordinates); `rot A` is smooth (`AH.rot_smooth`); `ContMDiff.prodMap`; the chart
change `e37` is linear (`chartAt_comp`). -/
instance core_contMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, E7) ∞ coreGroup (CoreCover P AH) := by
  refine ⟨fun g => ?_⟩
  have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (fun q : CoreCover P AH => (coreN g.1 q.1.1, AH.rot (rho g) q.1.2)) :=
    (contMDiff_coreMap AH (coreN g.1) (coreN_contDiff g.2) _ (AH.rot_smooth _)).comp
      contMDiff_subtypeVal
  exact (ContMDiff.subtypeVal_comp_iff (coreCoverOpens P AH) _).1 h

/-- The action is by continuous maps (from `core_contMDiffConstSMul`, or
directly: `coreN π` polynomial, `AH.rot_continuous`). -/
instance core_continuousConstSMul : ContinuousConstSMul coreGroup (CoreCover P AH) := by
  refine ⟨fun g => ?_⟩
  exact (core_contMDiffConstSMul P AH).contMDiff_const_smul g |>.continuous

/-- The action is free (`coreGroup_free` on the first factor).

Proof plan: `g • q = q` forces `coreN g n = n`, so `g = 1` by `coreGroup_free`; cancellation
`g • q = h • q ⇒ (h⁻¹ g) • q = q` (`mul_smul`, `inv_smul_smul`). -/
instance core_isCancelSMul : IsCancelSMul coreGroup (CoreCover P AH) := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  intro q
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h : g • q = q := MulAction.mem_stabilizer_iff.1 hg
  have h1 := congrArg (fun p : CoreCover P AH => p.1.1) h
  exact Subtype.ext (coreGroup_free g.2 _ h1)

/-- The action is properly discontinuous (from the first factor).

Proof plan: for compact `K, L`, project to `E3` (`continuous_fst`, `IsCompact.image`); if
`g • K ∩ L ≠ ∅` then `coreN g '' K₁ ∩ L₁ ≠ ∅` with `K₁ ∪ L₁` compact; apply
`coreGroup_properlyDiscontinuous` to `K₁ ∪ L₁`; injectivity of `Subtype.val`. -/
instance core_properlyDiscontinuousSMul : ProperlyDiscontinuousSMul coreGroup (CoreCover P AH) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have hf : Continuous (fun q : CoreCover P AH => q.1.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hKL : IsCompact ((fun q : CoreCover P AH => q.1.1) '' K ∪
      (fun q : CoreCover P AH => q.1.1) '' L) := (hK.image hf).union (hL.image hf)
  have hfin := coreGroup_properlyDiscontinuous hKL
  have hinj : Set.InjOn (fun g : coreGroup => (g : Equiv.Perm H))
      ((fun g : coreGroup => (g : Equiv.Perm H)) ⁻¹'
        {π : Equiv.Perm H | π ∈ coreGroup ∧ (coreN π '' ((fun q : CoreCover P AH => q.1.1) '' K ∪
          (fun q : CoreCover P AH => q.1.1) '' L) ∩ ((fun q : CoreCover P AH => q.1.1) '' K ∪
          (fun q : CoreCover P AH => q.1.1) '' L)).Nonempty}) :=
    fun a _ b _ h => Subtype.ext h
  refine (hfin.preimage hinj).subset ?_
  rintro g ⟨_, ⟨q, hq, rfl⟩, hq'⟩
  refine ⟨g.2, coreN g.1 q.1.1, ⟨q.1.1, Or.inl ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
  exact Or.inr ⟨g • q, hq', rfl⟩

instance : LocallyCompactSpace (CoreCover P AH) := ChartedSpace.locallyCompactSpace E7 _

/-- The core of `M` (one copy). A smooth 7-manifold by
`TauCeti.instIsManifoldQuotient`, Hausdorff by `t2Space_of_properlyDiscontinuousSMul_of_t2Space`. -/
abbrev Core : Type := MulAction.orbitRel.Quotient coreGroup (CoreCover P AH)

example : IsManifold 𝓘(ℝ, E7) ∞ (Core P AH) := inferInstance
example : T2Space (Core P AH) := inferInstance

/-- The radius on the core: `g_s r_Y` (the radial function of `Y` on the
cores). -/
noncomputable def rCore : Core P AH → ℝ :=
  Quotient.lift (fun q : CoreCover P AH => P.gs * AH.r q.1.2) (by
    rintro p q ⟨g, rfl⟩
    show P.gs * AH.r (AH.rot (rho g) q.1.2) = P.gs * AH.r q.1.2
    rw [AH.r_rot])

theorem continuous_rCore : Continuous (rCore P AH) :=
  continuous_quot_lift _
    (continuous_const.mul (AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)))

theorem rCore_lt (x : Core P AH) : rCore P AH x < P.r1 := by
  induction x using Quotient.inductionOn with
  | h q => exact q.2

/-- The parts `{r ≤ c}` of the core are compact for `c < r₁`.

Proof plan: `coreGroup_cocompact` gives a compact `K ⊂ ℝ³` meeting every orbit; `{y : g_s r_Y y ≤ c}`
is compact (`AH.r_tendsto` and `AH.r_continuous`: build the `CocompactMap` `⟨⟨AH.r, _⟩, _⟩` and use
`CocompactMap.isCompact_preimage` with `Set.Iic`, `isCompact_Icc`); the product compact set lies in
`CoreCover` for `c < r₁`;
its image in `Core` contains `{rCore ≤ c}` and is compact (`IsCompact.image`). -/
theorem core_isCompact_le {c : ℝ} (hc : c < P.r1) : IsCompact {x : Core P AH | rCore P AH x ≤ c} := by
  obtain ⟨K, hK, hKf⟩ := coreGroup_cocompact
  have hS : IsCompact {y : AH.Y | P.gs * AH.r y ≤ c} := by
    have hev : ∀ᶠ y in Filter.cocompact AH.Y, c / P.gs < AH.r y :=
      AH.r_tendsto.eventually (Filter.eventually_gt_atTop _)
    obtain ⟨T, hT, hTy⟩ := Filter.mem_cocompact.1 hev
    refine hT.of_isClosed_subset (isClosed_le (continuous_const.mul AH.r_continuous)
      continuous_const) fun y hy => ?_
    by_contra hyT
    have h := hTy hyT
    have : c < P.gs * AH.r y := by
      have := (div_lt_iff₀ P.gs_pos).1 h
      linarith
    exact absurd hy (not_le.2 this)
  have hC : IsCompact {q : CoreCover P AH | q.1.1 ∈ K ∧ P.gs * AH.r q.1.2 ≤ c} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hK.prod hS using 1
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨⟨q, lt_of_le_of_lt hq.2 hc⟩, hq, rfl⟩
  have himg := hC.image (continuous_quot_mk (r := MulAction.orbitRel coreGroup (CoreCover P AH)))
  refine himg.of_isClosed_subset (isClosed_le (continuous_rCore P AH) continuous_const) ?_
  intro x hx
  induction x using Quotient.inductionOn with
  | h q =>
    obtain ⟨π, hπ, hπK⟩ := hKf q.1.1
    refine ⟨(⟨π, hπ⟩ : coreGroup) • q, ⟨hπK, ?_⟩,
      Quotient.sound (a := (⟨π, hπ⟩ : coreGroup) • q) (b := q) ⟨(⟨π, hπ⟩ : coreGroup), rfl⟩⟩
    show P.gs * AH.r (AH.rot (rho ⟨π, hπ⟩) q.1.2) ≤ c
    rw [AH.r_rot]; exact hx

/-- If the sublevel set `{g_s r_Y < r₁}` of `Y` is preconnected (a consequence
of AH4, see `ConstructionInput.core_sublevel`), the core
is preconnected.

Proof plan: `ℝ³ × S` is preconnected (`IsPreconnected.prod`, `isPreconnected_univ`); it is the
image of `CoreCover` under `Subtype.val`, so `CoreCover` is preconnected
(`isPreconnected_iff_preconnectedSpace`, `Subtype.preconnectedSpace`); the quotient map is
continuous and surjective (`IsPreconnected.image`, `Quotient.mk_surjective`). -/
theorem core_preconnected (hY : IsPreconnected {y : AH.Y | P.gs * AH.r y < P.r1}) :
    PreconnectedSpace (Core P AH) := by
  have h1 : IsPreconnected (Set.univ ×ˢ {y : AH.Y | P.gs * AH.r y < P.r1} : Set (E3 × AH.Y)) :=
    isPreconnected_univ.prod hY
  have h2 : PreconnectedSpace (CoreCover P AH) := by
    refine Subtype.preconnectedSpace ?_
    convert h1 using 1
    ext q; simp [coreCoverOpens]
  have := isPreconnected_range (continuous_quot_mk (r := MulAction.orbitRel coreGroup (CoreCover P AH)) : Continuous (Quotient.mk (MulAction.orbitRel coreGroup (CoreCover P AH))))
  have hr : Set.range (Quotient.mk (MulAction.orbitRel coreGroup (CoreCover P AH))) = Set.univ :=
    Set.range_eq_univ.2 fun x => Quotient.inductionOn x fun q => ⟨q, rfl⟩
  exact ⟨by rw [← hr]; exact this⟩

/-- The core is second countable (open subset of the second-countable
`ℝ³ × Y`; open quotient map `MulAction.isOpenQuotientMap_quotientMk`). -/
theorem core_secondCountable : SecondCountableTopology (Core P AH) := by
  exact ContinuousConstSMul.secondCountableTopology (Γ := coreGroup) (T := CoreCover P AH)

end EinsteinSmallDiameter.Construction
