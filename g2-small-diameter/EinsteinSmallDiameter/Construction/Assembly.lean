import EinsteinSmallDiameter.Construction.NearPlane
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndTopology
import EinsteinSmallDiameter.Construction.Gluing
import EinsteinSmallDiameter.Existence.Data

/-!
# Assembly: the closed connected smooth seven-manifold `M`

`M = Bulk ∪_Φ (Core ⊔ Core ⊔ Core ⊔ Core)`, glued along the partial diffeomorphism `glueMap`
built from the near-plane identifications `ν F` (`NearPlaneData`), with radius data
`r > R` on the bulk, `r < r₁` on the cores.

**Inputs** (`ConstructionInput`): parameters, the Atiyah–Hitchin package, the curvature `F`, the
bulk bundle (`BulkDatum`, existence is not treated here), the near-plane identifications with their overlap
formula (`NearPlaneData'`), and the inequality `g_s R₁ < R` between the gluing radius
and the inner radius of the end of `Y` (clause AH4). The two facts about `Y` used for connectedness (the
sublevel set `{g_s r_Y < r₁}` is preconnected and meets the overlap) are theorems
(`ConstructionInput.core_sublevel`, `ConstructionInput.overlap_nonempty`, from AH4).
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

section sumhelp
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {A B N : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]
  [ChartedSpace H A] [ChartedSpace H B] [ChartedSpace H' N]
  [IsManifold I n A] [IsManifold I n B]

theorem contMDiffAt_inl_of {f : A ⊕ B → N} {x : A}
    (h : ContMDiffAt I J n (f ∘ Sum.inl) x) : ContMDiffAt I J n f (Sum.inl x) := by
  have hA : ContMDiff I I n (Sum.elim id (fun _ => x) : A ⊕ B → A) :=
    ContMDiff.sumElim contMDiff_id contMDiff_const
  have h2 : ContMDiffAt I J n ((f ∘ Sum.inl) ∘ (Sum.elim id (fun _ => x) : A ⊕ B → A))
      (Sum.inl x) := ContMDiffAt.comp (Sum.inl x) (by simpa using h) hA.contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inl.mem_nhds (Set.mem_range_self x)] with z hz
  obtain ⟨a, rfl⟩ := hz
  simp

theorem contMDiffAt_inr_of {f : A ⊕ B → N} {x : B}
    (h : ContMDiffAt I J n (f ∘ Sum.inr) x) : ContMDiffAt I J n f (Sum.inr x) := by
  have hA : ContMDiff I I n (Sum.elim (fun _ => x) id : A ⊕ B → B) :=
    ContMDiff.sumElim contMDiff_const contMDiff_id
  have h2 : ContMDiffAt I J n ((f ∘ Sum.inr) ∘ (Sum.elim (fun _ => x) id : A ⊕ B → B))
      (Sum.inr x) := ContMDiffAt.comp (Sum.inr x) (by simpa using h) hA.contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inr.mem_nhds (Set.mem_range_self x)] with z hz
  obtain ⟨a, rfl⟩ := hz
  simp
end sumhelp

/-- Everything the construction of `M` takes as input. -/
structure ConstructionInput where
  P : Params
  AH : AtiyahHitchinData
  F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2
  /-- The bulk circle bundle (existence is not treated here). -/
  D : BulkDatum P F
  /-- The near-plane identifications with their overlap formula. -/
  N : NearPlaneData' (AH := AH) D
  /-- The gluing radius lies in the end of `Y`: `g_s R₁ < R` (`R₁` the inner radius of AH4). -/
  hR : P.gs * AH.R₁ < P.R

namespace ConstructionInput

variable (I : ConstructionInput)

/-- From AH4: the sublevel set `{g_s r_Y < r₁}` is preconnected (`AHEndFacts.core_sublevel_of_end`). -/
theorem core_sublevel : IsPreconnected {y : I.AH.Y | I.P.gs * I.AH.r y < I.P.r1} :=
  AHEndFacts.core_sublevel_of_end I.AH I.P (lt_trans I.hR I.P.R_lt_r1)

/-- From AH4: `Y` has points with `R < g_s r_Y < r₁` (`AHEndFacts.overlap_nonempty_of_end`). -/
theorem overlap_nonempty : ∃ y : I.AH.Y, I.P.R < I.P.gs * I.AH.r y ∧ I.P.gs * I.AH.r y < I.P.r1 :=
  AHEndFacts.overlap_nonempty_of_end I.AH I.P I.hR

/-- The four cores, one per family: `(C ⊔ C) ⊔ (C ⊔ C)`. -/
abbrev CoreUnion : Type := (Core I.P I.AH ⊕ Core I.P I.AH) ⊕ (Core I.P I.AH ⊕ Core I.P I.AH)

/-- The copy of the core belonging to the family `F`. -/
def famCore : Fam → Core I.P I.AH → I.CoreUnion
  | .F0, x => .inl (.inl x)
  | .F3, x => .inl (.inr x)
  | .F1, x => .inr (.inl x)
  | .F2, x => .inr (.inr x)

/-- The radius on the four cores. -/
noncomputable def rCU : I.CoreUnion → ℝ :=
  Sum.elim (Sum.elim (rCore I.P I.AH) (rCore I.P I.AH)) (Sum.elim (rCore I.P I.AH) (rCore I.P I.AH))

theorem continuous_rCU : Continuous I.rCU :=
  ((continuous_rCore _ _).sumElim (continuous_rCore _ _)).sumElim
    ((continuous_rCore _ _).sumElim (continuous_rCore _ _))

theorem rCU_lt (z : I.CoreUnion) : I.rCU z < I.P.r1 := by
  rcases z with (x | x) | (x | x) <;> exact rCore_lt _ _ x

/-- `ν F` descended to the core. -/
noncomputable def nuCore (Fm : Fam) : Core I.P I.AH → Bulk I.D :=
  Quotient.lift (I.N.ν Fm) (by
    rintro p q ⟨g, rfl⟩
    exact I.N.ν_invariant Fm g q)

/-- The gluing map on the four cores. -/
noncomputable def glueFun : I.CoreUnion → Bulk I.D :=
  Sum.elim (Sum.elim (I.nuCore .F0) (I.nuCore .F3)) (Sum.elim (I.nuCore .F1) (I.nuCore .F2))

instance : Nonempty I.CoreUnion := by
  obtain ⟨y, -, hy⟩ := I.overlap_nonempty
  exact ⟨.inl (.inl (Quotient.mk _ ⟨(0, y), hy⟩))⟩

/-- An inverse of the gluing map on `{r_bulk < r₁}` (chosen by `ν_surj`). -/
noncomputable def glueInvFun (x : Bulk I.D) : I.CoreUnion := by
  classical
  exact if h : rBulk I.D x < I.P.r1 then
    I.famCore (Classical.choose (I.N.ν_surj x h))
      (Quotient.mk _ (Classical.choose (Classical.choose_spec (I.N.ν_surj x h))))
  else Classical.arbitrary _

/-- `glueFun` on the copy of family `F` is `ν F`. -/
theorem glueFun_famCore (Fm : Fam) (q : CoreCover I.P I.AH) :
    I.glueFun (I.famCore Fm (Quotient.mk _ q)) = I.N.ν Fm q := by
  cases Fm <;> rfl

/-- `glueFun` preserves the radius (from `ν_radius`). -/
theorem rBulk_glueFun {z : I.CoreUnion} (hz : I.P.R < I.rCU z) :
    rBulk I.D (I.glueFun z) = I.rCU z := by
  rcases z with (x | x) | (x | x) <;> induction x using Quotient.inductionOn <;>
    exact I.N.ν_radius _ _ hz

/-- `glueFun` maps the overlap `{R < r}` of the cores into `{r_bulk < r₁}`. -/
theorem glueFun_mapsTo {z : I.CoreUnion} (hz : I.P.R < I.rCU z) :
    rBulk I.D (I.glueFun z) < I.P.r1 := by
  rw [I.rBulk_glueFun hz]; exact I.rCU_lt z

/-- The radius of `famCore F ⟦q⟧` is `g_s r_Y(q)`. -/
theorem rCU_famCore (Fm : Fam) (q : CoreCover I.P I.AH) :
    I.rCU (I.famCore Fm (Quotient.mk _ q)) = I.P.gs * I.AH.r q.1.2 := by
  cases Fm <;> rfl

/-- `glueInvFun` maps `{r_bulk < r₁}` into the overlap `{R < r}`. -/
theorem glueInvFun_mapsTo {x : Bulk I.D} (hx : rBulk I.D x < I.P.r1) :
    I.P.R < I.rCU (I.glueInvFun x) := by
  have hs := I.N.ν_surj x hx
  simp only [glueInvFun, hx, ↓reduceDIte]
  rw [rCU_famCore]
  exact (Classical.choose_spec (Classical.choose_spec hs)).1

/-- `glueInvFun ∘ glueFun = id` on the overlap (from `ν_inj`: the chosen preimage lies in the same
copy and the same `Π_σ`-orbit). -/
theorem glueInvFun_glueFun {z : I.CoreUnion} (hz : I.P.R < I.rCU z) :
    I.glueInvFun (I.glueFun z) = z := by
  have hcongr : ∀ (Fa Fb : Fam) (a b : Core I.P I.AH), Fa = Fb → a = b →
      I.famCore Fa a = I.famCore Fb b := by
    rintro _ _ _ _ rfl rfl; rfl
  have key : ∀ (Fm : Fam) (q : CoreCover I.P I.AH), I.P.R < I.P.gs * I.AH.r q.1.2 →
      I.glueInvFun (I.N.ν Fm q) = I.famCore Fm (Quotient.mk _ q) := by
    intro Fm q hq
    have hx : rBulk I.D (I.N.ν Fm q) < I.P.r1 := by rw [I.N.ν_radius Fm q hq]; exact q.2
    have hs := I.N.ν_surj _ hx
    simp only [glueInvFun, hx, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec hs)
    obtain ⟨hF, g, hg⟩ := I.N.ν_inj _ _ _ _ h1 hq h2
    exact hcongr _ _ _ _ hF (Quotient.sound ⟨g⁻¹, by show g⁻¹ • q = _; exact inv_smul_eq_iff.2 hg.symm⟩)
  rcases z with (x | x) | (x | x) <;> induction x using Quotient.inductionOn with
  | h q => first
    | exact key Fam.F0 q hz | exact key Fam.F3 q hz | exact key Fam.F1 q hz
    | exact key Fam.F2 q hz

/-- `glueFun ∘ glueInvFun = id` on `{r_bulk < r₁}` (by `Classical.choose_spec` of `ν_surj`). -/
theorem glueFun_glueInvFun {x : Bulk I.D} (hx : rBulk I.D x < I.P.r1) :
    I.glueFun (I.glueInvFun x) = x := by
  have hs := I.N.ν_surj x hx
  simp only [glueInvFun, hx, ↓reduceDIte]
  rw [glueFun_famCore]
  exact (Classical.choose_spec (Classical.choose_spec hs)).2

/-- Auxiliary: the overlap in the core cover is open; and `ν`, `nuCore` are smooth there. -/
theorem isOpen_overlapCover (P : Params) (AH : AtiyahHitchinData) :
    IsOpen {q : CoreCover P AH | P.R < P.gs * AH.r q.1.2} :=
  isOpen_lt continuous_const
    (continuous_const.mul (AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)))

theorem nuCore_mk (Fm : Fam) (q : CoreCover I.P I.AH) :
    I.nuCore Fm (Quotient.mk _ q) = I.N.ν Fm q := rfl

theorem nu_contMDiffAt (Fm : Fam) (q : CoreCover I.P I.AH) (hq : I.P.R < I.P.gs * I.AH.r q.1.2) :
    ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.N.ν Fm) q :=
  ((I.N.ν_localDiffeo Fm).contMDiffOn).contMDiffAt
    ((isOpen_overlapCover I.P I.AH).mem_nhds hq)

theorem nuCore_contMDiffAt (Fm : Fam) (q : CoreCover I.P I.AH)
    (hq : I.P.R < I.P.gs * I.AH.r q.1.2) :
    ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.nuCore Fm) (Quotient.mk _ q) := by
  have hl := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
    (G := coreGroup) (M := CoreCover I.P I.AH) q
  have hs := I.nu_contMDiffAt Fm q hq
  have h1 := hl.contMDiffAt_localInverse
  have h2 : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.N.ν Fm ∘ hl.localInverse)
      (Quotient.mk (MulAction.orbitRel coreGroup (CoreCover I.P I.AH)) q) :=
    ContMDiffAt.comp _ (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hs) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  have : I.nuCore Fm y = I.nuCore Fm (Quotient.mk _ (hl.localInverse y)) := by
    rw [show (Quotient.mk (MulAction.orbitRel coreGroup (CoreCover I.P I.AH)) (hl.localInverse y)) = y from hy]
  rw [this]; rfl


/-- **Lemma (assembly).** `glueFun` is smooth on the overlap.

Proof plan: on each copy, `nuCore F ∘ Quotient.mk = ν F`; the orbit map is a local
diffeomorphism (`TauCeti.isLocalDiffeomorph_quotientMk`), so smoothness of `nuCore F` at `⟦q⟧`
follows from smoothness of `ν F` at `q` (`IsLocalDiffeomorphOn.contMDiffOn` from `ν_localDiffeo`)
composed with a local inverse of the orbit map. On sums: `ContMDiff.sumElim`-type lemmas
(`contMDiff_sum_elim` / `ContMDiffOn` on `Sum.inl` images, Mathlib
`Geometry/Manifold/ContMDiff/Constructions.lean`). -/
theorem glueFun_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ I.glueFun {z | I.P.R < I.rCU z} := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases z with (x | x) | (x | x)
  · induction x using Quotient.inductionOn with
    | h q =>
      have hq : I.P.R < I.P.gs * I.AH.r q.1.2 := hz
      exact contMDiffAt_inl_of (contMDiffAt_inl_of (I.nuCore_contMDiffAt .F0 q hq))
  · induction x using Quotient.inductionOn with
    | h q =>
      have hq : I.P.R < I.P.gs * I.AH.r q.1.2 := hz
      exact contMDiffAt_inl_of (contMDiffAt_inr_of (I.nuCore_contMDiffAt .F3 q hq))
  · induction x using Quotient.inductionOn with
    | h q =>
      have hq : I.P.R < I.P.gs * I.AH.r q.1.2 := hz
      exact contMDiffAt_inr_of (contMDiffAt_inl_of (I.nuCore_contMDiffAt .F1 q hq))
  · induction x using Quotient.inductionOn with
    | h q =>
      have hq : I.P.R < I.P.gs * I.AH.r q.1.2 := hz
      exact contMDiffAt_inr_of (contMDiffAt_inr_of (I.nuCore_contMDiffAt .F2 q hq))

/-- Auxiliary: the inclusion of the copy of family `F` is smooth. -/
theorem contMDiff_famCore (Fm : Fam) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.famCore Fm) := by
  cases Fm
  · exact ContMDiff.inl.comp ContMDiff.inl
  · exact ContMDiff.inl.comp ContMDiff.inr
  · exact ContMDiff.inr.comp ContMDiff.inl
  · exact ContMDiff.inr.comp ContMDiff.inr

/-- **Lemma (assembly).** `glueInvFun` is smooth on `{r_bulk < r₁}`.

Proof plan: near `x₀ = glueFun z₀`, `glueFun` is a local diffeomorphism (from `ν_localDiffeo` and
the local diffeomorphism property of the orbit maps), injective on the overlap
(`glueInvFun_glueFun`); its local inverse is smooth (`IsLocalDiffeomorphAt` gives a
`PartialDiffeomorph` around `z₀`) and agrees with `glueInvFun` near `x₀` by
`glueInvFun_glueFun`/`glueFun_glueInvFun` and openness of the overlap. -/
theorem glueInvFun_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ I.glueInvFun {x | rBulk I.D x < I.P.r1} := by
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨Fm, q, hq, rfl⟩ := I.N.ν_surj x₀ hx₀
  have hl := I.N.ν_localDiffeo Fm ⟨q, hq⟩
  have hmk := (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
    (G := coreGroup) (M := CoreCover I.P I.AH)).contMDiff
  have h1 : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (I.famCore Fm ∘ Quotient.mk (MulAction.orbitRel coreGroup (CoreCover I.P I.AH)) ∘
        hl.localInverse) (I.N.ν Fm q) :=
    ((I.contMDiff_famCore Fm).comp hmk).contMDiffAt.comp _ hl.contMDiffAt_localInverse
  refine h1.congr_of_eventuallyEq ?_
  have hc := hl.continuousAt_localInverse
  have hopen := isOpen_overlapCover I.P I.AH
  have hq' : hl.localInverse (I.N.ν Fm q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
  have hev : ∀ᶠ y in nhds (I.N.ν Fm q), hl.localInverse y ∈ {q | I.P.R < I.P.gs * I.AH.r q.1.2} := by
    apply hc.eventually
    rw [show (⟨q, hq⟩ : {q : CoreCover I.P I.AH | I.P.R < I.P.gs * I.AH.r q.1.2}).1 = q from rfl] at *
    rw [hq']
    exact hopen.mem_nhds hq
  filter_upwards [hev, hl.localInverse_eventuallyEq_right] with y hy hy'
  have hy'' : I.N.ν Fm (hl.localInverse y) = y := hy'
  have hz : I.P.R < I.rCU (I.famCore Fm (Quotient.mk _ (hl.localInverse y))) := by
    rw [rCU_famCore]; exact hy
  have := I.glueInvFun_glueFun hz
  rw [glueFun_famCore, hy''] at this
  exact this

/-- The partial diffeomorphism from the cores to the bulk along which `M` is glued. -/
noncomputable def glueMap : PartialDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) I.CoreUnion (Bulk I.D) ∞ where
  toFun := I.glueFun
  invFun := I.glueInvFun
  source := {z | I.P.R < I.rCU z}
  target := {x | rBulk I.D x < I.P.r1}
  map_source' _ hz := I.glueFun_mapsTo hz
  map_target' _ hx := I.glueInvFun_mapsTo hx
  left_inv' _ hz := I.glueInvFun_glueFun hz
  right_inv' _ hx := I.glueFun_glueInvFun hx
  open_source := isOpen_lt continuous_const I.continuous_rCU
  open_target := isOpen_lt (continuous_rBulk _) continuous_const
  contMDiffOn_toFun := I.glueFun_contMDiffOn
  contMDiffOn_invFun := I.glueInvFun_contMDiffOn

/-- The radius data of the gluing: `a = R`, `b = r₁`. -/
noncomputable def radiusGluing : RadiusGluing I.glueMap where
  rX := rBulk I.D
  rY := I.rCU
  rX_cont := continuous_rBulk _
  rY_cont := I.continuous_rCU
  a := I.P.R
  b := I.P.r1
  a_lt_b := I.P.R_lt_r1
  rX_gt := rBulk_gt _
  rY_lt := I.rCU_lt
  source_eq := rfl
  target_eq := rfl
  r_compat _ hz := I.rBulk_glueFun hz

/-- **Lemma (assembly).** The part `{r ≤ c}` of the four cores is compact for `c < r₁`
(`core_isCompact_le` on each copy; the union of the four images under `Sum.inl`/`Sum.inr`,
`IsCompact.image`, `IsCompact.union`, `continuous_inl`, `continuous_inr`). -/
theorem isCompact_rCU_le {c : ℝ} (hc : c < I.P.r1) : IsCompact {z : I.CoreUnion | I.rCU z ≤ c} := by
  have h := core_isCompact_le I.P I.AH hc
  have e : {z : I.CoreUnion | I.rCU z ≤ c} =
      (Sum.inl ∘ Sum.inl) '' {x | rCore I.P I.AH x ≤ c} ∪ (Sum.inl ∘ Sum.inr) '' {x | rCore I.P I.AH x ≤ c}
      ∪ ((Sum.inr ∘ Sum.inl) '' {x | rCore I.P I.AH x ≤ c} ∪ (Sum.inr ∘ Sum.inr) '' {x | rCore I.P I.AH x ≤ c}) := by
    ext z
    rcases z with (x | x) | (x | x) <;> simp [rCU]
  rw [e]
  exact ((h.image (continuous_inl.comp continuous_inl)).union (h.image (continuous_inl.comp continuous_inr))).union
    ((h.image (continuous_inr.comp continuous_inl)).union (h.image (continuous_inr.comp continuous_inr)))

/-- **Lemma (assembly).** Every point of a core lies in a preconnected set meeting the overlap:
take the whole copy (`core_preconnected` with `core_sublevel`, image under `Sum.inl`/`Sum.inr`)
and the point `⟦(0, y)⟧` given by `overlap_nonempty`. -/
theorem coreUnion_reach (z : I.CoreUnion) :
    ∃ S : Set I.CoreUnion, IsPreconnected S ∧ z ∈ S ∧ (S ∩ I.glueMap.source).Nonempty := by
  have hc := core_preconnected I.P I.AH I.core_sublevel
  obtain ⟨y, hy1, hy2⟩ := I.overlap_nonempty
  let x0 : Core I.P I.AH := Quotient.mk _ ⟨(0, y), hy2⟩
  have hx0 : I.P.R < rCore I.P I.AH x0 := hy1
  have := hc
  have key : ∀ g : Core I.P I.AH → I.CoreUnion, Continuous g → (∀ x, I.rCU (g x) = rCore I.P I.AH x) →
      ∀ x : Core I.P I.AH, ∃ S : Set I.CoreUnion, IsPreconnected S ∧ g x ∈ S ∧
        (S ∩ I.glueMap.source).Nonempty := by
    intro g hg hr x
    refine ⟨Set.range g, isPreconnected_range hg, ⟨x, rfl⟩, g x0, ⟨x0, rfl⟩, ?_⟩
    show I.P.R < I.rCU (g x0)
    rw [hr]; exact hx0
  rcases z with (x | x) | (x | x)
  · exact key (Sum.inl ∘ Sum.inl) (continuous_inl.comp continuous_inl) (fun _ => rfl) x
  · exact key (Sum.inl ∘ Sum.inr) (continuous_inl.comp continuous_inr) (fun _ => rfl) x
  · exact key (Sum.inr ∘ Sum.inl) (continuous_inr.comp continuous_inl) (fun _ => rfl) x
  · exact key (Sum.inr ∘ Sum.inr) (continuous_inr.comp continuous_inr) (fun _ => rfl) x

/-- **`M`**, the glued space. -/
abbrev M : Type := Glued I.glueMap

noncomputable instance : ChartedSpace E7 I.M := gluedChartedSpace I.glueMap

instance : IsManifold 𝓘(ℝ, E7) ∞ I.M := glued_isManifold

instance : T2Space I.M := glued_t2 I.radiusGluing

instance : CompactSpace I.M := by
  have hac : I.P.R < (I.P.R + I.P.r1) / 2 := by linarith [I.P.R_lt_r1]
  have hcb : (I.P.R + I.P.r1) / 2 < I.P.r1 := by linarith [I.P.R_lt_r1]
  exact glued_compact I.radiusGluing hac hcb (bulk_isCompact_ge I.D hac) (I.isCompact_rCU_le hcb)

instance : ConnectedSpace I.M := by
  have := bulk_connected I.D
  exact glued_connected I.coreUnion_reach

instance : SecondCountableTopology I.M := by
  have := bulk_secondCountable I.D
  have := core_secondCountable I.P I.AH
  exact glued_secondCountable

/-- **Theorem: `M` is a closed connected smooth seven-manifold**, in the
form used by the existence theorem (`Existence.SevenManifold`). Proved from the lemmas above. -/
noncomputable def sevenManifold : Existence.SevenManifold where
  M := I.M

/-- The radius `r : M → ℝ` (interface): `min_P r_P` on the bulk, `g_s r_Y` on the
cores. -/
noncomputable def rM : C(I.M, ℝ) := gluedRadius I.radiusGluing

end ConstructionInput

end EinsteinSmallDiameter.Construction
