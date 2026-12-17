import EinsteinSmallDiameter.Approx.Inputs
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# `L4Inputs` from L3's construction

`Approx.L4Inputs I` (in `Inputs.lean`) lists the maps of the bulk cover and of the cores into
`M = I.sevenManifold.M` that the approximate solution uses. They are NOT extra inputs: L3's glued manifold
`I.M = Glued I.glueMap` (`Construction/Assembly.lean`) comes with the canonical maps of its two pieces
(Tau Ceti `OpenPartialHomeomorph.glueInl` from the bulk `Bulk I.D`, `glueInr` from the four cores
`I.CoreUnion`), and the quotient maps `BulkCover → Bulk`, `CoreCover → Core` are the orbit maps of
`Π̂`, resp. of the stabiliser `coreGroup`. This file defines

* `bulkMap I p = glueInl [p]`, `coreMap I F q = glueInr (famCore F [q])`,

states each field of `L4Inputs` about them as a lemma, and assembles `l4Inputs I : L4Inputs I`
(from the lemmas). So the top theorem needs no `L4Inputs` hypothesis.

Lemmas (all statements about L3's construction; proof plans in the docstrings).
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil

variable (I : ConstructionInput)

/-- The bulk cover mapped into `M`: `p ↦ glueInl [p]` (orbit of `p` under `Π̂`, then the canonical map of the
bulk piece into the glued manifold). -/
noncomputable def bulkMap (p : BulkCover I.D) : I.sevenManifold.M :=
  I.glueMap.toOpenPartialHomeomorph.glueInl (Quotient.mk _ p)

/-- The core cover of the family `F` mapped into `M`: `q ↦ glueInr (famCore F [q])`. -/
noncomputable def coreMap (F : Fam) (q : CoreCover I.P I.AH) : I.sevenManifold.M :=
  I.glueMap.toOpenPartialHomeomorph.glueInr (I.famCore F (Quotient.mk _ q))

/-- **Lemma.** `bulkMap` is smooth. Proof: composite of the quotient map
`BulkCover → Bulk` (smooth: the charted space of `Bulk` is the quotient one, `Construction/Bulk.lean`;
locally the quotient map is the identity of a chart domain) and `glueInl`
(`PartialDiffeomorph.isLocalDiffeomorph_glueInl`, hence smooth). -/
theorem bulkMap_smooth : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkMap I) :=
  (PartialDiffeomorph.isLocalDiffeomorph_glueInl I.glueMap).contMDiff.comp
    (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
      (G := Pihat) (M := BulkCover I.D)).contMDiff

/-- **Lemma.** `bulkMap` is a local diffeomorphism (quotient map by a properly discontinuous free
action — see the charted space of `Bulk` in `Construction/Bulk.lean` — composed with
`PartialDiffeomorph.isLocalDiffeomorph_glueInl`). -/
theorem bulkMap_localDiffeo : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkMap I) :=
  fun x =>
  IsLocalDiffeomorphAt.comp
    (hf := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
      (G := Pihat) (M := BulkCover I.D) x)
    (hg := PartialDiffeomorph.isLocalDiffeomorph_glueInl I.glueMap _)

/-- **Lemma.** `bulkMap (g • p) = bulkMap p` (`Quotient.sound` with `⟨g, rfl⟩`). -/
theorem bulkMap_invariant (g : Pihat) (p : BulkCover I.D) : bulkMap I (g • p) = bulkMap I p := by
  unfold bulkMap
  congr 1
  exact Quotient.sound (a := g • p) (b := p) ⟨g, rfl⟩

/-- **Lemma.** `r_M ∘ bulkMap = rmin ∘ bulkProj` (`ConstructionInput.rM = gluedRadius`, Tau Ceti
`OpenPartialHomeomorph.glueDesc_glueInl`, `rBulk` of the class of `p`). -/
theorem bulkMap_radius (p : BulkCover I.D) :
    I.rM (bulkMap I p) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := by
  exact OpenPartialHomeomorph.glueDesc_glueInl (e := I.glueMap.toOpenPartialHomeomorph)
    (f := ⟨rBulk I.D, continuous_rBulk _⟩) (g := ⟨I.rCU, I.continuous_rCU⟩)
    (fun y hy => I.rBulk_glueFun hy) (Quotient.mk _ p)

/-- **Lemma.** Every point with `r_M > R` is in the image of `bulkMap`
(`exists_glueInl_eq_or_exists_glueInr_eq`; a core point with radius `> R` lies in the source of the
gluing map, so it equals `glueInl` of its image, `glueInl_apply_eq_glueInr`; `Quotient` is surjective). -/
theorem bulkMap_onto (x : I.sevenManifold.M) (hx : I.P.R < I.rM x) : ∃ p, bulkMap I p = x := by
  rcases OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq I.glueMap.toOpenPartialHomeomorph x with ⟨b, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep b
    exact ⟨p, rfl⟩
  · have hz : z ∈ I.glueMap.toOpenPartialHomeomorph.source := by
      show I.P.R < I.rCU z
      have : I.rM (I.glueMap.toOpenPartialHomeomorph.glueInr z) = I.rCU z := by
        exact OpenPartialHomeomorph.glueDesc_glueInr (e := I.glueMap.toOpenPartialHomeomorph)
          (f := ⟨rBulk I.D, continuous_rBulk _⟩) (g := ⟨I.rCU, I.continuous_rCU⟩)
          (fun y hy => I.rBulk_glueFun hy) z
      rwa [this] at hx
    obtain ⟨p, hp⟩ := Quotient.exists_rep (I.glueMap.toOpenPartialHomeomorph z)
    refine ⟨p, ?_⟩
    unfold bulkMap
    rw [hp, OpenPartialHomeomorph.glueInl_apply_eq_glueInr hz]

/-- Helper: the inclusion `famCore F` of the core of the family `F` into the four cores is a local
diffeomorphism (composite of two summand inclusions). -/
theorem maps_famCore_localDiffeo (F : Fam) :
    IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.famCore F) := by
  cases F
  · exact fun x => IsLocalDiffeomorphAt.comp (hf := TauCeti.isLocalDiffeomorph_sumInl x)
      (hg := TauCeti.isLocalDiffeomorph_sumInl _)
  · exact fun x => IsLocalDiffeomorphAt.comp (hf := TauCeti.isLocalDiffeomorph_sumInr x)
      (hg := TauCeti.isLocalDiffeomorph_sumInl _)
  · exact fun x => IsLocalDiffeomorphAt.comp (hf := TauCeti.isLocalDiffeomorph_sumInl x)
      (hg := TauCeti.isLocalDiffeomorph_sumInr _)
  · exact fun x => IsLocalDiffeomorphAt.comp (hf := TauCeti.isLocalDiffeomorph_sumInr x)
      (hg := TauCeti.isLocalDiffeomorph_sumInr _)

/-- **Lemma.** `coreMap F` is smooth (quotient by `coreGroup`, `famCore` an open
embedding into the sum, `glueInr` a local diffeomorphism). -/
theorem coreMap_smooth (F : Fam) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (coreMap I F) :=
  (PartialDiffeomorph.isLocalDiffeomorph_glueInr I.glueMap).contMDiff.comp
    ((I.contMDiff_famCore F).comp
    (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
      (G := coreGroup) (M := CoreCover I.P I.AH)).contMDiff)

/-- **Lemma.** `coreMap F` is a local diffeomorphism. -/
theorem coreMap_localDiffeo (F : Fam) : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (coreMap I F) :=
  fun x =>
  IsLocalDiffeomorphAt.comp
    (hf := IsLocalDiffeomorphAt.comp
      (hf := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
        (G := coreGroup) (M := CoreCover I.P I.AH) x)
      (hg := maps_famCore_localDiffeo I F _))
    (hg := PartialDiffeomorph.isLocalDiffeomorph_glueInr I.glueMap _)

/-- **Lemma.** `coreMap F (g • q) = coreMap F q` for `g ∈ coreGroup`. -/
theorem coreMap_invariant (F : Fam) (g : coreGroup) (q : CoreCover I.P I.AH) :
    coreMap I F (g • q) = coreMap I F q := by
  unfold coreMap
  congr 2
  exact Quotient.sound (a := g • q) (b := q) ⟨g, rfl⟩

/-- **Lemma.** `r_M ∘ coreMap F = g_s r_Y` (`glueDesc_glueInr`, `rCU_famCore`). -/
theorem coreMap_radius (F : Fam) (q : CoreCover I.P I.AH) :
    I.rM (coreMap I F q) = I.P.gs * I.AH.r q.1.2 := by
  exact (OpenPartialHomeomorph.glueDesc_glueInr (e := I.glueMap.toOpenPartialHomeomorph)
    (f := ⟨rBulk I.D, continuous_rBulk _⟩) (g := ⟨I.rCU, I.continuous_rCU⟩)
    (fun y hy => I.rBulk_glueFun hy) (I.famCore F (Quotient.mk _ q))).trans (I.rCU_famCore F q)

/-- **Lemma.** Compatibility with the gluing map: if `g_s r_Y(q) > R` and
`ν_F(q) = [p]` then `coreMap F q = bulkMap p` (`glueInl_apply_eq_glueInr` with
`I.glueFun_famCore`). -/
theorem coreMap_bulkMap (F : Fam) (q : CoreCover I.P I.AH) (p : BulkCover I.D)
    (hq : I.P.R < I.P.gs * I.AH.r q.1.2) (hν : I.N.ν F q = Quotient.mk _ p) :
    coreMap I F q = bulkMap I p := by
  have hz : I.famCore F (Quotient.mk _ q) ∈ I.glueMap.toOpenPartialHomeomorph.source := by
    show I.P.R < I.rCU _
    rw [I.rCU_famCore]; exact hq
  have h := OpenPartialHomeomorph.glueInl_apply_eq_glueInr hz
  have h2 : I.glueMap.toOpenPartialHomeomorph (I.famCore F (Quotient.mk _ q)) = Quotient.mk _ p := by
    show I.glueFun _ = _
    rw [I.glueFun_famCore, hν]
  rw [h2] at h
  exact h.symm

/-- **Lemma.** Every point with `r_M < r₁` is in the image of some `coreMap F`. -/
theorem coreMap_onto (x : I.sevenManifold.M) (hx : I.rM x < I.P.r1) : ∃ F q, coreMap I F q = x := by
  rcases OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq I.glueMap.toOpenPartialHomeomorph x with ⟨b, rfl⟩ | ⟨z, rfl⟩
  · have hb : rBulk I.D b < I.P.r1 := by
      have : I.rM (I.glueMap.toOpenPartialHomeomorph.glueInl b) = rBulk I.D b := by
        exact OpenPartialHomeomorph.glueDesc_glueInl (e := I.glueMap.toOpenPartialHomeomorph)
          (f := ⟨rBulk I.D, continuous_rBulk _⟩) (g := ⟨I.rCU, I.continuous_rCU⟩)
          (fun y hy => I.rBulk_glueFun hy) b
      rwa [this] at hx
    obtain ⟨F, q, hq, hν⟩ := I.N.ν_surj b hb
    obtain ⟨p, rfl⟩ := Quotient.exists_rep b
    exact ⟨F, q, coreMap_bulkMap I F q p hq hν⟩
  · rcases z with (c | c) | (c | c) <;> obtain ⟨q, rfl⟩ := Quotient.exists_rep c
    · exact ⟨.F0, q, rfl⟩
    · exact ⟨.F3, q, rfl⟩
    · exact ⟨.F1, q, rfl⟩
    · exact ⟨.F2, q, rfl⟩

section PathLift
open Set Metric

/-- Path lifting in the circle bundle `D.proj : D.P → HcircOpens`: every continuous path in the base lifts
to a continuous path in the total space from any point over its origin. Proof: Lebesgue number of the cover of
`[0,1]` by preimages of section domains; extend the lift step by step by a section corrected by a constant
rotation (`fibre_orbit`). -/
theorem maps_path_lift_aux {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2}
    (D : BulkDatum P F) (β : C(unitInterval, HcircOpens)) (p : D.P)
    (h0 : D.proj p = β 0) :
    ∃ L : C(unitInterval, D.P), L 0 = p ∧ ∀ t, D.proj (L t) = β t := by
  have hsec : ∀ b, ∃ U ∈ nhds b, ∃ s : HcircOpens → D.P, ContinuousOn s U ∧
      ∀ x ∈ U, D.proj (s x) = x := by
    intro b
    obtain ⟨U, hU, s, hs, hs2⟩ := D.local_section b
    exact ⟨U, hU, s, hs.continuousOn, hs2⟩
  choose U hU s hs hsU using hsec
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
    (c := fun b => β ⁻¹' interior (U b)) isCompact_univ
    (fun b => isOpen_interior.preimage β.continuous)
    (fun t _ => mem_iUnion.2 ⟨β t, mem_preimage.2 (mem_interior_iff_mem_nhds.2 (hU _))⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set h : ℝ := 1 / ((n : ℝ) + 1) with hh
  have hhpos : 0 < h := by positivity
  -- Q τ
  let Q : ℝ → Prop := fun τ => ∃ L : unitInterval → D.P, Continuous L ∧ L 0 = p ∧
    ∀ t : unitInterval, (t : ℝ) ≤ τ → D.proj (L t) = β t
  have step : ∀ τ : ℝ, 0 ≤ τ → Q τ → Q (τ + h) := by
    intro τ hτ ⟨L, hLc, hL0, hL⟩
    by_cases hτ1 : 1 ≤ τ
    · exact ⟨L, hLc, hL0, fun t ht => hL t (le_trans t.2.2 hτ1)⟩
    push Not at hτ1
    let τ0 : unitInterval := ⟨τ, hτ, hτ1.le⟩
    obtain ⟨b, hb⟩ := hleb τ0 (mem_univ _)
    have hbU : ∀ t : unitInterval, dist t τ0 < δ → β t ∈ U b := fun t ht =>
      interior_subset (hb (mem_ball.2 ht))
    have hτ0 : β τ0 ∈ U b := hbU τ0 (by simpa using hδ)
    obtain ⟨c, hc⟩ := D.fibre_orbit (s b (β τ0)) (L τ0) (by rw [hsU b _ hτ0, hL τ0 le_rfl])
    let u : unitInterval → unitInterval := fun t =>
      ⟨max τ (min (t : ℝ) (τ + h)), le_max_of_le_left hτ,
        max_le hτ1.le (le_trans (min_le_left _ _) t.2.2)⟩
    have hu : Continuous u := Continuous.subtype_mk (by fun_prop) _
    have hdist : ∀ t, dist (u t) τ0 ≤ h := by
      intro t
      rw [Subtype.dist_eq, Real.dist_eq]
      show |max τ (min (t : ℝ) (τ + h)) - τ| ≤ h
      rw [abs_le]
      constructor
      · linarith [le_max_left τ (min (t : ℝ) (τ + h))]
      · have : max τ (min (t : ℝ) (τ + h)) ≤ τ + h := max_le (by linarith) (min_le_right _ _)
        linarith
    have hmem : ∀ t, β (u t) ∈ U b := fun t => hbU _ (lt_of_le_of_lt (hdist t) hn)
    have hgc : Continuous fun t => D.rot c (s b (β (u t))) := by
      have h1 : Continuous fun t => s b (β (u t)) :=
        (hs b).comp_continuous (β.continuous.comp hu) hmem
      exact D.rot_smooth_joint.continuous.comp (continuous_const.prodMk h1)
    refine ⟨fun t => if (t : ℝ) ≤ τ then L t else D.rot c (s b (β (u t))), ?_, ?_, ?_⟩
    · refine Continuous.if_le hLc hgc continuous_subtypeVal continuous_const ?_
      intro t ht
      have : t = τ0 := Subtype.ext ht
      subst this
      have : u τ0 = τ0 := by
        apply Subtype.ext
        show max τ (min τ (τ + h)) = τ
        rw [min_eq_left (by linarith), max_self]
      simp only [this]
      exact hc
    · simp only [Set.Icc.coe_zero, hτ, ite_true]; exact hL0
    · intro t ht
      by_cases htτ : (t : ℝ) ≤ τ
      · simp only [htτ, ite_true]; exact hL t htτ
      · simp only [htτ, ite_false]
        push Not at htτ
        have hut : u t = t := by
          apply Subtype.ext
          show max τ (min (t : ℝ) (τ + h)) = t
          rw [min_eq_left ht, max_eq_right htτ.le]
        rw [D.proj_rot, hut, hsU b _ (hut ▸ hmem t)]
  have Q0 : Q 0 := by
    refine ⟨fun _ => p, continuous_const, rfl, fun t ht => ?_⟩
    have : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
    subst this; exact h0
  have hall : ∀ k : ℕ, Q ((k : ℝ) * h) := by
    intro k
    induction k with
    | zero => simpa using Q0
    | succ k ih =>
      have := step _ (by positivity) ih
      convert this using 2
      push_cast; ring
  have hn1 : ((n + 1 : ℕ) : ℝ) * h = 1 := by
    rw [hh]; push_cast; field_simp
  obtain ⟨L, hLc, hL0, hL⟩ := hn1 ▸ hall (n + 1)
  exact ⟨⟨L, hLc⟩, hL0, fun t => hL t t.2.2⟩

end PathLift

/-- **Lemma.** Continuous paths in `H° ∩ {r > R}` lift to the bulk cover from any
point over their origin. Proof plan: `D.local_section` and `D.fibre_orbit` make `D.proj` a fibre
bundle with fibre `S¹` (local trivialisations `(b, t) ↦ D.rot t (s b)`); lift on a subdivision of `[0,1]`
fine enough that each piece lies in a section domain (Lebesgue number, compactness of `[0,1]`),
correcting by a constant rotation at the break points. (Horizontality, used for the length bound of
the diameter argument, is a separate statement, not needed here.) -/
theorem bulk_lift (γ : C(unitInterval, H)) (p : BulkCover I.D) (h0 : bulkProj I.D p = γ 0)
    (hγ : ∀ t, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (γ t)) :
    ∃ γ' : C(unitInterval, BulkCover I.D), γ' 0 = p ∧ ∀ t, bulkProj I.D (γ' t) = γ t := by
  have hcirc : ∀ t, γ t ∈ Hcirc := fun t =>
    (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos _).1 (lt_trans I.P.R_pos (hγ t))
  let β : C(unitInterval, HcircOpens) := ⟨fun t => ⟨γ t, hcirc t⟩, Continuous.subtype_mk γ.continuous _⟩
  have hβ : ∀ t, ((β t : HcircOpens) : H) = γ t := fun t => rfl
  obtain ⟨L, hL0, hL⟩ := maps_path_lift_aux I.D β p.1 (Subtype.ext h0)
  have hrad : ∀ t, I.P.R < rTot I.D (L t) := by
    intro t
    have : rTot I.D (L t) = rmin I.P.L2 I.P.L3 I.P.LT (γ t) := by
      simp only [rTot, hL t, hβ]
    rw [this]; exact hγ t
  refine ⟨⟨fun t => ⟨L t, hrad t⟩, Continuous.subtype_mk L.continuous _⟩, ?_, ?_⟩
  · exact Subtype.ext hL0
  · intro t
    show ((I.D.proj (L t) : HcircOpens) : H) = γ t
    rw [hL t]; rfl

/-- **`L4Inputs` is delivered by L3's construction** (assembled from the lemmas above). -/
noncomputable def l4Inputs : L4Inputs I where
  bulkMap := bulkMap I
  bulkMap_smooth := bulkMap_smooth I
  bulkMap_localDiffeo := bulkMap_localDiffeo I
  bulkMap_invariant := bulkMap_invariant I
  bulkMap_radius := bulkMap_radius I
  bulkMap_onto := bulkMap_onto I
  coreMap := coreMap I
  coreMap_smooth := coreMap_smooth I
  coreMap_localDiffeo := coreMap_localDiffeo I
  coreMap_invariant := coreMap_invariant I
  coreMap_radius := coreMap_radius I
  coreMap_onto := coreMap_onto I
  coreMap_bulkMap := coreMap_bulkMap I
  lift := bulk_lift I

end Approx
end EinsteinSmallDiameter
