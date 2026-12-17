import EinsteinSmallDiameter.Existence.SolvInstL2Forms
import EinsteinSmallDiameter.Existence.SolvInstBackOpJ
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4b
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN
import EinsteinSmallDiameter.Existence.SpacesFlat
import EinsteinSmallDiameter.Existence.SolvInstOpsAux8
import EinsteinSmallDiameter.Existence.SolvInstOpsAux4

/-!
# `dRegW`, auxiliary file 5: formal adjointness of `𝔤` and `𝔤*` on smooth data

`gauge_adj_sm`: `⟪[𝔤*w], [Z♭]⟫_{L²_φ} = ⟪[w], [𝔤Z]⟫_{L²_φ}` for smooth `w`, `Z`.

The proof is a verbatim copy of `GrpE.gauge_adj_smooth` (`SolvInstStepsSplit3Aux5.lean`) and of the
helpers it uses (`SolvInstStepsSplitRAux2/3/5.lean`), which cannot be imported here: those files
import `SolvInstStepsSplitDt`, which imports `SolvInstStepsSplitRegW`, which imports the file using this one.
All names are in the namespace `RegWA`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti MeasureTheory Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace RegWA

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7


/-- Helper `grpD_altInnerK_one` (statement and use: see the module docstring). -/
theorem grpD_altInnerK_one (ℓ ℓ' : E7 →L[ℝ] ℝ) :
    altInnerK 1 (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ') =
      ∑ i : Fin 7, ℓ (E7.e i) * ℓ' (E7.e i) := by
  unfold altInnerK
  rw [Nat.factorial_one]
  simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 7)) _ _ (fun f => ?_)
  simp [Equiv.funUnique]

/-- Helper `grpD_innerK_flat` (statement and use: see the module docstring). -/
theorem grpD_innerK_flat (A : E7 ≃L[ℝ] E7) (α : Alt 1) (Z : E7) :
    altInnerK 1 (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
          ((innerSL ℝ (A Z)).comp (A : E7 →L[ℝ] E7)))) = α (fun _ => Z) := by
  obtain ⟨ℓ, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).surjective α
  have hp : ∀ (B : E7 →L[ℝ] E7) (m : E7 →L[ℝ] ℝ),
      pullAlt B (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) m) =
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (m.comp B) := by
    intro B m; ext v; simp [pullAlt]
  rw [hp, hp, grpD_altInnerK_one]
  have h1 : ∀ i : Fin 7, (((innerSL ℝ (A Z)).comp (A : E7 →L[ℝ] E7)).comp
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) (E7.e i) = E7.coord i (A Z) := by
    intro i
    simp [E7.inner_e_right]
  simp only [h1]
  have h2 : ∑ i : Fin 7, (ℓ.comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) (E7.e i) *
      E7.coord i (A Z) = ℓ (A.symm (A Z)) := by
    conv_rhs => rw [E7.eq_sum_e (A Z)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [mul_comm]
  rw [h2]
  simp

/-- Helper `grpD_altInner3_eq` (statement and use: see the module docstring). -/
theorem grpD_altInner3_eq (a b : Alt 3) : altInner3 a b = altInnerK 3 a b := by
  unfold altInner3 altInnerK
  rw [G2.sum_pi_three]
  norm_num [Nat.factorial]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  have : (fun m : Fin 3 => E7.e (![i, j, k] m)) = ![E7.e i, E7.e j, E7.e k] := by
    ext m; fin_cases m <;> rfl
  rw [this]

/-- Helper `grpD_inner3_eq` (statement and use: see the module docstring). -/
theorem grpD_inner3_eq (w a b : Alt 3) : inner3φ w a b = innerKφ w a b := by
  unfold inner3φ innerKφ
  exact grpD_altInner3_eq _ _
/-- Helper `grpD_star_star` (statement and use: see the module docstring). -/
theorem grpD_star_star (w : Alt 3) (β : Alt 3) :
    starφ w Models.four_add_three (starφ w three_add_four β) = β := by
  set A : E7 ≃L[ℝ] E7 := frame w with hA
  have key : ∀ {l : ℕ} (x : Alt l), pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (A : E7 →L[ℝ] E7) x) = x := by
    intro l x
    rw [← pullAlt_comp]
    convert pullAlt_id x using 2
    ext v; simp
  have key2 : ∀ {l : ℕ} (x : Alt l), pullAlt (A : E7 →L[ℝ] E7)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x) = x := by
    intro l x
    rw [← pullAlt_comp]
    convert pullAlt_id x using 2
    ext v; simp
  unfold starφ
  rw [← hA, key, G2.o7.formHodgeStar_formHodgeStar three_add_four Models.four_add_three]
  norm_num
  exact key2 β
variable {D : G2Datum}

/-- Helper `grpD_smooth_gaugeMap` (statement and use: see the module docstring). -/
theorem grpD_smooth_gaugeMap (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.gaugeMap Z) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨_, -, -, hmem⟩ := SolvOpsAux.isWeakOp_gaugeMap D o
  exact (SolvOpsAux.mem_SmF_iff _).1 (hmem _ ((SolvOpsAux.mem_SmVF_iff Z).2 hZ)).1
/-- Helper `grpD_inner_one_flat` (statement and use: see the module docstring). -/
theorem grpD_inner_one_flat (α : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪smL D 1 α, smL D 1 (flatφ D.φ Z)⟫ =
      ∫ z, (α z.ofWithMetric) ![Z z.ofWithMetric] ∂Models.normVol D := by
  rw [inner_smL D _ _ hα (SolvOpsAux.sdo_flat_smooth D Z hZ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have := grpD_innerK_flat (frame (D.φ z.ofWithMetric)) (α z.ofWithMetric) (Z z.ofWithMetric)
  have hv : (![Z z.ofWithMetric] : Fin 1 → E7) = fun _ => Z z.ofWithMetric := by
    funext i; fin_cases i; rfl
  exact this.trans (congrArg (fun v => α z.ofWithMetric v) hv.symm)
section Alg
open G2 E7

set_option maxRecDepth 4000 in
/-- `topRatio_w(α ∧ β) = ⟨α, ⋆_w β⟩_w` for a 2-form `α`, a 5-form `β`. -/
theorem topRatio_wedge_eq_inner2φ (w : Alt 3) (α : Alt 2) (β : Alt 5) :
    topRatio w (ContinuousAlternatingMap.wedge α β) =
      inner2φ w α (starφ w five_add_two β) := by
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  unfold topRatio
  rw [hvol]
  unfold inner2φ starφ
  generalize frame w = A
  rw [pullAlt_symm_pullAlt, csn_altInner2_eq]
  set B : E7 →L[ℝ] E7 := ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hB
  set α' := pullAlt B α with hα'
  set β' := pullAlt B β with hβ'
  set γ' := o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) β' with hγ'
  have hβ : β' = o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl)) γ' := by
    rw [hγ', o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (deg7 (show 2 + 5 = 7 from rfl))]
    norm_num
  obtain ⟨T, hT⟩ : ∃ T : Alt (2 + 5), T = ContinuousAlternatingMap.wedge α β := ⟨_, rfl⟩
  rw [← hT]
  have hpb : pullAlt B T = ContinuousAlternatingMap.wedge α' β' := by
    rw [hT]
    exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap B α β).symm
  have h1 : T (fun i => A.symm (E7.e i)) = (pullAlt B T) (fun i => E7.e i) := rfl
  rw [h1, hpb]
  have h3 : ContinuousAlternatingMap.wedge α' β' =
      ContinuousAlternatingMap.wedge α' (o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl)) γ') :=
    congrArg (ContinuousAlternatingMap.wedge α') hβ
  have h2 : (ContinuousAlternatingMap.wedge α' β' : Alt (2 + 5)) (fun i => E7.e i) =
      TauCeti.alternatingFormInner E7 2 α' γ' *
        o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 2 + 5 = 7 from rfl)).trans (Fact.out)).symm) := by
    rw [h3]
    exact o7.wedge_formHodgeStar_apply _ _ _ _
  have h4 : o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 2 + 5 = 7 from rfl)).trans (Fact.out)).symm) = -1 := by
    have h2' : (fun i => E7.e i) ∘ finCongr ((deg7 (show 2 + 5 = 7 from rfl)).trans (Fact.out)).symm =
        ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
      funext i; fin_cases i <;> rfl
    rw [h2', vol_o7_e]
  rw [h2, h4]
  ring



end Alg

theorem pullAlt_neg_E {k : ℕ} (A : E7 →L[ℝ] E7) (η : Alt k) : pullAlt A (-η) = -pullAlt A η := by
  ext v; simp [pullAlt]

theorem inner2φ_neg_right (w : Alt 3) (a b : Alt 2) : inner2φ w a (-b) = -inner2φ w a b := by
  unfold inner2φ
  rw [pullAlt_neg_E]
  unfold altInner2
  simp [mul_neg, Finset.sum_neg_distrib]


theorem cancel_E (a b : ℝ) : a = a + b + -b := by ring

theorem inner3φ_add_left_E (w : Alt 3) (a b c : Alt 3) :
    inner3φ w (a + b) c = inner3φ w a c + inner3φ w b c := by
  rw [grpD_inner3_eq, grpD_inner3_eq, grpD_inner3_eq]
  exact L2FormsAux.innerKφ_add_left _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Pointwise Stokes identity for `⟨dα, ζ⟩`: `⟨dα, ζ⟩ = topRatio d(α ∧ ⋆ζ) + ⟨α, d*ζ⟩`. -/
theorem gauge_pt (D : G2Datum) (α : TauCeti.RoughForm 𝓘₇ D.M ℝ 2) (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (x : D.M) :
    inner3φ (D.φ x) (atPoint (k := 3) (TauCeti.mextDeriv α) x) (ζ x) =
      topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge α (fun y => starφ (D.φ y) three_add_four (ζ y)) :
          TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) x) +
      inner2φ (D.φ x) (atPoint (k := 2) α x) (codiff3 D.φ ζ x) := by
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun y => starφ (D.φ y) three_add_four (ζ y)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) ζ hζ
  have hX : ∀ v : Fin 7 → E7, (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge α ν : TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) x) v =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) (atPoint (k := 3) (TauCeti.mextDeriv α) x)
        (atPoint (k := 4) ν x) : Alt 7) v +
      (-1 : ℝ) ^ 2 • (ContinuousAlternatingMap.wedge (k := 2) (l := 5)
        (atPoint (k := 2) α x) (atPoint (k := 5) (TauCeti.mextDeriv ν) x) : Alt 7) v :=
    fun v => SolvJetAux.nj_leib24 α ν hα hν x _ _ _ _ _ rfl rfl rfl rfl rfl v
  have hXe : (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge α ν : TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) x) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) (atPoint (k := 3) (TauCeti.mextDeriv α) x)
        (atPoint (k := 4) ν x) : Alt 7) +
      (ContinuousAlternatingMap.wedge (k := 2) (l := 5)
        (atPoint (k := 2) α x) (atPoint (k := 5) (TauCeti.mextDeriv ν) x) : Alt 7) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hX v, ContinuousAlternatingMap.add_apply]
    norm_num
  have e1 : starφ (atPoint (k := 3) D.φ x) Models.four_add_three (atPoint (k := 4) ν x) = ζ x :=
    grpD_star_star (D.φ x) (ζ x)
  have e2 : inner2φ (D.φ x) (atPoint (k := 2) α x) (codiff3 D.φ ζ x) =
      -inner2φ (D.φ x) (atPoint (k := 2) α x)
        (starφ (D.φ x) five_add_two (atPoint (k := 5) (TauCeti.mextDeriv ν) x)) :=
    inner2φ_neg_right _ _ _
  have e3 := SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three)
    (atPoint (k := 3) D.φ x) (atPoint (k := 3) (TauCeti.mextDeriv α) x) (atPoint (k := 4) ν x)
  have e4 := topRatio_wedge_eq_inner2φ (atPoint (k := 3) D.φ x) (atPoint (k := 2) α x)
    (atPoint (k := 5) (TauCeti.mextDeriv ν) x)
  show _ = topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge α ν : TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) x) + _
  rw [hXe, sdo_topRatio_add, e3, e4, e2, e1]
  exact cancel_E _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Continuity of the Stokes density `topRatio (dβ)` of a smooth 6-form. -/
theorem continuous_topRatio_d (D : G2Datum) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ 6)
    (hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β) :
    Continuous (fun x : D.M => topRatio (atPoint (k := 3) D.φ x)
      (atPoint (k := 7) (TauCeti.mextDeriv β) x)) := by
  have hdβ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv β) :=
    TauCeti.isSmoothForm_mextDeriv hβ (by simp)
  have hG : ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 7 => topRatio p.1 p.2.2) {p | IsPositive p.1} :=
    (sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 3 × Alt 7 => p.1)
      (g := fun p : Alt 3 × Alt 3 × Alt 7 => p.2.2) contDiff_fst.contDiffOn
      (contDiff_snd.comp contDiff_snd).contDiffOn (fun p hp => hp)).continuousOn
  exact sia_continuous_natural (M := D.M) (k₁ := 3) (k₂ := 7) (fun w _ b => topRatio w b) hG
    (fun w hw B a b => sia_topRatio_natural hw B b) D.φ (D.smooth.of_le (by simp)) D.positive
    D.φ (D.smooth.of_le (by simp)) _ (hdβ.of_le (by simp))

section Gauge
variable {D : G2Datum}

/-- `gaugeForm1` as a sum of two bundle maps (copy of `GrpF.gaugeForm1_eq`). -/
theorem gaugeForm1_eq_E (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    gaugeForm1 D.φ w = fun x => SolvOpsAux.sdoG2 D x
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) +
      SolvOpsAux.sdoG1 D x (w x) := by
  funext x
  exact ((SolvOpsAux.sdo_gauge_pt (D.φ x) (D.φ x) _ _ _).trans rfl).symm

/-- `𝔤*_φ` of a smooth form is smooth. -/
theorem isSmoothForm_gaugeForm1_E (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) : TauCeti.IsSmoothForm 𝓘₇ ∞ (gaugeForm1 D.φ w) := by
  rw [gaugeForm1_eq_E]
  exact (SolvOpsAux.sdoG2_smooth D _ (TauCeti.isSmoothForm_mextDeriv
    (SolvOpsAux.isSmoothForm_starL D w hw) (by simp))).add (SolvOpsAux.sdoG1_smooth D w hw)

/-- `(𝔤*ζ)(Z) = gaugeFun ζ Z` (linearity of `gaugeFun` in `Z`). -/
theorem gaugeForm1_eval (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) (Z : E7) :
    gaugeForm1 D.φ w x ![Z] = gaugeFun D.φ w x Z := by
  have hg : ∀ Z, gaugeFun D.φ w x Z = sdoFG2 (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) Z +
      sdoFG1 (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) Z :=
    fun Z => rfl
  have hadd : ∀ Z Z', gaugeFun D.φ w x (Z + Z') = gaugeFun D.φ w x Z + gaugeFun D.φ w x Z' := by
    intro Z Z'
    have h2 := sdoFG2_add_Z (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) Z Z'
    have h1 := sdoFG1_add_Z (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) Z Z'
    rw [hg, hg, hg, h2, h1]; ring
  have hsm : ∀ (c : ℝ) Z, gaugeFun D.φ w x (c • Z) = c * gaugeFun D.φ w x Z := by
    intro c Z
    have h2 := sdoFG2_smul_Z (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) c Z
    have h1 := sdoFG1_smul_Z (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) c Z
    rw [hg, hg, h2, h1]; ring
  have h1 := sdo_basisForm_apply (gaugeFun D.φ w x) hadd hsm (fun _ => Z)
  exact h1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- Formal adjointness on smooth forms:
`⟪𝔤Z, ζ⟫ = ∫ (𝔤*ζ)(Z) dμ`. -/
theorem gauge_adj_smooth (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z)
    (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    ⟪smL D 3 (D.gaugeMap Z), smL D 3 ζ⟫ =
      ∫ z, gaugeFun D.φ ζ z.ofWithMetric (Z z.ofWithMetric) ∂Models.normVol D := by
  rw [inner_smL D _ _ (grpD_smooth_gaugeMap Z hZ) hζ]
  have hα : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z D.φ) := D.smooth.interior hZ
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun y => starφ (D.φ y) three_add_four (ζ y) :
      TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :=
    SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) ζ hζ
  have hβ : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ)
        (fun y => starφ (D.φ y) three_add_four (ζ y)) : TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4)) :=
    TauCeti.IsSmoothForm.wedge hα hν
  let Bf : D.M → ℝ := fun x => topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ)
        (fun y => starφ (D.φ y) three_add_four (ζ y)) : TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) x)
  have hBc : Continuous Bf := continuous_topRatio_d D _ hβ
  have hB0 : ∫ z, Bf z.ofWithMetric ∂Models.normVol D = 0 := SolvJetAux.nj_integral_mextDeriv D _ hβ
  have hBi := D.intU_integrable Bf hBc
  have hpi := pairK_integrable D (D.gaugeMap Z) ζ (grpD_smooth_gaugeMap Z hZ) hζ
  have hkey : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      pairK D (D.gaugeMap Z) ζ z = Bf z.ofWithMetric +
        gaugeFun D.φ ζ z.ofWithMetric (Z z.ofWithMetric) := by
    intro z
    set x := z.ofWithMetric with hx
    have hg : atPoint (k := 3) (D.gaugeMap Z) x =
        atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x +
          (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x) := by
      have hβ' : atPoint (k := 3) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) x =
          (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x) :=
        TauCeti.RoughForm.interior_apply_eq_curryLeft Z (TauCeti.mextDeriv D.φ) x
      exact (rfl : atPoint (k := 3) (D.gaugeMap Z) x =
        atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x +
          atPoint (k := 3) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) x).trans
        (congrArg (fun y => atPoint (k := 3) (TauCeti.mextDeriv
          (TauCeti.RoughForm.interior Z D.φ)) x + y) hβ')
    have hα' : atPoint (k := 2) (TauCeti.RoughForm.interior Z D.φ) x =
        (atPoint (k := 3) D.φ x).curryLeft (Z x) :=
      TauCeti.RoughForm.interior_apply_eq_curryLeft Z D.φ x
    have h1 : pairK D (D.gaugeMap Z) ζ z = inner3φ (D.φ x) (atPoint (k := 3) (D.gaugeMap Z) x) (ζ x) :=
      (grpD_inner3_eq _ _ _).symm
    rw [h1, hg]
    have hadd : inner3φ (D.φ x) (atPoint (k := 3) (TauCeti.mextDeriv
        (TauCeti.RoughForm.interior Z D.φ)) x +
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x)) (ζ x) =
        inner3φ (D.φ x) (atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x) (ζ x) +
        inner3φ (D.φ x) ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x)) (ζ x) :=
      inner3φ_add_left_E _ _ _ _
    have hgf : gaugeFun D.φ ζ x (Z x) =
        inner2φ (D.φ x) ((atPoint (k := 3) D.φ x).curryLeft (Z x)) (codiff3 D.φ ζ x) +
        inner3φ (D.φ x) ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x)) (ζ x) := rfl
    rw [hadd, gauge_pt D _ ζ hα hζ x, hα', hgf]
    exact add_assoc _ _ _
  have hGi : Integrable (fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
      gaugeFun D.φ ζ z.ofWithMetric (Z z.ofWithMetric)) (Models.normVol D) := by
    have := hpi.sub hBi
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, hkey z]; ring
  calc ∫ z, pairK D (D.gaugeMap Z) ζ z ∂Models.normVol D
      = ∫ z, (Bf z.ofWithMetric + gaugeFun D.φ ζ z.ofWithMetric (Z z.ofWithMetric))
          ∂Models.normVol D := integral_congr_ae (Filter.Eventually.of_forall hkey)
    _ = _ := by rw [integral_add hBi hGi, hB0, zero_add]

end Gauge

/-- **Formal adjointness of `𝔤*` and `𝔤` on smooth data, in `L²_φ`:**
`⟪[𝔤*w], [Z♭]⟫ = ⟪[w], [𝔤Z]⟫`. -/
theorem gauge_adj_sm (D : G2Datum) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    ⟪smL D 1 (gaugeForm1 D.φ w), smL D 1 (flatφ D.φ Z)⟫ =
      ⟪smL D 3 w, smL D 3 (D.gaugeMap Z)⟫ := by
  rw [← real_inner_comm (smL D 3 w) (smL D 3 (D.gaugeMap Z)), gauge_adj_smooth Z hZ w hw,
    grpD_inner_one_flat _ (isSmoothForm_gaugeForm1_E w hw) Z hZ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (gaugeForm1_eval w z.ofWithMetric (Z z.ofWithMetric))


end RegWA
end Existence
end EinsteinSmallDiameter
