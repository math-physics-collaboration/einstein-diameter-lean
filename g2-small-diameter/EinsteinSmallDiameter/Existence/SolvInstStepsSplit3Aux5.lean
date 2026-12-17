import EinsteinSmallDiameter.Existence.SolvInstStepsSplitR
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4b
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN

/-!
# Helpers (5): formal adjointness of `𝔤 : Z ↦ L_Zφ` and `𝔤*` (Stokes)

`gauge_adj_H1`: for `η ∈ H¹(Λ³)` and smooth `Z`,
`⟪η, 𝔤Z⟫_{L²_φ} = ⟪𝔤*η, Z♭⟫_{L²_φ}` (continuity and density; on smooth `η` it is Stokes for
`d(ι_Zφ ∧ ⋆η)` together with `α ∧ β = ⟨α, ⋆β⟩ vol` in degrees `(3,4)` and `(2,5)`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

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

end GrpE
end Existence
end EinsteinSmallDiameter
