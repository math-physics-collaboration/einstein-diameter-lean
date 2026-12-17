import EinsteinSmallDiameter.Existence.SolvInstJetAuxG
import EinsteinSmallDiameter.Existence.PackageFieldsIdentity
import EinsteinSmallDiameter.Existence.CoreVectorVAux2
import EinsteinSmallDiameter.Existence.SolvInstOpsAux3
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN2
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.JetIdentityLin3

/-!
# Helpers for `SolvInstJet.noether_P` and `SolvInstJet.integral_noether`

Proved here: `topRatio_wedge_eq_inner3φ` (`α ∧ β = ⟨α, ⋆_φ β⟩ vol_φ`, the pointwise algebra of
`integral_noether`). The other declarations are the exact sub-goals.

* `noether_P` = `lem_identity_lin` (+ `lem_identity_C1`, `wedge_curry_zero`, `mextDeriv_P`) + unfolding.
* `integral_noether` = `noether_leibniz` + `topRatio_wedge_eq_inner3φ` + `integral_topRatio_mextDeriv`
  (+ `noetherForm` evaluated on `![Z]` by `sdo_basisForm_apply`, integrability by continuity on the
  compact `M`).
-/

open scoped Manifold ContDiff
open MeasureTheory
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace SolvJetAux
open G2 E7

set_option maxRecDepth 4000 in
/-- `topRatio_w(α ∧ β) = ⟨α, ⋆_w β⟩_w` for a 3-form `α`, a 4-form `β` (any `w`: both sides are
computed in the frame `frame w`, which is an automorphism). -/
theorem topRatio_wedge_eq_inner3φ (w : Alt 3) (α : Alt 3) (β : Alt 4) :
    topRatio w (ContinuousAlternatingMap.wedge α β) =
      inner3φ w α (starφ w four_add_three β) := by
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  unfold topRatio
  rw [hvol]
  unfold inner3φ starφ
  generalize frame w = A
  rw [pullAlt_symm_pullAlt, altInner3_eq_formInner]
  set B : E7 →L[ℝ] E7 := ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hB
  set α' := pullAlt B α with hα'
  set β' := pullAlt B β with hβ'
  set γ' := o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) β' with hγ'
  have hβ : β' = o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) γ' := by
    rw [hγ', o7.formHodgeStar_formHodgeStar (deg7 (show 4 + 3 = 7 from rfl))
      (deg7 (show 3 + 4 = 7 from rfl))]
    norm_num
  obtain ⟨T, hT⟩ : ∃ T : Alt (3 + 4), T = ContinuousAlternatingMap.wedge α β := ⟨_, rfl⟩
  rw [← hT]
  have hpb : pullAlt B T = ContinuousAlternatingMap.wedge α' β' := by
    rw [hT]
    exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap B α β).symm
  have h1 : T (fun i => A.symm (E7.e i)) = (pullAlt B T) (fun i => E7.e i) := rfl
  rw [h1, hpb]
  have h3 : ContinuousAlternatingMap.wedge α' β' =
      ContinuousAlternatingMap.wedge α' (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) γ') :=
    congrArg (ContinuousAlternatingMap.wedge α') hβ
  have h2 : (ContinuousAlternatingMap.wedge α' β' : Alt (3 + 4)) (fun i => E7.e i) =
      TauCeti.alternatingFormInner E7 3 α' γ' *
        o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) := by
    rw [h3]
    exact o7.wedge_formHodgeStar_apply _ _ _ _
  have h4 : o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) = -1 := by
    have h2' : (fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm =
        ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
      funext i; fin_cases i <;> rfl
    rw [h2', vol_o7_e]
  rw [h2, h4]
  ring



/-- 8-forms vanish in dimension 7: `ι_Z(a ∧ b) = 0` for 4-forms, i.e.
`(ι_Z a) ∧ b + a ∧ (ι_Z b) = 0`. -/
theorem wedge_curry_zero (a b : Alt 4) (Z : E7) :
    (ContinuousAlternatingMap.wedge (a.curryLeft Z) b : Alt 7) +
      (ContinuousAlternatingMap.wedge a (b.curryLeft Z) : Alt 7) = 0 :=
  nj_wedge_curry_zero a b Z

/-- Derivative of the identity lemma for positive three-forms (`lem_identity_C1` applied to `φ + tη`, differentiated at `t = 0`). -/
theorem lem_identity_lin (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (x : D.M) (Z : E7) :
    (ContinuousAlternatingMap.wedge ((atPoint (k := 3) η x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) D.φ y) : Alt 4))) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv
          (fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4))) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) η x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta (atPoint (k := 3) D.φ x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv η) x) : Alt 7) = 0 := by
  exact ji_chart_lin D.φ η (D.smooth.of_le (by norm_num)) (hη.of_le (by norm_num))
    (fun x => D.positive x) x Z

noncomputable abbrev dThF (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4)

theorem P_eq_add (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    D.P η = (TauCeti.mextDeriv η + (-D.τ₀) • dThF D η : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := by
  funext x
  change atPoint (k := 4) (TauCeti.mextDeriv η) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (η x) =
    atPoint (k := 4) (TauCeti.mextDeriv η) x + (-D.τ₀) • (fderiv ℝ Theta (D.φ x) (η x))
  exact key4 _ _ _

/-- `d(P η) = -τ₀ d(Θ'_φ η)` (uses `d d η = 0`). -/
theorem mextDeriv_P (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (x : D.M) :
    atPoint (k := 5) (TauCeti.mextDeriv (D.P η)) x =
      (-D.τ₀) • atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) η y) : Alt 4))) x := by
  have hdη : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv η) :=
    TauCeti.isSmoothForm_mextDeriv hη (by simp)
  have hΘ : TauCeti.IsSmoothForm 𝓘₇ ∞ (dThF D η) := SolvOpsAux.isSmoothForm_dThetaL (D := D) η hη
  have hd1 : DifferentiableWithinAt ℝ ((TauCeti.mextDeriv η).inChartAt x) (Set.range 𝓘₇)
      (extChartAt 𝓘₇ x x) :=
    by simpa only [Set.preimage_univ, Set.univ_inter] using
      (TauCeti.mextDeriv η).differentiableWithinAt_inChartAt
        (hdη.contMDiff.mdifferentiableAt (x := x) (by simp))
  have hd2 : DifferentiableWithinAt ℝ (((-D.τ₀) • dThF D η : TauCeti.RoughForm 𝓘₇ D.M ℝ 4).inChartAt x)
      (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    by simpa only [Set.preimage_univ, Set.univ_inter] using
      (((-D.τ₀) • dThF D η : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)).differentiableWithinAt_inChartAt
        ((hΘ.smul _).contMDiff.mdifferentiableAt (x := x) (by simp))
  have hdd : TauCeti.mextDeriv (TauCeti.mextDeriv η) = 0 :=
    TauCeti.SmoothForm.mextDeriv_mextDeriv (⟨η, hη.mem_smoothBundleForms⟩ : TauCeti.SmoothForm 𝓘₇ D.M ℝ 3)
  have hx : TauCeti.mextDeriv (D.P η) x =
      ((-D.τ₀) • TauCeti.mextDeriv (dThF D η)) x := by
    rw [P_eq_add, TauCeti.mextDeriv_add hd1 hd2, TauCeti.mextDeriv_smul, hdd]
    simp
  exact hx

/-- `topRatio` of an equation `X = Y - Z'` (abstract atoms; avoids instance comparisons in the kernel). -/
theorem nj_topRatio_eq_sub (w : Alt 3) (X Y Z' : Alt 7) (h : X = Y - Z') :
    topRatio w X = topRatio w Y - topRatio w Z' := by
  subst h
  exact sdo_topRatio_sub w Y Z'

/-- Pointwise Leibniz form of the Noether identity (`B_φ(f)(Z) = L_Zφ ∧ f - d(ι_Zφ ∧ f)`), as ratios
to `vol_φ`. -/
theorem noether_leibniz (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (x : D.M) :
    topRatio (atPoint (k := 3) D.φ x)
      (-(ContinuousAlternatingMap.wedge ((atPoint (k := 3) D.φ x).curryLeft (Z x))
          (atPoint (k := 5) (TauCeti.mextDeriv f) x) : Alt 7) +
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft (Z x))
          (atPoint (k := 4) f x) : Alt 7)) =
      topRatio (atPoint (k := 3) D.φ x)
        (ContinuousAlternatingMap.wedge (atPoint (k := 3) (D.gaugeMap Z) x) (atPoint (k := 4) f x) : Alt 7) -
      topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f)) x) := by
  exact nj_topRatio_eq_sub _ _ _ _ (nj_leibniz_alt D f hf Z hZ x)

/-- Stokes on the closed manifold: `∫ (dβ)/vol_φ dμ = 0` for a smooth 6-form `β`
(`TauCeti.integralTopForm_mextDeriv_eq_zero`, `TauCeti.integralTopForm_smul_riemannianVolumeForm`,
`riemannianVolumeForm o = volφ`, `Assembly.exists_orientation`). -/
theorem integral_topRatio_mextDeriv (D : G2Datum) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ 6)
    (hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β) :
    ∫ z, topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (atPoint (k := 7) (TauCeti.mextDeriv β) z.ofWithMetric) ∂Models.normVol D = 0 :=
  nj_integral_mextDeriv D β hβ

end SolvJetAux
end Existence
end EinsteinSmallDiameter
