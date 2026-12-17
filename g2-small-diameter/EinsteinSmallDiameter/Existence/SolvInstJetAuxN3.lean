import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.CoreVectorVAux2
import EinsteinSmallDiameter.Existence.SolvInstOpsAux10
import EinsteinSmallDiameter.Assembly.Einstein

/-!
# Stokes for `topRatio`: `∫ topRatio_φ(dβ) dμ = 0` (helper of `SolvInstJetAuxN.integral_topRatio_mextDeriv`)

* `nj_rvf_frame`: `vol_{g_φ}(frame⁻¹ e) = -1` for the orientation of `Assembly.exists_orientation`;
* `nj_top_eq_ratio_rvf`: every 7-form `T` equals `topRatio_φ(T) · vol_{g_φ}`;
* `nj_integral_mextDeriv`: `normVol = c · vol`, `integral_comp_ofWithMetric`, `integralTopForm_smul_riemannianVolumeForm`
  and `integralTopForm_mextDeriv_eq_zero` (compact boundaryless `M`); continuity of `x ↦ topRatio (φ x) (dβ x)` by
  `sia_continuous_natural`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
namespace SolvJetAux
open G2 E7

set_option maxRecDepth 8000 in
/-- `vol_{g_φ}(frame⁻¹ e) = -1` for the orientation of `Assembly.exists_orientation`. -/
theorem nj_rvf_frame (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (ho : ∀ x, o.orientationAt x =
      (-(Assembly.frameBasis (frame (atPoint (k := 3) D.φ x))).orientation :
        Orientation ℝ (TangentSpace 𝓘₇ x) (Fin 7))) (x : D.M) :
    letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
    TauCeti.riemannianVolumeForm o x
      (fun i => ((frame (atPoint (k := 3) D.φ x)).symm (E7.e i) : TangentSpace 𝓘₇ x)) = -1 := by
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  have hon : Orthonormal ℝ (E := TangentSpace 𝓘₇ x) (Assembly.frameBasisT D.φ x) := by
    have hin : ∀ u v : TangentSpace 𝓘₇ x, inner ℝ u v =
        Assembly.formInner (atPoint (k := 3) D.φ x) u v := fun u v => rfl
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine (hin _ _).trans ?_
    show inner ℝ (frame (atPoint (k := 3) D.φ x) (Assembly.frameBasis (frame (atPoint (k := 3) D.φ x)) i))
      (frame (atPoint (k := 3) D.φ x) (Assembly.frameBasis (frame (atPoint (k := 3) D.φ x)) j)) = _
    rw [Assembly.frameBasis_apply, Assembly.frameBasis_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    have := orthonormal_iff_ite.1 G2.eb.orthonormal i j
    simpa [G2.eb_apply] using this
  let b := (Assembly.frameBasisT D.φ x).toOrthonormalBasis hon
  have hb : b.toBasis = Assembly.frameBasisT D.φ x :=
    Module.Basis.toBasis_toOrthonormalBasis _ _
  let _ := o.fact_finrank_tangentSpace x
  refine (TauCeti.riemannianVolumeForm_apply o x _).trans ?_
  have h1 : (TauCeti.Manifold.Orientation.orientationAt o x).volumeForm =
      -(Assembly.frameBasisT D.φ x).det := by
    have e1 : TauCeti.Manifold.Orientation.orientationAt o x =
        -(Assembly.frameBasisT D.φ x).orientation := ho x
    rw [e1, Orientation.volumeForm_neg_orientation,
      Orientation.volumeForm_robust (Assembly.frameBasisT D.φ x).orientation b (by rw [hb])]
    rw [hb]
  rw [h1]
  have h2 : (fun i => ((frame (atPoint (k := 3) D.φ x)).symm (E7.e i) : TangentSpace 𝓘₇ x)) =
      fun i => Assembly.frameBasisT D.φ x i :=
    funext fun i => (Assembly.frameBasis_apply _ i).symm
  rw [h2]
  simp
  exact Module.Basis.det_self _

set_option maxRecDepth 8000 in
/-- Every 7-form is its `topRatio` times the Riemannian volume form `vol_{g_φ}` of `o`. -/
theorem nj_top_eq_ratio_rvf (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (ho : ∀ x, o.orientationAt x =
      (-(Assembly.frameBasis (frame (atPoint (k := 3) D.φ x))).orientation :
        Orientation ℝ (TangentSpace 𝓘₇ x) (Fin 7))) (x : D.M) (T : Alt 7) (v : Fin 7 → E7) :
    letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
    T v = topRatio (atPoint (k := 3) D.φ x) T *
      TauCeti.riemannianVolumeForm o x (fun i => (v i : TangentSpace 𝓘₇ x)) := by
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  have hr := nj_rvf_frame D o ho x
  set w := atPoint (k := 3) D.φ x with hw
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  have hTr : topRatio w T = -T (fun i => (frame w).symm (E7.e i)) := by
    unfold topRatio; rw [hvol]; ring
  have h1 := T.toAlternatingMap.eq_smul_basis_det (Assembly.frameBasis (frame w))
  have h2 := (TauCeti.riemannianVolumeForm o x).toAlternatingMap.eq_smul_basis_det
    (Assembly.frameBasisT D.φ x)
  have e1 := congrArg (fun f : AlternatingMap ℝ E7 ℝ (Fin 7) => f v) h1
  have e2 := congrArg (fun f : AlternatingMap ℝ (TangentSpace 𝓘₇ x) ℝ (Fin 7) =>
    f (fun i => (v i : TangentSpace 𝓘₇ x))) h2
  simp only [smul_apply, smul_eq_mul, ContinuousAlternatingMap.coe_toAlternatingMap] at e1
  have e2' : TauCeti.riemannianVolumeForm o x (fun i => (v i : TangentSpace 𝓘₇ x)) =
      TauCeti.riemannianVolumeForm o x (Assembly.frameBasisT D.φ x) *
        (Assembly.frameBasisT D.φ x).det (fun i => (v i : TangentSpace 𝓘₇ x)) := e2
  have hb : (fun i => (frame w).symm (E7.e i)) = fun i => Assembly.frameBasis (frame w) i :=
    funext fun i => (Assembly.frameBasis_apply _ i).symm
  have hr' : TauCeti.riemannianVolumeForm o x (Assembly.frameBasisT D.φ x) = -1 := by
    have := hr
    rw [hb] at this
    exact this
  have e1' : T (fun i => (frame w).symm (E7.e i)) = T ⇑(Assembly.frameBasis (frame w)) := by
    rw [hb]
  have e3 : (Assembly.frameBasis (frame w)).det v =
      (Assembly.frameBasisT D.φ x).det (fun i => (v i : TangentSpace 𝓘₇ x)) := rfl
  rw [e3] at e1
  rw [hTr, e2', hr', e1', e1]
  ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem nj_integral_mextDeriv (D : G2Datum) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ 6)
    (hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β) :
    ∫ z, topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (atPoint (k := 7) (TauCeti.mextDeriv β) z.ofWithMetric) ∂Models.normVol D = 0 := by
  obtain ⟨o, ho⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  let g := Assembly.formMetric D
  letI : MeasurableSpace D.M := borel D.M
  haveI : BorelSpace D.M := ⟨rfl⟩
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hdβ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv β) :=
    TauCeti.isSmoothForm_mextDeriv hβ (by simp)
  let u : D.M → ℝ := fun x => topRatio (atPoint (k := 3) D.φ x)
    (atPoint (k := 7) (TauCeti.mextDeriv β) x)
  have hucont : Continuous u := by
    have hG : ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 7 => topRatio p.1 p.2.2) {p | IsPositive p.1} :=
      (sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 3 × Alt 7 => p.1)
        (g := fun p : Alt 3 × Alt 3 × Alt 7 => p.2.2) contDiff_fst.contDiffOn
        (contDiff_snd.comp contDiff_snd).contDiffOn (fun p hp => hp)).continuousOn
    exact sia_continuous_natural (M := D.M) (k₁ := 3) (k₂ := 7) (fun w _ b => topRatio w b) hG
      (fun w hw B a b => sia_topRatio_natural hw B b) D.φ (D.smooth.of_le (by simp)) D.positive
      D.φ (D.smooth.of_le (by simp)) (TauCeti.mextDeriv β) (hdβ.of_le (by simp))
  have hform : TauCeti.mextDeriv β = fun x => u x • TauCeti.riemannianVolumeForm o x := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have := nj_top_eq_ratio_rvf D o ho x (atPoint (k := 7) (TauCeti.mextDeriv β) x) v
    exact this
  have hstokes : TauCeti.integralTopForm o (TauCeti.mextDeriv β) = 0 :=
    TauCeti.integralTopForm_mextDeriv_eq_zero o (hβ.of_le (by simp))
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have h2 := TauCeti.WithMetric.integral_comp_ofWithMetric g (fun x => u x)
  show D.intU u = 0
  unfold G2Datum.intU Models.normVol
  rw [integral_smul_measure, h2]
  rw [← TauCeti.integralTopForm_smul_riemannianVolumeForm o hucont (HasCompactSupport.of_compactSpace u),
    ← hform, hstokes]
  simp

end SolvJetAux
end Existence
end EinsteinSmallDiameter
