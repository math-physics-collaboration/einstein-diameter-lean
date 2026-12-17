import EinsteinSmallDiameter.Existence.SolvInstOpsAux

/-!
# Bridge, generic layer: smooth sections are locally Sobolev of every order

Used by `SolvInstBridge.lean` (`memSobolev_ofSection`) and by `SolvInstOpsAux2.lean`
(`memSobolev_ofVF`): both follow from `SolvOpsAux.ofSection_isLocallySobolevAt` and
`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`.
-/

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux
open TauCeti TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]

/-- **Smooth sections are locally `Hˢ` of every order at every point.** For a smooth section `u`
of a vector bundle over a manifold modelled on `ℝⁿ`, the distributional section `ofSection u` is
`H^s` near every `x`, for every real `s`. Proof: the chart `c` = restriction of the preferred chart
at `x` to the base set of the preferred frame of the dual-density bundle; by
`TauCeti.chartDistributionCLM_ofSection_apply_apply` the component of `ofSection u` along `v` in
`(t, c)` is `φ ↦ ∫ φ · v(localRep u x)` w.r.t. the Haar measure of the fixed basis, i.e.
`ofFun` of the smooth function `k · v ∘ localRep` for Lebesgue measure (`k` the scalar factor);
smooth functions are locally `Hˢ` (`Distribution.isLocallySobolevAt_ofFun`), and
`IsLocallyAt.intro` gives the claim. Hypothesis `hu` is `u ∈ SmoothSec n F₁ V₁`
(spelled out, so that vector-field and form versions are the same lemma). -/
theorem ofSection_isLocallySobolevAt {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) (s : ℝ) (x : M) :
    IsLocallySobolevAt s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) x := by
  have hloc := SmoothSec.locallyIntegrable hu
  let t := trivializationAt (F₁ →L[ℝ] ℝ)
    (fun y ↦ V₁ y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y) x
  let c := (chartAt (CoordinateSpace n) x).restrOpen t.baseSet t.open_baseSet
  have hcsrc : c.source = (chartAt (CoordinateSpace n) x).source ∩ t.baseSet := rfl
  have hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source :=
    (contMDiffOn_chart (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)).mono
      (by rw [hcsrc]; exact inter_subset_left)
  have hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)).mono
      (by intro y hy; exact hy.1)
  have hct : c.source ⊆ t.baseSet := by rw [hcsrc]; exact inter_subset_right
  have hxc : x ∈ c.source := by
    rw [hcsrc]; exact ⟨mem_chart_source _ x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hcα : ∀ y ∈ c.source, c y = extChartAt 𝓘(ℝ, CoordinateSpace n) x y := fun y _ => rfl
  refine IsLocallyAt.intro (P := fun _ S y ↦ S.IsLocallySobolevAt s y) _ hc hcs hct hxc ?_
  intro v
  have hkey : ∀ (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : F₁ →L[ℝ] ℝ),
      t.chartDistributionCLM c hc hct (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) φ v =
      ∫ y, φ y * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y)
        ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar :=
    chartDistributionCLM_ofSection_apply_apply (I := 𝓘(ℝ, CoordinateSpace n)) (G := F₁) (u := u) (α := x) c hc hct hcα hloc
  have hsrc : ∀ y ∈ c.source, y ∈ FirstJetBundle.baseSet (H := CoordinateSpace n) F₁ V₁ x := by
    intro y hy
    have h := hct hy
    rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
    exact ⟨h.1, h.2⟩
  have hsm : ContDiffOn ℝ ∞ (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x) c.target := by
    intro z hz
    have hy := c.map_target hz
    have h1 := FirstJetBundle.contDiffAt_localRep 𝓘(ℝ, CoordinateSpace n) F₁
      (hu.contMDiffAt (x := c.symm z)) (hsrc _ hy)
    have h2 : extChartAt 𝓘(ℝ, CoordinateSpace n) x (c.symm z) = z := c.right_inv hz
    rw [h2] at h1
    exact h1.contDiffWithinAt
  have hν : (Module.finBasis ℝ (CoordinateSpace n)).addHaar =
      (Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
        (volume : Measure (CoordinateSpace n))) • (volume : Measure (CoordinateSpace n)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set k : NNReal := Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
        (volume : Measure (CoordinateSpace n))
  let g : CoordinateSpace n → ℂ := fun y => (((k : ℝ) * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y) : ℝ) : ℂ)
  have hg : ContDiffOn ℝ ∞ g c.target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_const.mul v.contDiff).comp_contDiffOn hsm)
  have key : t.chartComponent c hc hct (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) v =
      Distribution.ofFun ⟨c.target, c.open_target⟩ g volume ⊤ := by
    ext φ
    have hgl : LocallyIntegrableOn g (⟨c.target, c.open_target⟩ : TopologicalSpace.Opens (CoordinateSpace n)) volume :=
      hg.continuousOn.locallyIntegrableOn c.open_target.measurableSet
    rw [Distribution.ofFun_apply hgl, Bundle.Trivialization.chartComponent_def]
    simp only [Distribution.mapCLM_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.apply_apply, hkey φ v]
    rw [hν, integral_smul_nnreal_measure]
    simp only [g, Complex.real_smul, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    congr 1
    rw [NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  show Distribution.IsLocallySobolevAt s _ (c x)
  rw [key]
  exact Distribution.isLocallySobolevAt_ofFun hg (c.map_source hxc)
/-- **Smooth sections are determined by their distributions.** If two smooth sections have the same
`ofSection` distribution then they are equal. Proof: in the chart `c` at `x` the components of the
two distributions coincide, so `∫ φ · v(localRep u) = ∫ φ · v(localRep u')` for all test `φ`;
the fundamental lemma on the open chart target (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`)
and continuity give `localRep u = localRep u'`, hence `u x = u' x`. -/
theorem ofSection_injective {u u' : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) (hu' : u' ∈ SmoothSec n F₁ V₁)
    (h : BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u = BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u') (x : M) : u x = u' x := by
  have hloc := SmoothSec.locallyIntegrable hu
  have hloc' := SmoothSec.locallyIntegrable hu'
  let t := trivializationAt (F₁ →L[ℝ] ℝ)
    (fun y ↦ V₁ y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y) x
  let c := (chartAt (CoordinateSpace n) x).restrOpen t.baseSet t.open_baseSet
  have hcsrc : c.source = (chartAt (CoordinateSpace n) x).source ∩ t.baseSet := rfl
  have hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source :=
    (contMDiffOn_chart (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)).mono
      (by rw [hcsrc]; exact inter_subset_left)
  have hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)).mono
      (by intro y hy; exact hy.1)
  have hct : c.source ⊆ t.baseSet := by rw [hcsrc]; exact inter_subset_right
  have hxc : x ∈ c.source := by
    rw [hcsrc]; exact ⟨mem_chart_source _ x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hcα : ∀ y ∈ c.source, c y = extChartAt 𝓘(ℝ, CoordinateSpace n) x y := fun y _ => rfl
  have hkey : ∀ (u : (x : M) → V₁ x), LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) F₁ u →
      ∀ (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : F₁ →L[ℝ] ℝ),
      t.chartDistributionCLM c hc hct (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) φ v =
      ∫ y, φ y * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y)
        ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar := fun u hl φ v =>
    chartDistributionCLM_ofSection_apply_apply (I := 𝓘(ℝ, CoordinateSpace n)) (G := F₁) (u := u) (α := x) c hc hct hcα hl φ v
  have hsrc : ∀ y ∈ c.source, y ∈ FirstJetBundle.baseSet (H := CoordinateSpace n) F₁ V₁ x := by
    intro y hy
    have h := hct hy
    rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
    exact ⟨h.1, h.2⟩
  have hcont : ∀ {u : (x : M) → V₁ x}, u ∈ SmoothSec n F₁ V₁ →
      ContinuousOn (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x) c.target := by
    intro u hu z hz
    have hy := c.map_target hz
    have h1 := FirstJetBundle.contDiffAt_localRep 𝓘(ℝ, CoordinateSpace n) F₁
      (hu.contMDiffAt (x := c.symm z)) (hsrc _ hy)
    have h2 : extChartAt 𝓘(ℝ, CoordinateSpace n) x (c.symm z) = z := c.right_inv hz
    rw [h2] at h1
    exact h1.continuousAt.continuousWithinAt
  have heq : ∀ v : F₁ →L[ℝ] ℝ, ∀ y ∈ c.target,
      v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y) =
        v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u' x y) := by
    intro v
    have hc1 : ContinuousOn (fun y => v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y)) c.target :=
      v.continuous.comp_continuousOn (hcont hu)
    have hc2 : ContinuousOn (fun y => v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u' x y)) c.target :=
      v.continuous.comp_continuousOn (hcont hu')
    have hae := (c.open_target).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := (Module.finBasis ℝ (CoordinateSpace n)).addHaar)
      (f := fun y => v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y) -
        v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u' x y))
      ((hc1.sub hc2).locallyIntegrableOn c.open_target.measurableSet) (by
        intro g hg hgs hts
        let φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) := ⟨g, hg, hgs, hts⟩
        have h1 := hkey u hloc φ v
        have h2 := hkey u' hloc' φ v
        rw [h] at h1
        have h3 : ∫ y, g y * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x y)
            ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar =
            ∫ y, g y * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u' x y)
            ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar := h1.symm.trans h2
        have hint : ∀ F : CoordinateSpace n → ℝ, ContinuousOn F c.target →
            Integrable (fun y => g y * F y) (Module.finBasis ℝ (CoordinateSpace n)).addHaar := by
          intro F hF
          have hcn : ContinuousOn (fun y => g y * F y) (tsupport g) :=
            hg.continuous.continuousOn.mul (hF.mono hts)
          have h := hcn.integrableOn_compact (μ := (Module.finBasis ℝ (CoordinateSpace n)).addHaar) hgs
          exact (integrableOn_iff_integrable_of_support_subset
            ((Function.support_mul_subset_left _ _).trans (subset_tsupport g))).1 h
        simp only [smul_eq_mul, mul_sub]
        rw [integral_sub (hint _ hc1) (hint _ hc2), h3, sub_self])
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' c.open_target.measurableSet).2
      (hae.mono fun y hy hyU => sub_eq_zero.1 (hy hyU))) c.open_target hc1 hc2
  have hy0 : c x ∈ c.target := c.map_source hxc
  have hloc0 : FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u x (c x) =
      FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u' x (c x) :=
    SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun v => heq v _ hy0
  have hsymm : (chartAt (CoordinateSpace n) x).symm (c x) = x := c.left_inv hxc
  simp only [FirstJetBundle.localRep_apply, extChartAt, OpenPartialHomeomorph.extend,
    PartialEquiv.trans_symm_eq_symm_trans_symm] at hloc0
  simp at hloc0
  rw [hsymm] at hloc0
  have hb : x ∈ (trivializationAt F₁ V₁ x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have h1 := (trivializationAt F₁ V₁ x).apply_eq_prod_continuousLinearEquivAt ℝ x hb (u x)
  have h2 := (trivializationAt F₁ V₁ x).apply_eq_prod_continuousLinearEquivAt ℝ x hb (u' x)
  rw [h1, h2] at hloc0
  exact ((trivializationAt F₁ V₁ x).continuousLinearEquivAt ℝ x hb).injective hloc0
end SolvOpsAux
end Existence
end EinsteinSmallDiameter
