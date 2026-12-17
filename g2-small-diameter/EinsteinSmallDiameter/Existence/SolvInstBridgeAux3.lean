import EinsteinSmallDiameter.Existence.SolvInstBridgeAux
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Smoothness

/-!
# Bridge, layer 3: smooth sections as reconstructions; density of smooth classes in `Hˢ`

Generic (any smooth bundle over a compact manifold modelled on `ℝⁿ`; names in `SolvOpsAux`).

* `chartSec`, `chartSec_smooth`, `ofSection_chartSec`: the smooth section `p ↦ χ(p) • t⁻¹(u(c p))`
  supported in a preferred chart, and its distribution paired with a test, computed through
  `integralDensity_chartTestCLM` (Tau Ceti).
* `exists_smooth_reconstruction`: for a square chart partition `A` whose charts and frames are the
  preferred ones, the reconstruction of every tuple of Schwartz functions is `ofSection` of a smooth
  section (Tau Ceti says "identifying these reconstructions with smooth sections is not done").
* `exists_prefSCP`: such a partition exists (Tau Ceti's existence proof with `baseSetChart`).
* `smooth_dense`: classes of smooth sections are dense in `Hˢ` of every square chart partition
  (transfer by `sobolevSpaceCongr`).
* `exists_localization_schwartz`, `smooth_of_forall_generic`: a distribution in every `Hˢ` is `ofSection`
  of a smooth section.
-/

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology SchwartzMap

set_option linter.unusedSectionVars false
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

/-- local smooth section from a smooth chart function, cut off. -/
noncomputable def chartSec (α : M) (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (u : CoordinateSpace n → F₁) :
    (x : M) → V₁ x :=
  fun p => χ p • (trivializationAt F₁ V₁ α).symm p (u (extChartAt 𝓘(ℝ, CoordinateSpace n) α p))

theorem chartSec_smooth (α : M) (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχs : tsupport χ ⊆ (chartAt (CoordinateSpace n) α).source ∩ (trivializationAt F₁ V₁ α).baseSet)
    (u : CoordinateSpace n → F₁) (hu : ContDiff ℝ ∞ u) :
    chartSec (V₁ := V₁) α χ u ∈ SmoothSec n F₁ V₁ := by
  rw [SmoothSec, Set.mem_ofPred_eq]
  intro p
  by_cases hp : p ∈ tsupport χ
  · have hb := (hχs hp).2
    have hs := (hχs hp).1
    rw [(trivializationAt F₁ V₁ α).contMDiffAt_section_iff hb]
    have h1 : ContMDiffAt 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞
        (extChartAt 𝓘(ℝ, CoordinateSpace n) α) p :=
      contMDiffAt_extChartAt' (by exact hs)
    have h2 := (χ.contMDiff.contMDiffAt (x := p)).smul (hu.contMDiff.contMDiffAt.comp p h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F₁ V₁ α).open_baseSet.mem_nhds hb] with q hq
    have e1 : χ q • (trivializationAt F₁ V₁ α).symm q (u (extChartAt 𝓘(ℝ, CoordinateSpace n) α q)) =
        (trivializationAt F₁ V₁ α).symm q (χ q • u (extChartAt 𝓘(ℝ, CoordinateSpace n) α q)) := by
      rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq, map_smul]
    simp only [chartSec, e1]
    rw [(trivializationAt F₁ V₁ α).apply_mk_symm hq]
    rfl
  · have hz : ∀ᶠ q in 𝓝 p, chartSec (V₁ := V₁) α χ u q = 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
      simp [chartSec, image_eq_zero_of_notMem_tsupport hq]
    have h0 := Bundle.contMDiff_zeroSection ℝ V₁ (F := F₁) (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) p
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hz] with q hq
    simp [hq, Bundle.zeroSection]


local notation "𝒯" => trivializationAt (F₁ →L[ℝ] ℝ)
  (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

theorem chartTestCLM_chartLocalizationCLM (α : M) (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
    (hct : c.source ⊆ (𝒯 α).baseSet)
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (L : TopologicalSpace.Compacts (CoordinateSpace n))
    (hL : (L : Set (CoordinateSpace n)) ⊆ c.target) (hχL : MapsTo c (tsupport χ) L)
    (hχs : tsupport χ ⊆ c.source) (ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₁ V₁) :
    (𝒯 α).chartTestCLM c hc hct (TestFunction.ofSupportedIn hL
      ((𝒯 α).chartLocalizationCLM c hcs hct χ L hL hχL ψ)) = smulLeftCLM χ ψ := by
  refine BundleTest.ext fun z ↦ ?_
  rw [Bundle.Trivialization.coe_chartTestCLM, Bundle.Trivialization.chartLocalizationCLM_apply,
    Bundle.Trivialization.chartTestSection_chartLocalization _ _ _ _ _ _ _ _ hc hχs,
    ContMDiffSection.smul_apply, smulLeftCLM_apply]


theorem ofSection_chartSec (α : M) (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
    (hct : c.source ⊆ (𝒯 α).baseSet) (hcα : ∀ x ∈ c.source, c x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (L : TopologicalSpace.Compacts (CoordinateSpace n))
    (hL : (L : Set (CoordinateSpace n)) ⊆ c.target) (hχL : MapsTo c (tsupport χ) L)
    (hχs : tsupport χ ⊆ c.source) (u : CoordinateSpace n → F₁) (hu : ContDiff ℝ ∞ u)
    (ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₁ V₁) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ (chartSec (V₁ := V₁) α χ u) ψ =
      ∫ y, ((𝒯 α).chartLocalizationCLM c hcs hct χ L hL hχL ψ y) (u y)
        ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar := by
  have hsrc : ∀ y ∈ c.source, y ∈ (chartAt (CoordinateSpace n) α).source ∩
      (trivializationAt F₁ V₁ α).baseSet := by
    intro y hy
    have h := hct hy
    rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
    exact ⟨h.2, h.1⟩
  have hw := chartSec_smooth (V₁ := V₁) α χ (hχs.trans hsrc) u hu
  have hloc := SmoothSec.locallyIntegrable hw
  rw [BundleDistribution.ofSection_apply hloc]
  let wt : (x : M) → V₁ x := fun p =>
    (trivializationAt F₁ V₁ α).symm p (u (extChartAt 𝓘(ℝ, CoordinateSpace n) α p))
  have hfun : ∀ p, ψ p (chartSec (V₁ := V₁) α χ u p) = (smulLeftCLM χ ψ) p (wt p) := by
    intro p
    simp only [chartSec, smulLeftCLM_apply, map_smul, wt]
    rfl
  have hfun' : (fun p => ψ p (chartSec (V₁ := V₁) α χ u p)) = fun p => (smulLeftCLM χ ψ) p (wt p) :=
    funext hfun
  have htest := chartTestCLM_chartLocalizationCLM (V₁ := V₁) α c hc hcs hct χ L hL hχL hχs ψ
  have hsymm : ∀ y ∈ c.target, c.symm y = (extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm y := by
    intro y hy
    have hx := c.map_target hy
    have hxs : c.symm y ∈ (extChartAt 𝓘(ℝ, CoordinateSpace n) α).source := by
      rw [extChartAt_source]
      exact (hsrc _ hx).1
    rw [← c.right_inv hy, c.left_inv hx, hcα _ hx, (extChartAt 𝓘(ℝ, CoordinateSpace n) α).left_inv hxs]
  have hrep : ∀ y ∈ c.target, FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ wt α y = u y := by
    intro y hy
    have hx := c.map_target hy
    have hxe : (extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm y = c.symm y := (hsymm y hy).symm
    have hyt : y ∈ (extChartAt 𝓘(ℝ, CoordinateSpace n) α).target := by
      rw [← c.right_inv hy, hcα _ hx]
      exact (extChartAt 𝓘(ℝ, CoordinateSpace n) α).map_source (by rw [extChartAt_source]; exact (hsrc _ hx).1)
    rw [FirstJetBundle.localRep_apply, hxe]
    simp only [wt]
    rw [← hxe, (extChartAt 𝓘(ℝ, CoordinateSpace n) α).right_inv hyt, hxe]
    rw [(trivializationAt F₁ V₁ α).apply_mk_symm (hsrc _ hx).2]
  have hint : LocallyIntegrableOn (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ wt α) c.target
      (Module.finBasis ℝ (CoordinateSpace n)).addHaar := by
    refine (hu.continuous.continuousOn.congr fun y hy => hrep y hy).locallyIntegrableOn
      c.open_target.measurableSet
  rw [hfun', ← htest, integralDensity_chartTestCLM c hc hct hcα hint,
    TestFunction.integralAgainstBilinCLM_eq_integral hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.id_apply, TestFunction.coe_ofSupportedIn]
  by_cases hy : y ∈ c.target
  · rw [hrep y hy]
  · have h0 : ((𝒯 α).chartLocalizationCLM c hcs hct χ L hL hχL ψ) y = 0 := by
      rw [Bundle.Trivialization.chartLocalizationCLM_apply,
        Bundle.Trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ _ hy]
    rw [h0]
    simp


theorem exists_dual_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℝ (G →L[ℝ] ℝ)) :
    ∃ e : ι → G, ∀ l j, b l (e j) = if l = j then 1 else 0 := by
  let B : Module.Basis ι ℝ (Module.Dual ℝ G) := b.map (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := G) (F' := ℝ)).symm
  refine ⟨fun j => (Module.evalEquiv ℝ G).symm (B.dualBasis j), fun l j => ?_⟩
  have h1 : b l (((Module.evalEquiv ℝ G).symm (B.dualBasis j))) = B l (((Module.evalEquiv ℝ G).symm (B.dualBasis j))) := rfl
  rw [h1, Module.apply_evalEquiv_symm_apply]
  simp [Finsupp.single_apply]

theorem source_sub_of_sub_baseSet (α : M) (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (hct : c.source ⊆ (𝒯 α).baseSet) : c.source ⊆ (chartAt (CoordinateSpace n) α).source ∩
      (trivializationAt F₁ V₁ α).baseSet := by
  intro y hy
  have h := hct hy
  rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
    Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
  exact ⟨h.2, h.1⟩

theorem ofSection_chartSec' (t : Trivialization (F₁ →L[ℝ] ℝ)
      (π (F₁ →L[ℝ] ℝ) (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)))
    [MemTrivializationAtlas t] (α : M) (ht : t = 𝒯 α)
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) (hcα : ∀ x ∈ c.source, c x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (L : TopologicalSpace.Compacts (CoordinateSpace n))
    (hL : (L : Set (CoordinateSpace n)) ⊆ c.target) (hχL : MapsTo c (tsupport χ) L)
    (hχs : tsupport χ ⊆ c.source) (u : CoordinateSpace n → F₁) (hu : ContDiff ℝ ∞ u)
    (ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₁ V₁) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ (chartSec (V₁ := V₁) α χ u) ψ =
      ∫ y, (t.chartLocalizationCLM c hcs hct χ L hL hχL ψ y) (u y)
        ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar := by
  subst ht
  exact ofSection_chartSec α c hc hcs hct hcα χ L hL hχL hχs u hu ψ

theorem exists_smooth_reconstruction_single {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hA : ∀ i, ∃ α : M, (A.chartData i).trivialization = 𝒯 α ∧
      ∀ x ∈ (A.chartData i).chart.source, (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (i : Fin m) (j : Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ))) (f : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ w ∈ SmoothSec n F₁ V₁, A.reconstruction (Pi.single (i, j) (f : 𝓢'(CoordinateSpace n, ℂ))) =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w := by
  obtain ⟨α, ht, hcα⟩ := hA i
  letI := (A.chartData i).memTrivializationAtlas
  obtain ⟨e, he⟩ := exists_dual_vec (Module.finBasis ℝ (F₁ →L[ℝ] ℝ))
  set k : NNReal := Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
        (volume : Measure (CoordinateSpace n)) with hk
  have hkpos : (0 : ℝ) < k := by
    have := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Module.finBasis ℝ (CoordinateSpace n)).addHaar (volume : Measure (CoordinateSpace n))
    exact_mod_cast this
  have hν : (Module.finBasis ℝ (CoordinateSpace n)).addHaar = k • (volume : Measure (CoordinateSpace n)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hct : (A.chartData i).chart.source ⊆ (𝒯 α).baseSet := by
    rw [← ht]; exact (A.chartData i).source_subset
  have hsrc := source_sub_of_sub_baseSet (V₁ := V₁) α _ hct
  let u : CoordinateSpace n → F₁ := fun y => (((f y).re / (k : ℝ)) • e j)
  have hu : ContDiff ℝ ∞ u := by
    have h1 : ContDiff ℝ ∞ fun y => (f y).re := Complex.reCLM.contDiff.comp (f.smooth ⊤)
    exact (h1.div_const _).smul contDiff_const
  refine ⟨chartSec α (A.cutoff i) u, chartSec_smooth α _ ((A.tsupport_cutoff_subset i).trans hsrc) u hu, ?_⟩
  ext ψ
  rw [SquareChartPartition.reconstruction_single_apply,
    ofSection_chartSec' (A.chartData i).trivialization α ht (A.chartData i).chart
      (A.chartData i).contMDiffOn_chart (A.contMDiffOn_chart_symm i) (A.chartData i).source_subset hcα
      (A.cutoff i) (A.chartSupport i) (A.chartSupport_subset_target i) (A.mapsTo_chartSupport i)
      (A.tsupport_cutoff_subset i) u hu ψ]
  set T := A.testLocalization i j ψ with hTdef
  let r : CoordinateSpace n → ℝ := fun y => (T y).re
  have hTr : ∀ y, T y = ((r y : ℝ) : ℂ) := by
    intro y
    by_cases hy : y ∈ (A.chartData i).chart.target
    · rw [hTdef, A.testLocalization_apply_of_mem _ _ _ hy]
      simp [r, hTdef, A.testLocalization_apply_of_mem _ _ _ hy]
    · have := A.testLocalization_apply_of_notMem i j ψ hy
      simp [r, hTdef, this]
  have hpoint : ∀ y, ((((A.chartData i).trivialization.chartLocalizationCLM (A.chartData i).chart
      (A.contMDiffOn_chart_symm i) (A.chartData i).source_subset (A.cutoff i) (A.chartSupport i)
      (A.chartSupport_subset_target i) (A.mapsTo_chartSupport i)) ψ) y) (u y) =
        ((f y).re / (k : ℝ)) * r y := by
    intro y
    have hτ : ∀ τ : F₁ →L[ℝ] ℝ, τ (e j) = (Module.finBasis ℝ (F₁ →L[ℝ] ℝ)).repr τ j := by
      intro τ
      calc τ (e j) = (∑ l, (Module.finBasis ℝ (F₁ →L[ℝ] ℝ)).repr τ l •
            Module.finBasis ℝ (F₁ →L[ℝ] ℝ) l) (e j) := by rw [Module.Basis.sum_repr]
        _ = ∑ l, (Module.finBasis ℝ (F₁ →L[ℝ] ℝ)).repr τ l *
            Module.finBasis ℝ (F₁ →L[ℝ] ℝ) l (e j) := by
          rw [ContinuousLinearMap.sum_apply]; simp only [_root_.smul_apply, smul_eq_mul]
        _ = _ := by simp [he]
    by_cases hy : y ∈ (A.chartData i).chart.target
    · rw [Bundle.Trivialization.chartLocalizationCLM_apply,
        Bundle.Trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ _ hy]
      have h2 := A.testLocalization_apply_of_mem i j ψ hy
      have h3 : r y = A.cutoff i ((A.chartData i).chart.symm y) *
          (Module.finBasis ℝ (F₁ →L[ℝ] ℝ)).repr ((A.chartData i).trivialization
            ⟨(A.chartData i).chart.symm y, ψ ((A.chartData i).chart.symm y)⟩).2 j := by
        simp only [r, hTdef, h2]
        simp
      rw [h3]
      simp only [u, map_smul, hτ, smul_eq_mul]
      simp only [Finsupp.smul_apply, smul_eq_mul]
    · have h0 : ((A.chartData i).trivialization.chartLocalizationCLM (A.chartData i).chart
          (A.contMDiffOn_chart_symm i) (A.chartData i).source_subset (A.cutoff i) (A.chartSupport i)
          (A.chartSupport_subset_target i) (A.mapsTo_chartSupport i)) ψ y = 0 := by
        rw [Bundle.Trivialization.chartLocalizationCLM_apply,
          Bundle.Trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ _ hy]
      have h3 : r y = 0 := by
        simp only [r, hTdef, A.testLocalization_apply_of_notMem i j ψ hy]
        simp
      rw [h0, h3]
      simp
  have hint : Integrable (fun y => T y • f y) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) T f).integrable
  have hre : (((SchwartzMap.toTemperedDistributionCLM (CoordinateSpace n) ℂ volume) f) T).re =
      ∫ y, (f y).re * r y := by
    have hre0 := integral_re hint
    simp only [RCLike.re_to_complex] at hre0
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume f T, ← hre0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [hTr y, mul_comm]
  rw [hre]
  simp_rw [hpoint]
  rw [hν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  field_simp

theorem exists_smooth_sum {ι : Type*} (w : ι → (x : M) → V₁ x) (hw : ∀ k, w k ∈ SmoothSec n F₁ V₁)
    (s : Finset ι) : ∃ v ∈ SmoothSec n F₁ V₁, BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ v =
      ∑ k ∈ s, BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, by simp [BundleDistribution.ofSection_zero]⟩
    have h0 := Bundle.contMDiff_zeroSection ℝ V₁ (F := F₁) (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    exact h0
  | insert a s ha ih =>
    obtain ⟨v, hv, hve⟩ := ih
    refine ⟨fun x => w a x + v x, ContMDiff.add_section (hw a) hv, ?_⟩
    rw [Finset.sum_insert ha, ← hve]
    exact BundleDistribution.ofSection_add (SmoothSec.locallyIntegrable (hw a))
      (SmoothSec.locallyIntegrable hv)

theorem exists_smooth_reconstruction {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hA : ∀ i, ∃ α : M, (A.chartData i).trivialization = 𝒯 α ∧
      ∀ x ∈ (A.chartData i).chart.source, (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    (f : Fin m × Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ)) → 𝓢(CoordinateSpace n, ℂ)) :
    ∃ w ∈ SmoothSec n F₁ V₁, A.reconstruction (fun k => (f k : 𝓢'(CoordinateSpace n, ℂ))) =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w := by
  classical
  choose w hw hwe using fun k : Fin m × Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ)) =>
    exists_smooth_reconstruction_single A hA k.1 k.2 (f k)
  obtain ⟨v, hv, hve⟩ := exists_smooth_sum w hw Finset.univ
  refine ⟨v, hv, ?_⟩
  rw [hve]
  have : (fun k => (f k : 𝓢'(CoordinateSpace n, ℂ))) =
      ∑ k, Pi.single k (f k : 𝓢'(CoordinateSpace n, ℂ)) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun k _ => hwe k

theorem exists_prefSCP [CompactSpace M] :
    ∃ m : ℕ, ∃ A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x),
      ∀ i, ∃ α : M, (A.chartData i).trivialization = 𝒯 α ∧
        ∀ x ∈ (A.chartData i).chart.source, (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x := by
  have : LocallyCompactSpace (CoordinateSpace n) := inferInstance
  let W : M → Type _ := fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x
  let c : M → OpenPartialHomeomorph M (CoordinateSpace n) :=
    fun x => baseSetChart (F₁ →L[ℝ] ℝ) 𝓘(ℝ, CoordinateSpace n) W x
  obtain ⟨B, hB⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := CoordinateSpace n)
    (F := F₁ →L[ℝ] ℝ) (V := W) (fun x ↦ (c x).source) (fun x ↦ (c x).open_source)
    (fun x => mem_baseSetChart_source _ x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n) isClosed_univ B.dom
    B.isOpen_dom fun y _ ↦ B.iUnion_dom.symm ▸ mem_univ y
  refine ⟨B.n, ⟨{
    chartData := fun i ↦
      { trivialization := trivializationAt (F₁ →L[ℝ] ℝ) W (B.center i)
        chart := c (B.center i)
        contMDiffOn_chart := contMDiffOn_baseSetChart W _
        source_subset := baseSetChart_source_subset W _ }
    contMDiffOn_chart_symm := fun i ↦ contMDiffOn_baseSetChart_symm W _
    cutoff := ρ.sqrtNormalized
    isCompact_tsupport_cutoff := fun i ↦ (B.isCompact_closure_dom i).of_isClosed_subset
      (isClosed_tsupport _) ((hρ.tsupport_sqrtNormalized_subset i).trans subset_closure)
    tsupport_cutoff_subset := fun i ↦
      (hρ.tsupport_sqrtNormalized_subset i).trans (subset_closure.trans (hB i))
    sum_sq_cutoff := fun y ↦ by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_sq_sqrtNormalized_eq_one (mem_univ y) }, ?_⟩⟩
  intro i
  exact ⟨B.center i, rfl, fun x _ => by simp [c, coe_baseSetChart]⟩

theorem smooth_dense [CompactSpace M] {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)
    (u : A.sobolevSpace s) :
    u ∈ closure {x | ∃ w ∈ SmoothSec n F₁ V₁,
      ∃ h : A.MemSobolev s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w),
        A.ofMemSobolev s h = x} := by
  obtain ⟨m', A', hA'⟩ := exists_prefSCP (n := n) (F₁ := F₁) (V₁ := V₁) (M := M)
  let e := A'.sobolevSpaceCongr A s
  have hdense := A'.denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM s
  have hdense' : DenseRange (e ∘ fun f : Fin m' × Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ)) → 𝓢(CoordinateSpace n, ℂ) ↦
      A'.sobolevReconstruction s
        (WithLp.toLp 2 fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (f k))) :=
    e.surjective.denseRange.comp hdense e.continuous
  have hsub : Set.range (e ∘ fun f : Fin m' × Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ)) → 𝓢(CoordinateSpace n, ℂ) ↦
      A'.sobolevReconstruction s
        (WithLp.toLp 2 fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (f k))) ⊆
      {x | ∃ w ∈ SmoothSec n F₁ V₁,
      ∃ h : A.MemSobolev s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w),
        A.ofMemSobolev s h = x} := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨w, hw, hwe⟩ := exists_smooth_reconstruction A' hA' f
    have hm' := A'.memSobolev_reconstruction_schwartzMap s f
    have hm : A.MemSobolev s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w) := by
      rw [← hwe]; exact (A'.memSobolev_iff_memSobolev A).1 hm'
    refine ⟨w, hw, hm, ?_⟩
    apply A.toDistribution_injective s
    rw [A.toDistribution_ofMemSobolev s hm]
    simp only [Function.comp_apply]
    rw [A'.sobolevReconstruction_toBesselPotentialSpaceCLM, SquareChartPartition.toDistribution_sobolevSpaceCongr_apply,
      A'.toDistribution_ofMemSobolev s hm', hwe]
  exact closure_mono hsub (hdense'.closure_range ▸ Set.mem_univ u)

/-- **Localizations of a `C^∞` distribution are Schwartz.** If `T` is `Hˢ` for every `s` with respect to
a square chart partition `A`, then each localization `χᵢ Tᵢⱼ` is (the tempered distribution of) a compactly
supported smooth function: Tau Ceti's `exists_contDiff_cutoffTempered_eq_integral` gives a smooth
representative, which vanishes off `chartSupport i` by the fundamental lemma. -/
theorem exists_localization_schwartz {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁) (hT : ∀ s, A.MemSobolev s T)
    (i : Fin m) (j : Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ))) :
    ∃ f : 𝓢(CoordinateSpace n, ℂ), A.localization i j T = (f : 𝓢'(CoordinateSpace n, ℂ)) := by
  letI := (A.chartData i).memTrivializationAtlas
  have hloc : ∀ s, ∀ x ∈ tsupport (A.chartCutoff i),
      ((A.chartData i).trivialization.chartComponent (A.chartData i).chart
        (A.chartData i).contMDiffOn_chart (A.chartData i).source_subset T
        (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)).IsLocallySobolevAt s x := by
    intro s x hx
    have hxt : x ∈ (A.chartData i).chart.target :=
      A.chartSupport_subset_target i (A.tsupport_chartCutoff_subset i hx)
    have hp := (A.memSobolev_iff_forall_isLocallySobolevAt.1 (hT s)) ((A.chartData i).chart.symm x)
    have := (BundleTest.isLocallyAt_iff (Distribution.isInvariantLocalRegularity_isLocallySobolevAt s) T
      (A.chartData i).contMDiffOn_chart (A.contMDiffOn_chart_symm i) (A.chartData i).source_subset
      ((A.chartData i).chart.map_target hxt)).1 (BundleTest.isLocallySobolevAt_def.1 hp)
    have h2 := this (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
    rwa [(A.chartData i).chart.right_inv hxt] at h2
  obtain ⟨g, hg, hgT⟩ := Distribution.exists_contDiff_cutoffTempered_eq_integral hloc
  have hloc_eq : A.localization i j T = ((A.chartData i).trivialization.chartComponent
      (A.chartData i).chart (A.chartData i).contMDiffOn_chart (A.chartData i).source_subset T
      (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)).cutoffTempered (A.chartCutoff i) := A.localization_apply i j T
  have hzero : ∀ y ∈ (A.chartSupport i : Set (CoordinateSpace n))ᶜ, g y = 0 := by
    have hae := (A.chartSupport i).isCompact.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := (volume : Measure (CoordinateSpace n))) (f := g)
      (hg.continuous.continuousOn.locallyIntegrableOn (A.chartSupport i).isCompact.isClosed.isOpen_compl.measurableSet)
      (by
        intro u hu hus hts
        let ψ : 𝓢(CoordinateSpace n, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (u x : ℂ))
          (hus.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hu)
        have hψ : ∀ x, ψ x = u x := fun x => HasCompactSupport.toSchwartzMap_toFun _ _ x
        have h1 := hgT ψ
        have h0 : ((A.chartData i).trivialization.chartComponent
            (A.chartData i).chart (A.chartData i).contMDiffOn_chart (A.chartData i).source_subset T
            (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)).cutoffTempered (A.chartCutoff i) ψ = 0 := by
          rw [Distribution.cutoffTempered_apply _ _ (χ := 0) (fun x => ?_)]
          · simp
          · by_cases hx : x ∈ tsupport (A.chartCutoff i)
            · have : u x = 0 := image_eq_zero_of_notMem_tsupport fun h => hts h
                (A.tsupport_chartCutoff_subset i hx)
              simp [hψ, this]
            · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [h0] at h1
        have h2 : ∫ x, ψ x • g x = ∫ x, u x • g x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp [hψ, Complex.real_smul]
        rw [← h2]; exact h1.symm)
    intro y hy
    have hU := (A.chartSupport i).isCompact.isClosed.isOpen_compl
    exact Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℂ))
      ((ae_restrict_iff' hU.measurableSet).2 (hae.mono fun z hz hzU => hz hzU)) hU
      hg.continuous.continuousOn continuousOn_const hy
  have hcs : HasCompactSupport g :=
    HasCompactSupport.intro (A.chartSupport i).isCompact fun y hy => hzero y hy
  refine ⟨HasCompactSupport.toSchwartzMap hcs hg, ?_⟩
  ext ψ
  rw [hloc_eq, hgT ψ, SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [HasCompactSupport.toSchwartzMap_toFun]

/-- **`H^∞` implies smooth.** A distributional section lying in `Hˢ` for every `s` is the distribution
of a smooth section: `T = reconstruction (localization T)` for a partition with preferred charts
(`exists_prefSCP`), the localizations are Schwartz, and reconstructions of Schwartz tuples are smooth
sections (`exists_smooth_reconstruction`). -/
theorem smooth_of_forall_generic [CompactSpace M] {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁) (hT : ∀ s, A.MemSobolev s T) :
    ∃ w ∈ SmoothSec n F₁ V₁, BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w = T := by
  obtain ⟨m', A', hA'⟩ := exists_prefSCP (n := n) (F₁ := F₁) (V₁ := V₁) (M := M)
  have hT' : ∀ s, A'.MemSobolev s T := fun s => (A.memSobolev_iff_memSobolev A').1 (hT s)
  choose f hf using fun (i : Fin m') (j : Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ))) =>
    exists_localization_schwartz A' T hT' i j
  obtain ⟨w, hw, hwe⟩ := exists_smooth_reconstruction A' hA' (fun k => f k.1 k.2)
  refine ⟨w, hw, ?_⟩
  rw [← hwe, ← A'.reconstruction_localization T]
  congr 1
  funext k
  exact (hf k.1 k.2).symm

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
