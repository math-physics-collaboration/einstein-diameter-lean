import EinsteinSmallDiameter.Existence.SolvInstBridgeAux3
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

local notation "𝒯" => trivializationAt (F₁ →L[ℝ] ℝ)
  (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

/-- The Haar scalar factor between the basis Haar measure and Lebesgue measure. -/
noncomputable def kfac (n : ℕ) : ℝ :=
  ((Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
    (volume : Measure (CoordinateSpace n)) : NNReal) : ℝ)

/-- The chart component of `ofSection u` is `ofFun` of the scaled reading. -/
theorem chartComponent_ofSection_eq (t : Trivialization (F₁ →L[ℝ] ℝ)
      (π (F₁ →L[ℝ] ℝ) (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)))
    [MemTrivializationAtlas t] (α : M) (ht : t = 𝒯 α)
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hct : c.source ⊆ t.baseSet) (hcα : ∀ x ∈ c.source, c x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) (v : F₁ →L[ℝ] ℝ) :
    t.chartComponent c hc hct (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) v =
      Distribution.ofFun ⟨c.target, c.open_target⟩
        (fun y => (((kfac n) * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ))
        volume ⊤ := by
  subst ht
  have hloc := SmoothSec.locallyIntegrable hu
  have hkey : ∀ (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : F₁ →L[ℝ] ℝ),
      (𝒯 α).chartDistributionCLM c hc hct (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) φ v =
      ∫ y, φ y * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y)
        ∂(Module.finBasis ℝ (CoordinateSpace n)).addHaar :=
    chartDistributionCLM_ofSection_apply_apply (I := 𝓘(ℝ, CoordinateSpace n)) (G := F₁) (u := u) (α := α) c hc hct hcα hloc
  have hsrc : ∀ y ∈ c.source, y ∈ FirstJetBundle.baseSet (H := CoordinateSpace n) F₁ V₁ α := by
    intro y hy
    have h := hct hy
    rw [hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
    exact ⟨h.1, h.2⟩
  have hsm : ContDiffOn ℝ ∞ (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α) c.target := by
    intro z hz
    have hy := c.map_target hz
    have h1 := FirstJetBundle.contDiffAt_localRep 𝓘(ℝ, CoordinateSpace n) F₁
      (hu.contMDiffAt (x := c.symm z)) (hsrc _ hy)
    have h2 : extChartAt 𝓘(ℝ, CoordinateSpace n) α (c.symm z) = z := by
      rw [← hcα _ hy]; exact c.right_inv hz
    rw [h2] at h1
    exact h1.contDiffWithinAt
  have hν : (Module.finBasis ℝ (CoordinateSpace n)).addHaar =
      (Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
        (volume : Measure (CoordinateSpace n))) • (volume : Measure (CoordinateSpace n)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set k : NNReal := Measure.addHaarScalarFactor (Module.finBasis ℝ (CoordinateSpace n)).addHaar
        (volume : Measure (CoordinateSpace n))
  let g : CoordinateSpace n → ℂ := fun y => (((kfac n) * v (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ)
  have hg : ContDiffOn ℝ ∞ g c.target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_const.mul v.contDiff).comp_contDiffOn hsm)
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
  simp only [kfac]
  ring


/-- **Explicit localizations of a smooth section.** In a partition with preferred charts, the
`(i,j)` localization of `ofSection u` is the Schwartz function
`y ↦ χᵢ(cᵢ⁻¹ y) · kfac · b_j(localRep u α y)` (zero off the chart target). -/
theorem localization_ofSection_explicit {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {α : M} (i : Fin m) (ht : (A.chartData i).trivialization = 𝒯 α)
    (hcα : ∀ x ∈ (A.chartData i).chart.source, (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁)
    (j : Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ))) :
    ∃ (F : 𝓢(CoordinateSpace n, ℂ)),
      A.localization i j (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u) =
        (F : 𝓢'(CoordinateSpace n, ℂ)) ∧
      ∀ y, F y = (A.chartCutoff i y) *
        (((kfac n) * (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
          (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ) := by
  let _ := (A.chartData i).memTrivializationAtlas
  set g : CoordinateSpace n → ℂ := fun y => (((kfac n) * (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
          (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ) with hgdef
  have hcomp := chartComponent_ofSection_eq (A.chartData i).trivialization α ht
    (A.chartData i).chart (A.chartData i).contMDiffOn_chart (A.chartData i).source_subset hcα hu
    (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
  have hsrc : ∀ y ∈ (A.chartData i).chart.source, y ∈ FirstJetBundle.baseSet (H := CoordinateSpace n) F₁ V₁ α := by
    intro y hy
    have h := (A.chartData i).source_subset hy
    rw [ht, hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
      Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet] at h
    exact ⟨h.1, h.2⟩
  have hg : ContDiffOn ℝ ∞ g (A.chartData i).chart.target := by
    have hsm : ContDiffOn ℝ ∞ (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α)
        (A.chartData i).chart.target := by
      intro z hz
      have hy := (A.chartData i).chart.map_target hz
      have h1 := FirstJetBundle.contDiffAt_localRep 𝓘(ℝ, CoordinateSpace n) F₁
        (hu.contMDiffAt (x := (A.chartData i).chart.symm z)) (hsrc _ hy)
      have h2 : extChartAt 𝓘(ℝ, CoordinateSpace n) α ((A.chartData i).chart.symm z) = z := by
        rw [← hcα _ hy]; exact (A.chartData i).chart.right_inv hz
      rw [h2] at h1
      exact h1.contDiffWithinAt
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_const.mul (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j).contDiff).comp_contDiffOn hsm)
  set G : CoordinateSpace n → ℂ := fun y => A.chartCutoff i y * g y with hGdef
  have hGzero : ∀ y ∉ (A.chartSupport i : Set (CoordinateSpace n)), G y = 0 := by
    intro y hy
    have : A.chartCutoff i y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy (A.tsupport_chartCutoff_subset i h))
    simp [hGdef, this]
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ (A.chartData i).chart.target
    · exact ((A.chartCutoff i).contDiff.contDiffAt).mul
        ((hg.contDiffAt ((A.chartData i).chart.open_target.mem_nhds hy)))
    · have hz : ∀ᶠ z in 𝓝 y, G z = 0 := by
        filter_upwards [(A.chartSupport i).isCompact.isClosed.isOpen_compl.mem_nhds
          fun h => hy (A.chartSupport_subset_target i h)] with z hz
        exact hGzero z hz
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hz
  have hGc : HasCompactSupport G :=
    HasCompactSupport.intro (A.chartSupport i).isCompact fun y hy => hGzero y hy
  refine ⟨HasCompactSupport.toSchwartzMap hGc hGs, ?_, fun y => ?_⟩
  · ext ψ
    rw [A.localization_apply i j, hcomp, Distribution.cutoffTempered_def,
      Distribution.complexPairing_ofFun (hg.continuousOn.locallyIntegrableOn
        (A.chartData i).chart.open_target.measurableSet)]
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', HasCompactSupport.toSchwartzMap_toFun,
      hGdef, smul_eq_mul]
    ring
  · simp [HasCompactSupport.toSchwartzMap_toFun, hGdef, hgdef]


/-- **`H⁰` norm of a smooth section in a partition with preferred charts**:
`‖[u]‖² = ∑ᵢⱼ ∫ |χᵢ · kfac · b_j(localRep u αᵢ)|²` (Lebesgue measure on the chart coordinates). -/
theorem norm_ofMemSobolev_ofSection_sq {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : Fin m → M) (ht : ∀ i, (A.chartData i).trivialization = 𝒯 (α i))
    (hcα : ∀ i, ∀ x ∈ (A.chartData i).chart.source,
      (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) (α i) x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁)
    (hT : A.MemSobolev 0 (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u)) :
    ‖A.ofMemSobolev 0 hT‖ ^ 2 = ∑ i, ∑ j, ∫ y, ‖(A.chartCutoff i y) *
      (((kfac n) * (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
        (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u (α i) y) : ℝ) : ℂ)‖ ^ 2 := by
  rw [A.norm_ofMemSobolev_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨F, hF, hFy⟩ := localization_ofSection_explicit A i (ht i) (hcα i) hu j
  have h1 : (hT.localization i j).toBesselPotentialSpace =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 F := by
    refine TemperedDistribution.MemSobolev.toBesselPotentialSpace_eq_of_toDistr_eq _ ?_
    rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    exact hF
  rw [h1, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero_sq]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hFy])

/-- Each summand of the `H⁰` norm formula is integrable (the localization is a Schwartz function). -/
theorem integrable_localization_sq {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {α : M} (i : Fin m) (ht : (A.chartData i).trivialization = 𝒯 α)
    (hcα : ∀ x ∈ (A.chartData i).chart.source,
      (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁)
    (j : Fin (Module.finrank ℝ (F₁ →L[ℝ] ℝ))) :
    Integrable (fun y => ‖(A.chartCutoff i y) *
      (((kfac n) * (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
        (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ)‖ ^ 2) volume := by
  obtain ⟨F, -, hFy⟩ := localization_ofSection_explicit A i ht hcα hu j
  have hcont : Continuous fun y => ‖F y‖ ^ 2 := (F.continuous.norm).pow 2
  have hsupp : HasCompactSupport fun y => ‖F y‖ ^ 2 := by
    refine HasCompactSupport.intro (A.chartSupport i).isCompact fun y hy => ?_
    have : A.chartCutoff i y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy (A.tsupport_chartCutoff_subset i h))
    simp [hFy, this]
  have := hcont.integrable_of_hasCompactSupport hsupp (μ := volume)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [hFy]


theorem sq_norm_cutoff_mul (a r : ℝ) : ‖((a : ℝ) : ℂ) * ((r : ℝ) : ℂ)‖ ^ 2 = a ^ 2 * r ^ 2 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- `∑ⱼ (b_j ξ)²` for the fixed basis `b` of the dual of the fibre. -/
noncomputable def dualSq (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ξ : F) : ℝ :=
  ∑ j, ((Module.finBasis ℝ (F →L[ℝ] ℝ)) j ξ) ^ 2

/-- The integrand of the `H⁰` norm formula in the `i`-th chart (sum over the frame components). -/
noncomputable def sIntegrandG {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : M) (i : Fin m) (u : (x : M) → V₁ x) (y : CoordinateSpace n) : ℝ :=
  ∑ j, ‖(A.chartCutoff i y) *
    (((kfac n) * (Module.finBasis ℝ (F₁ →L[ℝ] ℝ) j)
      (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y) : ℝ) : ℂ)‖ ^ 2

theorem sIntegrandG_of_mem {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : M) (i : Fin m) (u : (x : M) → V₁ x) {y : CoordinateSpace n}
    (hy : y ∈ (A.chartData i).chart.target) :
    sIntegrandG A α i u y = (A.cutoff i ((A.chartData i).chart.symm y)) ^ 2 *
      ((kfac n) ^ 2 * dualSq F₁ (FirstJetBundle.localRep 𝓘(ℝ, CoordinateSpace n) F₁ u α y)) := by
  unfold sIntegrandG dualSq
  rw [A.chartCutoff_apply_of_mem hy, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq_norm_cutoff_mul]
  ring

theorem sIntegrandG_of_notMem {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : M) (i : Fin m) (u : (x : M) → V₁ x) {y : CoordinateSpace n}
    (hy : y ∉ (A.chartData i).chart.target) :
    sIntegrandG A α i u y = 0 := by
  unfold sIntegrandG
  simp [A.chartCutoff_apply_of_notMem hy]

theorem sIntegrandG_nonneg {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : M) (i : Fin m) (u : (x : M) → V₁ x) (y : CoordinateSpace n) :
    0 ≤ sIntegrandG A α i u y :=
  Finset.sum_nonneg fun j _ => sq_nonneg _

theorem integrable_sIntegrandG {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {α : M} (i : Fin m) (ht : (A.chartData i).trivialization = 𝒯 α)
    (hcα : ∀ x ∈ (A.chartData i).chart.source,
      (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) α x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) :
    Integrable (sIntegrandG A α i u) volume :=
  integrable_finsetSum _ fun j _ => integrable_localization_sq A i ht hcα hu j

/-- **`H⁰` norm of a smooth section**, as a sum over the charts of integrals of `sIntegrandG`. -/
theorem norm_ofMemSobolev_ofSection_sq' {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (α : Fin m → M) (ht : ∀ i, (A.chartData i).trivialization = 𝒯 (α i))
    (hcα : ∀ i, ∀ x ∈ (A.chartData i).chart.source,
      (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace n) (α i) x)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁)
    (hT : A.MemSobolev 0 (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ u)) :
    ‖A.ofMemSobolev 0 hT‖ ^ 2 = ∑ i, ∫ y, sIntegrandG A (α i) i u y ∂volume := by
  rw [norm_ofMemSobolev_ofSection_sq A α ht hcα hu hT]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sIntegrandG
  exact (integral_finsetSum _ fun j _ => integrable_localization_sq A i (ht i) (hcα i) hu j).symm

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
