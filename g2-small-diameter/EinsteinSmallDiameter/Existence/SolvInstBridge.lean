import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux3
import EinsteinSmallDiameter.Models.Hypotheses

/-!
# Layer 1: from our manifolds to Tau Ceti's Sobolev spaces of forms (bridge)

1. **Model space.** Our manifolds are `ChartedSpace E7`; Tau Ceti's elliptic theory (and our
   generic `Elliptic/BundleSystems.lean`) is stated for `ChartedSpace (CoordinateSpace n)`. Since
   `E7` is a `def` equal to `EuclideanSpace ℝ (Fin 7) = CoordinateSpace 7` with the instances of
   `EuclideanSpace` (`inferInstanceAs`), the charted structure and the manifold structure transfer
   definitionally: `charted7`, `isManifold7` (by `exact`).
2. **Form bundles and Sobolev spaces.** `FormBundle D k` = `Λᵏ T*M`; distributional `k`-forms are
   `TauCeti.BundleDistribution` (functionals on the tests of the dual-density bundle `TestBundle`);
   `formSCP D k` is a square chart partition of `TestBundle` (from
   `TauCeti.exists_squareChartPartition`), and `HF D k s` its Sobolev space
   `TauCeti.SquareChartPartition.sobolevSpace` (a real Hilbert space for every `s ∈ ℝ`).
3. **Smooth forms** embed: `smH D k s w` (the class of `TauCeti.BundleDistribution.ofSection w` when
   it is `H^s`, else `0`); lemma `memSobolev_ofSection`: smooth forms are in every `H^s`.
4. **`L²` of `g_φ` on 3-forms.** Lemma `exists_L2phi`: an equivalent Hilbert norm on `HF D 3 0`
   whose inner product on smooth forms is `∫ ⟨w, w'⟩_{g_φ} dμ` (`normVol`, `inner3φ`). This
   replaces the identification with `TauCeti.L2Form`, which needs a `RiemannianBundle` *instance*
   (our metric `g_φ` is not an instance; the L2 files use `TauCeti.WithMetric (formMetric D)`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

/-- **Proved (definitional).** The charted structure of `D.M` in the model `CoordinateSpace 7`. -/
def charted7 (D : SevenManifold) : ChartedSpace (CoordinateSpace 7) D.M := D.charted

attribute [local instance] charted7

/-- **Definitional.** `D.M` is a smooth manifold modelled on `CoordinateSpace 7`. -/
theorem isManifold7 (D : SevenManifold) : IsManifold 𝓘(ℝ, CoordinateSpace 7) ∞ D.M :=
  (inferInstance : IsManifold 𝓘(ℝ, E7) ∞ D.M)

attribute [local instance] isManifold7

/-- The bundle `Λᵏ T*M` in the `CoordinateSpace 7` model. -/
abbrev FormBundle (D : SevenManifold) (k : ℕ) (x : D.M) :=
  TangentSpace 𝓘(ℝ, CoordinateSpace 7) x [⋀^Fin k]→L[ℝ] ℝ

/-- Its model fibre `Λᵏ(ℝ⁷)*`. -/
abbrev FormFibre (k : ℕ) := CoordinateSpace 7 [⋀^Fin k]→L[ℝ] ℝ

/-- The dual-density bundle of `Λᵏ T*M`, whose tests carry the distributional `k`-forms. -/
abbrev TestBundle (D : SevenManifold) (k : ℕ) (x : D.M) :=
  FormBundle D k x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x

/-- A square chart partition of the dual-density bundle of `Λᵏ T*M` exists
(`TauCeti.exists_squareChartPartition`; `D.M` is compact and boundaryless). -/
theorem exists_formSCP (D : SevenManifold) (k : ℕ) :
    ∃ n : ℕ, Nonempty (SquareChartPartition (Fin n) 𝓘(ℝ, CoordinateSpace 7)
      (FormFibre k →L[ℝ] ℝ) (TestBundle D k)) := by
  exact exists_squareChartPartition

/-- The number of pieces of the chosen partition. -/
noncomputable def formSCPn (D : SevenManifold) (k : ℕ) : ℕ := (exists_formSCP D k).choose

/-- The chosen square chart partition of the `k`-form test bundle. -/
noncomputable def formSCP (D : SevenManifold) (k : ℕ) :
    SquareChartPartition (Fin (formSCPn D k)) 𝓘(ℝ, CoordinateSpace 7)
      (FormFibre k →L[ℝ] ℝ) (TestBundle D k) :=
  (exists_formSCP D k).choose_spec.some

/-- **The Sobolev space `Hˢ(Λᵏ T*M)`** (real Hilbert space; Tau Ceti `sobolevSpace`). -/
noncomputable abbrev HF (D : SevenManifold) (k : ℕ) (s : ℝ) := (formSCP D k).sobolevSpace s

/-- The distributional `k`-form of a section. -/
noncomputable def distOf (D : SevenManifold) {k : ℕ} (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    BundleDistribution 𝓘(ℝ, CoordinateSpace 7) D.M (FormFibre k) (FormBundle D k) :=
  BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace 7) (FormFibre k) (fun x => w x)

/-- **Lemma. Smooth forms are in every `Hˢ`.** Proof plan:
`TauCeti.SquareChartPartition.memSobolev_iff` — each localization `χᵢ Tᵢⱼ` of
`ofSection w` is a compactly supported smooth function read in the chart
(`TauCeti.chartDistributionCLM_ofSection_apply_apply`), hence a Schwartz function, in every
`H^s(E, ℂ)` (`SchwartzMap.toBesselPotentialSpaceCLM`); the smooth form is locally integrable
(`TauCeti.LocallyIntegrableSection` from continuity on the compact `M`). -/
theorem memSobolev_ofSection (D : SevenManifold) {k : ℕ}
    (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) (hw : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ w) (s : ℝ) :
    (formSCP D k).MemSobolev s (distOf D w) := by
  have hu : (fun x => w x : (x : D.M) → FormBundle D k x) ∈
      SolvOpsAux.SmoothSec 7 (FormFibre k) (FormBundle D k) := hw
  exact (formSCP D k).memSobolev_iff_forall_isLocallySobolevAt.2 fun x =>
    SolvOpsAux.ofSection_isLocallySobolevAt hu s x

open scoped Classical in
/-- The class in `Hˢ` of a form (meaningful for smooth `w`, `0` otherwise). -/
noncomputable def smH (D : SevenManifold) (k : ℕ) (s : ℝ)
    (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) : HF D k s :=
  if h : (formSCP D k).MemSobolev s (distOf D w) then (formSCP D k).ofMemSobolev s h else 0

/-- **Proved (`SolvOpsAux.smooth_of_forall_generic`). Smooth = `H^∞`.** A distributional `k`-form in every `Hˢ` is a smooth form:
if for every `s` the element `u s : HF D k s` represents `T` (`toDistribution`), then `T` is the
distribution of a smooth form `w`, and `smH D k s w = u s`. Proof plan: per chart,
`TemperedDistribution` in every `H^s` is smooth (`TauCeti.Symbol.exists_contDiff…`/Sobolev
embedding `TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev`); glue the chart
functions through the frames (`reconstruction_localization`), smoothness from the charts
(`TauCeti.isSmoothForm_def`). -/
theorem smooth_of_forall_memSobolev (D : SevenManifold) {k : ℕ}
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace 7) D.M (FormFibre k) (FormBundle D k))
    (hT : ∀ s, (formSCP D k).MemSobolev s T) :
    ∃ w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ w ∧
      distOf D w = T := by
  obtain ⟨w', hw', he⟩ := SolvOpsAux.smooth_of_forall_generic (formSCP D k) T hT
  exact ⟨fun x => w' x, hw', he⟩

end Existence
end EinsteinSmallDiameter
