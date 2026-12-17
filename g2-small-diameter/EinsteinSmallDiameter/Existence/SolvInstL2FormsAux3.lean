import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux2
import EinsteinSmallDiameter.Existence.SolvInstSpaces
import EinsteinSmallDiameter.Existence.BlowupKernel
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle TauCeti MeasureTheory Filter
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace L2FormsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem reading_eq (D : SevenManifold) (k : ℕ) (α x : D.M) (η : FormBundle D k x) :
    (trivializationAt (FormFibre k) (FormBundle D k) α ⟨x, η⟩).2 =
      pullAlt (((trivializationAt E7 (TangentSpace 𝓘₇ : D.M → Type) α).symmL ℝ x)) η := by
  simp [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd, pullAlt]
  rfl

theorem reading_continuousAt {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k : ℕ} {w : TauCeti.RoughForm 𝓘₇ M ℝ k}
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (α x : M)
    (hx : x ∈ (trivializationAt (E7 [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘₇ y [⋀^Fin k]→L[ℝ] ℝ) α).baseSet) :
    ContinuousAt (fun y => (trivializationAt (E7 [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘₇ y [⋀^Fin k]→L[ℝ] ℝ) α ⟨y, w y⟩).2) x := by
  rw [TauCeti.isSmoothForm_def] at hw
  have h1 := hw x
  have := (Bundle.Trivialization.contMDiffAt_section_iff (IB := 𝓘₇) (n := ∞)
    (trivializationAt (E7 [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘₇ y [⋀^Fin k]→L[ℝ] ℝ) α) hx).1 h1
  exact this.continuousAt

theorem continuousOn_innerKφ {X : Type*} [TopologicalSpace X] {K : Set X} {k : ℕ} {om : X → Alt 3}
    (hom : ContinuousOn om K) (hpos : ∀ x ∈ K, IsPositive (om x)) {η ζ : X → Alt k}
    (hη : ContinuousOn η K) (hζ : ContinuousOn ζ K) :
    ContinuousOn (fun x => innerKφ (om x) (η x) (ζ x)) K := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact continuous_innerKφ hom (fun x => hpos _ x.2) hη hζ

section Manifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

theorem reading_eq' (k : ℕ) (α x : M) (η : TangentSpace 𝓘₇ x [⋀^Fin k]→L[ℝ] ℝ) :
    (trivializationAt (E7 [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘₇ y [⋀^Fin k]→L[ℝ] ℝ) α ⟨x, η⟩).2 =
      pullAlt (((trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).symmL ℝ x)) η := by
  simp [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd, pullAlt]
  rfl

/-- The reading of a `k`-form at `y` through the tangent trivialization at `α`. -/
noncomputable def readK (α : M) {k : ℕ} (w : TauCeti.RoughForm 𝓘₇ M ℝ k) (y : M) : Alt k :=
  pullAlt (((trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).symmL ℝ y)) (w y)

theorem readK_continuousOn (α : M) {k : ℕ} {w : TauCeti.RoughForm 𝓘₇ M ℝ k}
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    ContinuousOn (readK α w) (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).baseSet := by
  intro x hx
  have hx' : x ∈ (trivializationAt (E7 [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘₇ y [⋀^Fin k]→L[ℝ] ℝ) α).baseSet := by
    simpa using hx
  have := reading_continuousAt hw α x hx'
  refine (this.congr (Eventually.of_forall fun y => ?_)).continuousWithinAt
  exact reading_eq' k α y (w y)

theorem exists_equiv_symmL (α y : M)
    (hy : y ∈ (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).baseSet) :
    ∃ B : E7 ≃L[ℝ] E7,
      (B : E7 →L[ℝ] E7) = (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).symmL ℝ y :=
  ⟨((trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).continuousLinearEquivAt ℝ y hy).symm,
    Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) _ hy⟩

theorem innerKφ_readK {k : ℕ} (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hpos : ∀ x, IsPositive (φ x))
    (α y : M) (hy : y ∈ (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).baseSet)
    (w w' : TauCeti.RoughForm 𝓘₇ M ℝ k) :
    innerKφ (φ y) (w y) (w' y) = innerKφ (readK α φ y) (readK α w y) (readK α w' y) := by
  obtain ⟨B, hB⟩ := exists_equiv_symmL α y hy
  unfold readK
  rw [← hB]
  exact (innerKφ_pull (hpos y) B _ _).symm

theorem isPositive_readK (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hpos : ∀ x, IsPositive (φ x))
    (α y : M) (hy : y ∈ (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) α).baseSet) :
    IsPositive (readK α φ y) := by
  obtain ⟨B, hB⟩ := exists_equiv_symmL α y hy
  unfold readK
  rw [← hB]
  exact Assembly.isPositive_pullAlt (hpos y) B

theorem continuous_innerKφ_section {k : ℕ} (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hpos : ∀ x, IsPositive (φ x))
    {w w' : TauCeti.RoughForm 𝓘₇ M ℝ k} (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w)
    (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    Continuous (fun x : M => innerKφ (φ x) (w x) (w' x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hU : (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) x₀).baseSet ∈ 𝓝 x₀ :=
    (trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇ : M → Type) x₀)
  refine ContinuousOn.continuousAt ?_ hU
  have hc := continuousOn_innerKφ (om := readK x₀ φ) (readK_continuousOn x₀ hφ)
    (fun y hy => isPositive_readK φ hpos x₀ y hy) (readK_continuousOn x₀ hw)
    (readK_continuousOn x₀ hw')
  exact hc.congr fun y hy => innerKφ_readK φ hpos x₀ y hy w w'

end Manifold


theorem pairK_integrable_aux (D : G2Datum) {k : ℕ} (w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    Integrable (pairK D w w') (Models.normVol D) := by
  have := normVol_isProbability D
  have hc : Continuous (pairK D w w') :=
    (continuous_innerKφ_section D.φ D.smooth D.positive hw hw').comp
      (TauCeti.WithMetric.homeomorph (Assembly.formMetric D)).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end L2FormsAux
end Existence
end EinsteinSmallDiameter
