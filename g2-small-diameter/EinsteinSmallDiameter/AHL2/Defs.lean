import EinsteinSmallDiameter.AHL2.Package
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2
import TauCeti.Geometry.Manifold.Riemannian.Codifferential
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv.ExtDeriv
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Definitions for the proof of AH5 from `AtiyahHitchinGeometry`

For `G : AtiyahHitchinGeometry`:

* the Borel σ-algebra on `G.Y` (instances `measurableSpaceY`, `borelSpaceY`) and the continuity of the
  metric (instance `isContinuousRiemannianBundleY`), so that `TauCeti.riemannianVolume` makes sense;
* `flow G j s = rot (rotSO3 j s)`, the rotation by the angle `s` about the `j`-th axis, and its generator
  `gen G j` (the same definition as `AHClassical.gen`, for this structure);
* `lieForm G j β = L_{ξ_j} β` and `interiorForm G j β = ι_{ξ_j} β` as smooth forms (the `dite` keeps these
  definitions free of lemmas; lemma `GeomLeaves.gen_smooth` shows the `then` branch is taken);
* `Pform G β z = (param^* β)_z`, the pulled-back two-form at `z ∈ ℂ²`, as an alternating map on `ℂ²`;
* `cutoff G R y = ψ(r(y)/R)` with `ψ(s) = smoothTransition (2 − s)` (`= 1` for `s ≤ 1`, `= 0` for `s ≥ 2`);
* `nsq β y = ⟨β_y, β_y⟩`, the pointwise squared norm of a form;
* `T1`, `T2`: the two real-linear involutions of `ℂ²` that fix `z₀ = (a, 0)` (`a` real) and come from the
  stabiliser `D₂` of the principal orbit through `param z₀`;
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The Borel σ-algebra of `Y` (the only one with `BorelSpace`). -/
instance measurableSpaceY : MeasurableSpace G.Y := borel G.Y

instance borelSpaceY : BorelSpace G.Y := ⟨rfl⟩

/-- The metric of `Y` is continuous (it is smooth). -/
instance isContinuousRiemannianBundleY :
    IsContinuousRiemannianBundle E4 (fun y : G.Y ↦ TangentSpace 𝓘₄ y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- The rotation by the angle `s` about the `j`-th coordinate axis. -/
noncomputable def flow (j : Fin 3) (s : ℝ) : G.Y → G.Y := G.rot (rotSO3 j s)

/-- The generator `ξ_j(y) = d/ds|₀ rot (rotSO3 j s) y` (as `AHClassical.gen`). -/
noncomputable def gen (j : Fin 3) (y : G.Y) : TangentSpace 𝓘₄ y :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ ↦ G.rot (rotSO3 j s) y) 0 (1 : ℝ)

/-- `L_{ξ_j} β` as a smooth form (`0` in the impossible case that it is not smooth). -/
noncomputable def lieForm (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    TauCeti.SmoothForm 𝓘₄ G.Y ℝ k := by
  classical
  exact if h : TauCeti.mlieDerivForm (gen G j) β.val ∈
      TauCeti.smoothBundleForms 𝓘₄ ℝ (Bundle.Trivial G.Y ℝ) k then
    ⟨TauCeti.mlieDerivForm (gen G j) β.val, h⟩ else 0

/-- `ι_{ξ_j} β` as a smooth form (`0` in the impossible case that it is not smooth). -/
noncomputable def interiorForm (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ (k + 1)) :
    TauCeti.SmoothForm 𝓘₄ G.Y ℝ k := by
  classical
  exact if h : TauCeti.RoughForm.interior (gen G j) β.val ∈
      TauCeti.smoothBundleForms 𝓘₄ ℝ (Bundle.Trivial G.Y ℝ) k then
    ⟨TauCeti.RoughForm.interior (gen G j) β.val, h⟩ else 0

/-- The pulled-back two-form `(param^* β)_z` on `ℂ²` (meaningful for `|z|² > π`). -/
noncomputable def Pform (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (z : C2) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  (β.val (G.param z)).compContinuousLinearMap (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z)

/-- The cut-off `χ_R(y) = ψ(r(y)/R)`, `ψ(s) = smoothTransition (2 − s)`: `χ_R = 1` on `{r ≤ R}`,
`χ_R = 0` on `{r ≥ 2R}`. -/
noncomputable def cutoff (R : ℝ) (y : G.Y) : ℝ := Real.smoothTransition (2 - G.r y / R)

variable {G}

/-- The pointwise squared norm `|β|²(y) = ⟨β_y, β_y⟩` of a rough `k`-form. -/
noncomputable def nsq {k : ℕ} (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ k) (y : G.Y) : ℝ :=
  TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (β y) (β y)

/-- The involution `T₁(v₁, v₂) = (v₁, −v₂)` of `ℂ²` (`= i⁻¹ ∘ L_π` for the lift `L_π = Ls 2 π`). -/
noncomputable def T1 : C2 →L[ℝ] C2 :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (-(ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- The involution `T₂(v₁, v₂) = (v̄₁, v̄₂)` of `ℂ²` (`= (i²J)⁻¹ ∘ Ls 1 π`). -/
noncomputable def T2 : C2 →L[ℝ] C2 :=
  (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- The point `z₀ = (√t, 0)` of the slice `{R(z) = 1}` with `|z₀|² = t`. -/
noncomputable def zSlice (t : ℝ) : C2 := ((Real.sqrt t : ℂ), 0)

end EinsteinSmallDiameter.AHL2
