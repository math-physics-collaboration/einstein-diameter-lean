import EinsteinSmallDiameter.Existence.SolvInstJet
import Mathlib.Analysis.InnerProductSpace.ProdL2
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux2

/-!
# Layer 4: the concrete spaces on one member

Given the extended operators `O : SolvOps D` (any instance: they are unique):
* `XS O = {η ∈ H¹(Λ³) : 𝔤*η = 0}`, `XTS O = {η ∈ H¹(Λ³) : 𝔤*(𝖳η) = 0}` (Route A);
* `VS O = {(V,u) ∈ H¹(TM) × H¹ : d*V♭ = 0, ∫u = 0}`;
* `YS O = {(f, g) ∈ L²(Λ⁴) ×₂ L²(Λ⁵) : df = g weakly}` (a closed subspace of a Hilbert space;
  the norm is the graph norm);
* the representation relations `repX`, `repV`, `repY` (an element is the class of a smooth
  object).
Small lemmas: `d4_P` (weak `d` of `Pη` is `d(Pη)`), `d4_mu` (`dμ = 0` weakly), `smH_injective`.
-/

open scoped Manifold ContDiff
open TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- The slice `{η ∈ H¹ : 𝔤*η = 0}`. -/
noncomputable def XS : Submodule ℝ (HF D.toSevenManifold 3 1) := LinearMap.ker O.gauge.toLinearMap

/-- The Route A slice `{η ∈ H¹ : 𝔤*(𝖳η) = 0}`. -/
noncomputable def XTS : Submodule ℝ (HF D.toSevenManifold 3 1) := LinearMap.ker O.gaugeT.toLinearMap

/-- `(V, u) ↦ (d*V♭, ∫u)`. -/
noncomputable def admMap : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 0 0 × ℝ :=
  (O.dstar.comp (ContinuousLinearMap.fst ℝ _ _)).prod (O.intU.comp (ContinuousLinearMap.snd ℝ _ _))

/-- The admissible multiplier pairs `𝒱`. -/
noncomputable def VS : Submodule ℝ (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :=
  LinearMap.ker (admMap O).toLinearMap

/-- The inclusion `L²(Λ⁵) ⊆ H⁻¹(Λ⁵)`. -/
noncomputable def incl5 : HF D.toSevenManifold 5 0 →L[ℝ] HF D.toSevenManifold 5 (-1) :=
  (formSCP D.toSevenManifold 5).inclusion (by norm_num)

/-- `𝒴 = {(f, g) : df = g weakly}` inside the Hilbert product `L²(Λ⁴) ×₂ L²(Λ⁵)`. -/
def YS : Submodule ℝ (WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0)) where
  carrier := {p | O.d4 p.fst = incl5 p.snd}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_setOf_eq, WithLp.add_fst, WithLp.add_snd, map_add] at *
    rw [hp, hq]
  zero_mem' := by simp
  smul_mem' c p hp := by
    simp only [Set.mem_setOf_eq, WithLp.smul_fst, WithLp.smul_snd, map_smul] at *
    rw [hp]

/-- The Hilbert structure of `L²(Λ⁴) ×₂ L²(Λ⁵)`, declared once as an instance: synthesising it
through `WithLp.instProdInnerProductSpace` and the real inner product of the complex Bessel spaces
exceeds the default heartbeat budget, which made `InnerProductSpace ℝ (YS O)` fail. -/
noncomputable instance instInnerProductSpaceHF45 (D : SevenManifold) :
    InnerProductSpace ℝ (WithLp 2 (HF D 4 0 × HF D 5 0)) :=
  inferInstance

/-- `𝒴` is closed (`d4` and `incl5` are continuous). -/
theorem isClosed_YS : IsClosed ((YS O : Submodule ℝ _) : Set (WithLp 2 (HF D.toSevenManifold 4 0 ×
      HF D.toSevenManifold 5 0))) := by
  have h1 : Continuous fun p : WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) =>
      p.fst := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
  have h2 : Continuous fun p : WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) =>
      p.snd := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd
  exact isClosed_eq (O.d4.continuous.comp h1) ((incl5 (D := D)).continuous.comp h2)

/-- `𝒴` is a Hilbert space. -/
noncomputable instance completeSpace_YS : CompleteSpace (YS O) := (isClosed_YS O).completeSpace_coe
/-- The slice `𝔤*η = 0` is complete. -/
instance completeSpace_XS : CompleteSpace (XS O) :=
  (ContinuousLinearMap.isClosed_ker O.gauge).completeSpace_coe
/-- The Route A slice is complete. -/
instance completeSpace_XTS : CompleteSpace (XTS O) :=
  (ContinuousLinearMap.isClosed_ker O.gaugeT).completeSpace_coe
/-- `𝒱` is complete. -/
instance completeSpace_VS : CompleteSpace (VS O) :=
  (ContinuousLinearMap.isClosed_ker (admMap O)).completeSpace_coe

/-! Cached instances (synthesising them inside the statements of `SolvInstSteps.lean` exceeds the
default type-class heartbeat budget). -/

set_option synthInstance.maxHeartbeats 400000 in
/-- Cached: the Hilbert structure of `𝒴`. -/
noncomputable instance innerProductSpace_YS : InnerProductSpace ℝ (YS O) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
/-- Cached: the normed structure of `𝒱`. -/
noncomputable instance normedSpace_VS : NormedSpace ℝ (VS O) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
/-- Cached: the normed structure of the slice `𝔤*η = 0`. -/
noncomputable instance normedSpace_XS : NormedSpace ℝ (XS O) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
/-- Cached: the normed structure of the Route A slice. -/
noncomputable instance normedSpace_XTS : NormedSpace ℝ (XTS O) := inferInstance

/-- **`𝒴` as a type with exactly one normed/Hilbert structure.** On the submodule `YS O` Lean finds
two non-reducibly-equal module structures (`Submodule.module` and the one of the Hilbert structure),
and checking their equality made the assembly in `SolvInstMain.lean` time out. On the type synonym
`YH O` every instance comes from the single Hilbert structure. -/
def YH : Type := ↥(YS O)

noncomputable instance instNormedAddCommGroupYH : NormedAddCommGroup (YH O) :=
  inferInstanceAs (NormedAddCommGroup (YS O))
noncomputable instance instInnerProductSpaceYH : InnerProductSpace ℝ (YH O) :=
  inferInstanceAs (InnerProductSpace ℝ (YS O))
instance instCompleteSpaceYH : CompleteSpace (YH O) := inferInstanceAs (CompleteSpace (YS O))

/-- The pair `(f, df)` underlying an element of `YH O`. -/
def YH.val (y : YH O) : WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) :=
  (show ↥(YS O) from y).1

/-- The slice `𝔤*η = 0` as a type with one normed structure (as `YH`). -/
def XH : Type := ↥(XS O)
noncomputable instance instNormedAddCommGroupXH : NormedAddCommGroup (XH O) :=
  inferInstanceAs (NormedAddCommGroup (XS O))
noncomputable instance instNormedSpaceXH : NormedSpace ℝ (XH O) := inferInstanceAs (NormedSpace ℝ (XS O))
instance instCompleteSpaceXH : CompleteSpace (XH O) := inferInstanceAs (CompleteSpace (XS O))
/-- The `H¹` 3-form underlying an element of `XH O`. -/
def XH.val (x : XH O) : HF D.toSevenManifold 3 1 := (show ↥(XS O) from x).1

/-- The Route A slice as a type with one normed structure (as `YH`). -/
def XTH : Type := ↥(XTS O)
noncomputable instance instNormedAddCommGroupXTH : NormedAddCommGroup (XTH O) :=
  inferInstanceAs (NormedAddCommGroup (XTS O))
noncomputable instance instNormedSpaceXTH : NormedSpace ℝ (XTH O) :=
  inferInstanceAs (NormedSpace ℝ (XTS O))
instance instCompleteSpaceXTH : CompleteSpace (XTH O) := inferInstanceAs (CompleteSpace (XTS O))
/-- The `H¹` 3-form underlying an element of `XTH O`. -/
def XTH.val (x : XTH O) : HF D.toSevenManifold 3 1 := (show ↥(XTS O) from x).1

/-- `𝒱` as a type with one normed structure (as `YH`). -/
def VH : Type := ↥(VS O)
noncomputable instance instNormedAddCommGroupVH : NormedAddCommGroup (VH O) :=
  inferInstanceAs (NormedAddCommGroup (VS O))
noncomputable instance instNormedSpaceVH : NormedSpace ℝ (VH O) := inferInstanceAs (NormedSpace ℝ (VS O))
instance instCompleteSpaceVH : CompleteSpace (VH O) := inferInstanceAs (CompleteSpace (VS O))
/-- The pair underlying an element of `VH O`. -/
def VH.val (v : VH O) : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 := (show ↥(VS O) from v).1

/-- `η ∈ XTS` is the class of the smooth 3-form `w`. -/
def repX (x : XTH O) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ XTH.val O x = smH _ 3 1 w

/-- `v ∈ VS` is the class of the smooth pair `(V, u)`. -/
def repV (v : VH O) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) : Prop :=
  SmoothVF D.toSevenManifold V ∧ ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧
    VH.val O v =
      (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))

/-- `y ∈ YS` has first component the class of the smooth 4-form `f`. -/
def repY (y : YH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) : Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ f ∧ (YH.val O y).fst = smH _ 4 0 f

/-- **Lemma.** Weak `d` of `Pη` is `d(Pη)` (`d∘d = 0`; the gauge lemma, (iii)): on
`H¹(Λ³)`, `d4 ∘ P = incl ∘ dP`. Proof: both sides are continuous and agree on smooth forms
(`P_sm`, `dP_sm`, `d4_sm`, compatibility of `smH` with `inclusion`:
`SquareChartPartition.inclusion_ofMemSobolev`), which are dense. -/
theorem d4_P (η : HF D.toSevenManifold 3 1) : O.d4 (O.P η) = incl5 (O.dP η) := by
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 | O.d4 (O.P η) = incl5 (O.dP η)} :=
    isClosed_eq (O.d4.continuous.comp O.P.continuous) ((incl5 (D := D)).continuous.comp O.dP.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  have hPw := isSmoothForm_P w hw
  have hdPw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv (D.P w)) := TauCeti.isSmoothForm_mextDeriv hPw (by simp)
  show O.d4 (O.P (smH _ 3 1 w)) = incl5 (O.dP (smH _ 3 1 w))
  rw [O.P_sm w hw, O.d4_sm _ hPw, O.dP_sm w hw]
  exact (smH_incl (by norm_num) _ hdPw).symm

/-- **Lemma.** `dμ = 0` weakly: `d4 ∘ mu = 0` (`mextDeriv_muGen`, density). -/
theorem d4_mu (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) : O.d4 (O.mu v) = 0 := by
  have hcl : IsClosed {v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 | O.d4 (O.mu v) = 0} :=
    isClosed_eq (O.d4.continuous.comp O.mu.continuous) continuous_const
  have hsub : (closure {x | ∃ V, SmoothVF D.toSevenManifold V ∧ smV D.toSevenManifold 1 V = x}) ×ˢ
      (closure {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
        smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}) ⊆
      {v | O.d4 (O.mu v) = 0} := by
    rw [← closure_prod_eq]
    refine closure_minimal ?_ hcl
    rintro ⟨_, _⟩ ⟨⟨V, hV, rfl⟩, ⟨f, hf, rfl⟩⟩
    show O.d4 (O.mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f))) = 0
    rw [O.mu_sm V f hV hf]
    have hΘ := isSmoothForm_Theta D.φ D.smooth D.positive
    have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞
        (TauCeti.RoughForm.interior V (fun y => (Theta (D.φ y) : Alt 4))) := hΘ.interior hV
    have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => f x • D.φ x) := D.smooth.fun_smul hf
    have hμ : TauCeti.IsSmoothForm 𝓘₇ ∞ (muGen D.φ V f) :=
      by unfold muGen; exact TauCeti.isSmoothForm_mextDeriv (h1.add h2) (by simp)
    rw [O.d4_sm _ hμ, mextDeriv_muGen D V f hV hf]
    exact smH_zero _ _ _
  exact hsub ⟨smV_dense _ _ v.1, smFun_dense _ _ v.2⟩

/-- **Lemma.** Smooth forms are determined by their classes: `smH` is injective on smooth
forms (`TauCeti.SquareChartPartition.toDistribution_injective`, `toDistribution_ofMemSobolev`,
`memSobolev_ofSection`, and injectivity of `BundleDistribution.ofSection` on continuous sections:
a continuous section integrating to zero against all tests vanishes). -/
theorem smH_injective {k : ℕ} {s : ℝ} (w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w')
    (h : smH D.toSevenManifold k s w = smH D.toSevenManifold k s w') : w = w' := by
  have h1 := memSobolev_ofSection D.toSevenManifold w hw s
  have h2 := memSobolev_ofSection D.toSevenManifold w' hw' s
  unfold smH at h
  rw [dif_pos h1, dif_pos h2] at h
  have h3 : distOf D.toSevenManifold w = distOf D.toSevenManifold w' := by
    rw [← (formSCP D.toSevenManifold k).toDistribution_ofMemSobolev s h1, ← (formSCP D.toSevenManifold k).toDistribution_ofMemSobolev s h2, h]
  have hu : (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold k x) ∈
      SolvOpsAux.SmoothSec 7 (FormFibre k) (FormBundle D.toSevenManifold k) := hw
  have hu' : (fun x => w' x : (x : D.M) → FormBundle D.toSevenManifold k x) ∈
      SolvOpsAux.SmoothSec 7 (FormFibre k) (FormBundle D.toSevenManifold k) := hw'
  funext x
  exact SolvOpsAux.ofSection_injective hu hu' h3 x

/-- **Lemma.** Classes of smooth vector fields determine them (as `smH_injective`). -/
theorem smV_injective {s : ℝ} (V V' : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D.toSevenManifold V) (hV' : SmoothVF D.toSevenManifold V')
    (h : smV D.toSevenManifold s V = smV D.toSevenManifold s V') : V = V' := by
  have h1 := memSobolev_ofVF' V hV s
  have h2 := memSobolev_ofVF' V' hV' s
  unfold smV at h
  rw [dif_pos h1, dif_pos h2] at h
  have h3 : distOfV D.toSevenManifold V = distOfV D.toSevenManifold V' := by
    rw [← (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev s h1, ← (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev s h2, h]
  have hu : (fun x => V x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
      SolvOpsAux.SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV
  have hu' : (fun x => V' x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
      SolvOpsAux.SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV'
  funext x
  exact SolvOpsAux.ofSection_injective hu hu' h3 x

end Existence
end EinsteinSmallDiameter
