import EinsteinSmallDiameter.Existence.SolvInstBridge
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.AdmPair

/-!
# Layer 2: the operators of the fixed-index proof on Sobolev spaces

Form-level definitions (smooth level):
* `gaugeForm1 φ ζ`: the 1-form `Z ↦ (𝔤*_φ ζ)(Z)` (`gaugeFun`); the slice `𝔤*η = 0` is
  `gaugeForm1 φ η = 0`, the Route A slice `gaugeForm1 φ (𝖳_φ η) = 0` (`GaugeCondT`);
* `aForm D η`: `𝔞(η)(Z) = (-τ₀(ι_Zη)∧T₂ - (ι_Z dη)∧T₁)/vol`;
* `diracS D s V u = (1-s)𝔻(V,u) + s·τ₀⁻¹B_φ(μ(V,u))/vol`, i.e. `𝔻⁽ˢ⁾` (at `s = 1` by
  the Dirac lemma, (iv), `τ₀⁻¹B_φ(μ)/vol = 𝔻 + τ₀⁻¹(ι T₁)∧μ/vol`).

Sobolev level: `HVF D s` (vector fields), and the structure `SolvOps D` of the bounded
extensions of these operators, each characterised by agreement with the smooth operator on
smooth inputs (so any two instances agree, smooth objects being dense); lemma `exists_solvOps`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

section FormLevel

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- The 1-form `Z ↦ (𝔤*_φ ζ)(Z)`. -/
noncomputable def gaugeForm1 (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => basisForm (gaugeFun φ ζ x)

/-- `𝖳_φ ζ` pointwise. -/
noncomputable def opTForm (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 3 :=
  fun x => opTφ (φ x) (ζ x)

end FormLevel

/-- `𝔞(η)` as a 1-form: `Z ↦ (-τ₀(ι_Zη)∧T₂ - (ι_Z dη)∧T₁)/vol_φ`. -/
noncomputable def aForm (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 1 :=
  fun x => basisForm fun Z => topRatio (D.φ x)
    (-(D.τ₀ • ContinuousAlternatingMap.wedge ((η x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x) : Alt 7) -
      (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft Z)
        (D.T₁ x) : Alt 7))

/-- `𝔻⁽ˢ⁾(V,u) = (1-s)𝔻(V,u) + s τ₀⁻¹B_φ(μ(V,u))/vol` (`dμ = 0`). -/
noncomputable def diracS (D : G2Datum) (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (u : D.M → ℝ) : TauCeti.RoughForm 𝓘₇ D.M ℝ 1 :=
  (1 - s) • diracForm D.φ V u + s • noetherForm D.φ D.τ₀ (muGen D.φ V u) 0

/-! ### Vector fields -/

/-- The dual-density bundle of `TM`. -/
abbrev TestBundleV (D : SevenManifold) (x : D.M) :=
  TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x

/-- A square chart partition of the dual-density bundle of `TM`. -/
theorem exists_vecSCP (D : SevenManifold) :
    ∃ n : ℕ, Nonempty (SquareChartPartition (Fin n) 𝓘(ℝ, CoordinateSpace 7)
      (CoordinateSpace 7 →L[ℝ] ℝ) (TestBundleV D)) :=
  exists_squareChartPartition

/-- The chosen partition for vector fields. -/
noncomputable def vecSCP (D : SevenManifold) :
    SquareChartPartition (Fin (exists_vecSCP D).choose) 𝓘(ℝ, CoordinateSpace 7)
      (CoordinateSpace 7 →L[ℝ] ℝ) (TestBundleV D) :=
  (exists_vecSCP D).choose_spec.some

/-- `Hˢ(TM)`. -/
noncomputable abbrev HVF (D : SevenManifold) (s : ℝ) := (vecSCP D).sobolevSpace s

/-- The distributional vector field of a vector field. -/
noncomputable def distOfV (D : SevenManifold) (V : (x : D.M) → TangentSpace 𝓘₇ x) :
    BundleDistribution 𝓘(ℝ, CoordinateSpace 7) D.M (CoordinateSpace 7)
      (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :=
  BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7) (fun x => V x)

open scoped Classical in
/-- The class in `Hˢ(TM)` of a vector field (meaningful for smooth `V`). -/
noncomputable def smV (D : SevenManifold) (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) :
    HVF D s :=
  if h : (vecSCP D).MemSobolev s (distOfV D V) then (vecSCP D).ofMemSobolev s h else 0

/-- Smoothness of a vector field, as in `SolvSmooth`. -/
def SmoothVF (D : SevenManifold) (V : (x : D.M) → TangentSpace 𝓘₇ x) : Prop :=
  ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ D.M))

/-- **(I2).** `𝔻⁽¹⁾ = τ₀⁻¹B_φ ∘ μ_φ` is injective on smooth admissible pairs. -/
def DiracInj (D : G2Datum) : Prop :=
  ∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D.toSevenManifold V →
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u → AdmPair D V u → diracS D 1 V u = 0 → V = 0 ∧ u = 0

/-! ### The extended operators -/

/-- **The operators on Sobolev spaces** (one member). Each is the unique bounded extension of the
smooth operator named in its compatibility field (unique: smooth objects are dense in every
`Hˢ`). Orders as used: `P, 𝔤*, 𝔤*𝖳, 𝔞 : H¹ → L²`, `d∘P : H¹(Λ³) → L²(Λ⁵)`, weak `d` on 4-forms
`L² → H⁻¹`, `μ : H¹ → L²`, `d* : H¹(TM) → L²`, `∫ : H¹ → ℝ`, `B : L²(Λ⁴) × L²(Λ⁵) → L²(Λ¹)` (it
takes `f` and `df`), `(𝔻⁽ˢ⁾, d*) : H¹ → L²`, `𝔤 : H¹(TM) → L²(Λ³)`. -/
structure SolvOps (D : G2Datum) where
  P : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 0
  P_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    P (smH _ 3 1 w) = smH _ 4 0 (D.P w)
  dP : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 5 0
  dP_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    dP (smH _ 3 1 w) = smH _ 5 0 (TauCeti.mextDeriv (D.P w))
  gauge : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0
  gauge_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    gauge (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ w)
  gaugeT : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0
  gaugeT_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    gaugeT (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ (opTForm D.φ w))
  a : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0
  a_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → a (smH _ 3 1 w) = smH _ 1 0 (aForm D w)
  d4 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 5 (-1)
  d4_sm : ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
    d4 (smH _ 4 0 f) = smH _ 5 (-1) (TauCeti.mextDeriv f)
  mu : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ] HF D.toSevenManifold 4 0
  mu_sm : ∀ V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
    mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = smH _ 4 0 (muGen D.φ V u)
  dstar : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 0 0
  dstar_sm : ∀ V, SmoothVF D.toSevenManifold V →
    dstar (smV _ 1 V) = smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))
  intU : HF D.toSevenManifold 0 1 →L[ℝ] ℝ
  intU_sm : ∀ u, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
    intU (smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = D.intU u
  B : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 →L[ℝ] HF D.toSevenManifold 1 0
  B_sm : ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
    B (smH _ 4 0 f, smH _ 5 0 (TauCeti.mextDeriv f)) =
      smH _ 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f))
  dirac : ℝ → (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0)
  dirac_sm : ∀ s V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
    dirac s (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
      (smH _ 1 0 (diracS D s V u),
        smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))))
  /-- `𝔤 : Z ↦ L_Zφ` on vector fields, `H¹ → L²`. -/
  gmap : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 3 0
  gmap_sm : ∀ V, SmoothVF D.toSevenManifold V → gmap (smV _ 1 V) = smH _ 3 0 (D.gaugeMap V)
  /-- `𝔤` one order higher, `H²(TM) → H¹(Λ³)`. -/
  gmap2 : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 3 1
  gmap2_sm : ∀ V, SmoothVF D.toSevenManifold V → gmap2 (smV _ 2 V) = smH _ 3 1 (D.gaugeMap V)
  /-- The Hodge star `⋆_φ : Λ³ → Λ⁴` on `H¹` (order 0). -/
  star31 : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 1
  star31_sm : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    star31 (smH _ 3 1 w) = smH _ 4 1 (fun x => starφ (D.φ x) three_add_four (w x))
  /-- `B` on INDEPENDENT smooth arguments `(f, g)` (pointwise in both; `B_sm` is the case
  `g = df`). Without it `B` is not
  determined on the non-smooth elements of `𝒴` (`B_eq_zero_iff`). -/
  B_sm2 : ∀ f g, TauCeti.IsSmoothForm 𝓘₇ ∞ f → TauCeti.IsSmoothForm 𝓘₇ ∞ g →
    B (smH _ 4 0 f, smH _ 5 0 g) = smH _ 1 0 (noetherForm D.φ D.τ₀ f g)

end Existence
end EinsteinSmallDiameter
