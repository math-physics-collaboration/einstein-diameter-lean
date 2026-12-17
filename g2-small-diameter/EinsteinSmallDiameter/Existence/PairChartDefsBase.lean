import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.ChartSystem
import EinsteinSmallDiameter.Existence.FlatLiouville

/-!
# Pair chart layer, definitions (split off `PairChartDefs.lean`)

The definitions `pcFlat`, `pcSharp`, `dhatComp`, `symDH`, `symBDH` of `PairChartDefs.lean`, placed
here so that the helper files can use them and be
imported by `PairChartDefs.lean`, where the lemmas are stated.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Pointwise `V♭` for the metric of `w`: `Z ↦ ⟪F V, F Z⟫`, `F = frame w` (the value of `flatφ`). -/
noncomputable def pcFlat (w : Alt 3) (V : E7) : Alt 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
    ((innerSL ℝ ((frame w : E7 ≃L[ℝ] E7) V)).comp ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))

/-- Pointwise `v♯` for the metric of `w`: `(v♯)ⁱ = Gⁱʲ v(eⱼ)` with `G = symGw w = g_w⁻¹`
(`ChartSystemFactor.lean`; smooth on positive forms by `fac_symGw_smooth`). -/
noncomputable def pcSharp (w : Alt 3) (v : Alt 1) : E7 :=
  ∑ i, (∑ j, symGw w i j * v ![E7.e j]) • E7.e i

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- The value of `flatφ` is `pcFlat` (definitional). -/
theorem flatφ_eq_pcFlat (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (x : M) : atPoint (k := 1) (flatφ φ V) x = pcFlat (atPoint φ x) (V x) := rfl

/-- **`𝔻̂` on a 1-form and a 0-form.** `dhatComp φ v f x = (𝔻(v♯, f)(x), d*v(x))`, with
`v♯ = pcSharp φ v` and the function `f() ` of the 0-form `f`. On a pair `(V, u)`:
`dhatComp φ (flatφ φ V) (ofFunction u) = (diracForm φ V u, d*V♭)` (`diracForm_eq_dhatComp`). -/
noncomputable def dhatComp (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0) (x : M) : Alt 1 × Alt 0 :=
  (atPoint (k := 1) (diracForm φ (fun y => pcSharp (atPoint φ y) (atPoint v y))
      (fun y => atPoint f y ![])) x,
    atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 φ v)) x)

/-- The coefficient of `∂ⱼ` in `𝔻̂_w` (constant background `w`), applied to `x = (v₀, f₀)`. -/
noncomputable def symDH (w : Alt 3) (j : Fin 7) (x : Alt 1 × Alt 0) : Alt 1 × Alt 0 :=
  dhatComp (M := E7) (fun _ => w) (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1)
    (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.2) 0

/-- The zero-order part of `𝔻̂_{bg}` at a point where `bg = w`, `Dbg = L`, applied to `x`. -/
noncomputable def symBDH (w : Alt 3) (L : E7 →L[ℝ] Alt 3) (x : Alt 1 × Alt 0) : Alt 1 × Alt 0 :=
  dhatComp (M := E7) (fun p => w + L p) (fun _ => x.1) (fun _ => x.2) 0

end Existence
end EinsteinSmallDiameter
