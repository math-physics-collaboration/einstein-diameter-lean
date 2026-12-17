import EinsteinSmallDiameter.Existence.ModelAmendments
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.LocalScaledDefs
import EinsteinSmallDiameter.Existence.AtlasSmoothFinite

/-!
# The hypotheses of L2's existence theorem (`L2Hyps`) and the data of a blow-up sequence

Moved here from `UniformEstimates.lean` so that the blow-up files `Blowup*.lean` can
use them; names unchanged.

* `AtlasTransitions` — amendment (A5) of the bounded-geometry assumption;
* `L2Hyps` — all hypotheses; the field `models` is the threshold form `ModelAmendments … G`;
* `ContraForms` — the forms of the contradiction argument of the uniform estimate for three-forms;
* `FlatSeq`, `CoreSeq` — a sequence of points with flat (resp. core) models and explicit charts,
  as produced by `select_models`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **(A5) Chart transitions of the scale atlas**: around every
point `p` of every chart ball there is a transition `τ` into the half ball of the chart centred at
`Φ_x(p)`, with `Φ_{Φ_x p} ∘ τ = Φ_x` on `B(p, r₁)`, `τ` of class `C²` there (without it the bound below is vacuous at non-differentiable points) and `C^{2,α}` bounds `C_T`. -/
def AtlasTransitions {D : ℕ → G2Datum} {α : ℝ≥0} (G : HGeometry D α) : Prop :=
  ∃ r₁ > 0, ∃ CT : ℝ, ∀ i (x : (D i).M), ∀ p ∈ ball (0 : E7) G.c₀, ∃ τ : E7 → E7, τ p = 0 ∧
    (∀ q ∈ ball p r₁, τ q ∈ ball (0 : E7) (G.c₀ / 2) ∧
      (G.atlas i).chart ((G.atlas i).chart x p) (τ q) = (G.atlas i).chart x q) ∧
    holderENormOn 2 α (ball p r₁) τ ≤ ENNReal.ofReal CT ∧ ContDiffOn ℝ 2 τ (ball p r₁)

/-- **All hypotheses of L2's existence theorem** for a sequence `D` (weight `δ`, exponent `α`).
The model hypothesis is the threshold form `ModelAmendments … G`. -/
structure L2Hyps (D : ℕ → G2Datum) (α : ℝ≥0) (δ : ℝ) where
  Yc : CoreY
  κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3
  kb : Fin 7 → Alt 3
  K : ℝ → ℝ
  hα : 0 < α
  hα1 : α < 1
  hδ : -1 < δ
  hδ0 : δ < 0
  scales : HScales D
  G : HGeometry D α
  trans : AtlasTransitions G
  torsion : HTorsion D α G δ
  kernel : HKernel D α G δ κ
  reduced : HReduced D δ κ
  models : ModelAmendments D α Yc.ah κ kb K G
  /-- Every smooth form has finite weighted norms in the atlas (supplied for the
  concrete atlas). -/
  smoothFinite : ∀ i, (G.atlas i).SmoothFinite

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **The forms of the contradiction argument** along an index sequence `i` with points
`x n ∈ M_{i n}`: `C¹` forms `η n` with `‖η n‖_{C^{1,α}_δ} ≤ 1`, the three `C^{0,α}_{δ;1}` norms of
`𝒟_𝖳 η n` and `|Π_K η n|` tending to `0`, and `w_δ(x n)⁻¹ |η n (x n)| ≥ c > 0`. -/
structure ContraForms (H : L2Hyps D α δ) (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M) where
  η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ 3
  smooth : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n)
  bound : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1
  hD : Tendsto (fun n => (H.G.atlas (i n)).weightedNorm 0 δ 1 ((D (i n)).P (η n)) +
    (H.G.atlas (i n)).weightedNorm 0 δ 1 ((D (i n)).dThetaPrime (η n)) +
    (H.G.atlas (i n)).weightedNorm 0 δ 1 ((D (i n)).gaugeT (η n))) atTop (𝓝 0)
  hPi : Tendsto (fun n => ‖(D (i n)).PiK (H.κ (i n)) (η n)‖) atTop (𝓝 0)
  c : ℝ
  c_pos : 0 < c
  hx : ∀ n, c ≤ ((D (i n)).w δ (x n))⁻¹ * formNorm ((D (i n)).φ (x n)) (η n (x n))

/-- Restriction of `ContraForms` to a subsequence. -/
def ContraForms.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (F : ContraForms H i x) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ContraForms H (i ∘ φ) (fun n => x (φ n)) where
  η n := F.η (φ n)
  smooth n := F.smooth (φ n)
  bound n := F.bound (φ n)
  hD := F.hD.comp hφ.tendsto_atTop
  hPi := F.hPi.comp hφ.tendsto_atTop
  c := F.c
  c_pos := F.c_pos
  hx n := F.hx (φ n)

/-- **A flat blow-up sequence**: indices `i n → ∞`, points `x n`, flat models `m n` with
explicit charts `Ψ n` satisfying `FlatCharts`, (A4), (A8) at sizes `R n → ∞` and errors `e n → 0`,
with uniform parameter bounds `FlatGood grp N Dm Cu`, and all capped or all uncapped. Produced by
`select_models` from alternatives 2 (good flat, fixed threshold) and 3 (coarse). -/
structure FlatSeq (H : L2Hyps D α δ) (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M) where
  m : ℕ → FlatModel
  Ψ : ∀ n, E7 → E7 → (D (i n)).M
  R : ℕ → ℝ
  e : ℕ → ℝ
  hR : Tendsto R atTop atTop
  he : Tendsto e atTop (𝓝 0)
  N : ℕ
  Dm : ℝ
  Cu : ℝ
  charts : ∀ n, FlatCharts (D (i n)) α (H.κ (i n)) H.kb H.K (x n) (m n) (R n) (e n) (Ψ n)
  compat : ∀ n, ChartCompat (Ψ n) (m n) (R n) (e n)
  atlas : ∀ n, FlatAtlasCompat (H.G.atlas (i n)) (Ψ n) (m n) (R n) H.models.r₂ H.models.CA
  good : ∀ n, FlatGood H.models.grp N Dm Cu (m n)
  capType : (∀ n, (m n).cap.isSome) ∨ (∀ n, (m n).cap = none)

/-- **A core blow-up sequence**: core models with `κ ≥ t > 0`, the common atlas
`chartY`, explicit charts with `CoreCharts` and (A8) at sizes `R (i n)`, errors `ε (i n)`. -/
structure CoreSeq (H : L2Hyps D α δ) (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M) where
  t : ℝ
  ht : t ∈ Ioc (0 : ℝ) 1
  m : ℕ → CoreModel H.Yc.ah
  Ψ : ∀ n, EuclideanSpace ℝ (Fin 3) → H.Yc.ah.Y → (D (i n)).M
  y₀ : ℕ → H.Yc.ah.Y
  hκ : ∀ n, t ≤ (m n).κ
  hY : ∀ n, (m n).chartY = H.models.chartY
  charts : ∀ n, CoreCharts (D (i n)) α H.Yc.ah (x n) (m n) (H.models.R (i n)) (H.models.ε (i n))
    (Ψ n) (y₀ n)
  atlas : ∀ n, CoreAtlasCompat (H.G.atlas (i n)) (Ψ n) (m n) (H.models.R (i n)) H.models.r₂
    H.models.CA

end Existence
end EinsteinSmallDiameter
