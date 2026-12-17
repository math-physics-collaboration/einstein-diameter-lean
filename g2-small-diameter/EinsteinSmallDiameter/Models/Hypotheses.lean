import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.Construction.AtiyahHitchin
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# The models, approximate-kernel and reduced-operator assumptions in the form verifiable for the concrete manifolds

These assumptions are verified by the blow-up models lemma, the volume lemma and the
approximate-kernel lemma.

**Uniform approximation form.** Instead of "every sequence of points has a subsequence with a
blow-up limit", the hypothesis provides, for **every** index `i` and **every** point `x ∈ M_i`, an
explicit model and explicit charts, with errors bounded by `ε i → 0` on regions of size `R i → ∞`
(one pair of sequences for the whole family). Subsequences of the *models* are extracted downstream (a compactness
statement about the model data, generic); no limits are taken here.

Models (`s = ρ(x)`, all lengths divided by `s`):
* **flat** (`FlatModel`, types (ii)–(v)): `ℝ⁷` with the constant form `φ₀ = stdPhi`, a deleted set
  `L` (a locally finite union of affine subspaces of codimension `≥ 2`, invariant under the
  translation directions `V = ℝ^{7−n}`), weight `d∞ = min(dist(·, L), cap)`, and a set of
  *allowed maps* `p ↦ A p + b` (`A` a linear isometry fixing `φ₀`): translations by `V` in types
  (ii)–(iv), the group `(γ, λ(γ))` in type (v), which then fixes no non-zero vector;
* **core** (`CoreModel`, type (i)): `ℝ³ × Y` (`Y` = the Atiyah–Hitchin manifold of the package),
  scaled by `κ = g_s/s ∈ (0,1]`, with `φ_prod = dt¹²³ + Σ dtⁱ ∧ κ² Wᵢ` read in charts
  `chartY y : E4 → Y` of a fixed bounded-geometry atlas, weight `κ · max(r_Y, 1)`.

Index conventions on `E7` (the coframe `e⁰…e⁶`, `0 = θ`): the `ℝ³` factor of the core
model is indices `1,2,3` (`λ¹, λ², λ³`), the `Y` factor indices `0,4,5,6`. Sign conventions of
`W_i` relative to `stdPhi` are fixed by the Atiyah–Hitchin construction (AH4); this file only *uses* them.

Vocabulary added here: the normalised volume `normVol` of `g_φ`
(`TauCeti.riemannianVolume` of `WithMetric (formMetric D)`), the projections `tProj`, `wProj`, the
core reading `coreReading`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Metric Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Models

open Existence Assembly Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### Flat models (types (ii)–(v)) -/

/-- An allowed map `p ↦ A p + b` of a flat model (`A` a linear isometry fixing `φ₀`). -/
structure AllowedMap where
  A : E7 ≃ₗᵢ[ℝ] E7
  b : E7
  fix_phi : pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) stdPhi = stdPhi

/-- The map `p ↦ A p + b`. -/
noncomputable def AllowedMap.toFun (g : AllowedMap) (p : E7) : E7 := g.A p + g.b

/-- **Flat model** (types (ii)–(v) of the models assumption). -/
structure FlatModel where
  /-- The components of the deleted set `L`. -/
  comps : Set (AffineSubspace ℝ E7)
  comps_nonempty : comps.Nonempty
  /-- Translation directions `ℝ^{7−n}` (`n ∈ {4, 6}`). -/
  V : Submodule ℝ E7
  /-- Codimension `≥ 2`. -/
  codim : ∀ P ∈ comps, Module.finrank ℝ P.direction + 2 ≤ 7
  /-- `L` is invariant under the translations `V`. -/
  transl : ∀ P ∈ comps, V ≤ P.direction
  /-- Local finiteness: every unit ball meets at most `N₀` components. -/
  N₀ : ℕ
  locFin : ∀ x : E7, {P ∈ comps | ((P : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
    {P ∈ comps | ((P : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ N₀
  /-- The cap `d₀ ≥ 1` of the weight in type (v) (`none` in types (ii)–(iv)). -/
  cap : Option ℝ
  cap_ge : ∀ d ∈ cap, 1 ≤ d
  /-- The allowed maps. -/
  allowed : Set AllowedMap
  /-- Allowed maps preserve `L`. -/
  allowed_L : ∀ g ∈ allowed, g.toFun '' (⋃ P ∈ comps, (P : Set E7)) = ⋃ P ∈ comps, (P : Set E7)
  /-- Every translation by `V` is allowed. -/
  transl_allowed : ∀ v ∈ V, ∃ g ∈ allowed, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = v
  /-- Type (v): no non-zero vector is fixed by all linear parts. -/
  noFixed : cap.isSome → ∀ u : E7, (∀ g ∈ allowed, g.A u = u) → u = 0

namespace FlatModel

variable (m : FlatModel)

/-- The deleted set `L`. -/
noncomputable def L : Set E7 := ⋃ P ∈ m.comps, (P : Set E7)

/-- The weight `d∞ = dist(·, L)`, capped by `d₀` in type (v). -/
noncomputable def dInf (p : E7) : ℝ :=
  match m.cap with
  | none => infDist p m.L
  | some d => min (infDist p m.L) d

/-- Admissible chart centres at size `R`: `|v| ≤ R`, `dist(v, L) ≥ 1/R`. -/
noncomputable def Adm (R : ℝ) : Set E7 := {v | ‖v‖ ≤ R ∧ 1 / R ≤ infDist v m.L}

/-- Chart radius at `v`: `min(1, dist(v, L)/2)`. -/
noncomputable def rad (v : E7) : ℝ := min 1 (infDist v m.L / 2)

end FlatModel

/-- **The flat approximation clause** at `x ∈ M` (`s = ρ(x)`), with size `R` and error `ε`, Hölder
exponent `α`, kernel forms `κ`, invariant basis `kb` and covering radius function `K`:
a family of smooth charts `Ψ v : E7 → M` (one per admissible centre) with
* (B1') `‖s⁻³ Ψ_v^*φ − φ₀‖_{C^{1,α}(B(v, rad v))} ≤ ε` and `|ρ∘Ψ_v / s − d∞| ≤ ε` there;
* (B2') `Ψ_0(0) = x` (and `0` is admissible);
* (B3') every coincidence `Ψ_v p = Ψ_w q` (`p ∈ B(v, rad v/2)`, `q ∈ B(w, rad w/2)`) comes from an allowed
  map: a transition `τ` with `τ p = q`, `Ψ_w ∘ τ = Ψ_v` on `B(p, min(rad v, rad w)/4)`, `‖τ − g‖_{C²} ≤ ε`
  (domain localised at `p`, as in (A4): on all of `B(v, rad v/2)` the identity cannot hold for
  any family of ball charts);
* (B4') every allowed map `g` with `g v` admissible and `|g v − v| ≤ R` is realised by such a `τ`;
* (K) type (v) only: `‖s⁻³ Ψ_v^*κ_a − kb_a‖_{C¹(B(v, rad v))} ≤ ε` (the approximate-kernel assumption, (c)) and the images
  `Ψ_v(B(v, rad v/2))`, `|v| ≤ K σ · d`, cover `{ρ ≥ σ L_b}` for `σ ∈ (0,1]`, `K σ · d ≤ R`, `d` the cap of `m`
  (radius scaled by the cap: with a cap-independent radius the clause is unsatisfiable for the
  concrete family)
  (the approximate-kernel assumption, (b)). -/
def FlatApprox (D : G2Datum) (α : ℝ≥0) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (kb : Fin 7 → Alt 3) (K : ℝ → ℝ) (x : D.M) (m : FlatModel) (R ε : ℝ) : Prop :=
  ∃ Ψ : E7 → E7 → D.M,
    (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) ∧
    -- (B1')
    (∀ v ∈ m.Adm R,
      holderENormOn 1 α (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) D.φ p - stdPhi) ≤ ENNReal.ofReal ε ∧
        ∀ p ∈ ball v (m.rad v), |D.ρ (Ψ v p) / D.ρ x - m.dInf p| ≤ ε) ∧
    -- (B2')
    ((0 : E7) ∈ m.Adm R ∧ Ψ 0 0 = x) ∧
    -- (B3')
    (∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), ∀ q ∈ ball w (m.rad w / 2),
      Ψ v p = Ψ w q → ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
        (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), Ψ w (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε) ∧
    -- (B4')
    (∀ v ∈ m.Adm R, ∀ g ∈ m.allowed, g.toFun v ∈ m.Adm R → ‖g.toFun v - v‖ ≤ R →
      ∃ τ : E7 → E7, (∀ p' ∈ ball v (m.rad v / 2), Ψ (g.toFun v) (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball v (m.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε) ∧
    -- (K) type (v): kernel forms and covering
    (m.cap.isSome →
      (∀ v ∈ m.Adm R, ∀ a, holderENormOn 1 0 (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) (κ a) p - kb a) ≤ ENNReal.ofReal ε) ∧
      ∀ d ∈ m.cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, K σ * d ≤ R → ∀ z : D.M, σ * D.Lb ≤ D.ρ z →
        ∃ v ∈ m.Adm R, ‖v‖ ≤ K σ * d ∧ z ∈ Ψ v '' ball v (m.rad v / 2))

/-! ### Core models (type (i)) -/

/-- The `ℝ³`-coordinates `(p¹, p², p³)` of `p ∈ E7`. -/
noncomputable def tProj : E7 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap ∘ₗ
      LinearMap.pi fun j : Fin 3 ↦ (E7.coord (![1, 2, 3] j)).toLinearMap)

/-- The `Y`-coordinates `(p⁰, p⁴, p⁵, p⁶)` of `p ∈ E7`. -/
noncomputable def wProj : E7 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    (((EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearMap ∘ₗ
      LinearMap.pi fun j : Fin 4 ↦ (E7.coord (![0, 4, 5, 6] j)).toLinearMap) : E7 →ₗ[ℝ] _)

/-- **Core model** (type (i)): the Atiyah–Hitchin package, the scale `κ = g_s/s ∈ (0,1]`, and a
bounded-geometry atlas `chartY y : E4 → Y` with `chartY y 0 = y` (the atlas is data; it may be used that it consists of smooth local diffeomorphisms at `0`). -/
structure CoreModel (AH : AtiyahHitchinData) where
  κ : ℝ
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  chartY : AH.Y → E4 → AH.Y
  chartY_smooth : ∀ y, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (chartY y)
  chartY_zero : ∀ y, chartY y 0 = y
  chartY_inv : ∀ y, (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) 0).IsInvertible

/-- The product structure `φ_prod = dt¹²³ + Σ_i dtⁱ ∧ κ² Wᵢ` of `ℝ³ × (Y, κ²g_Y)` read through the
chart `p ↦ (t₀ + tProj p, chartY y (wProj p))`, at `p` (indices `t¹,t²,t³ = 1,2,3`). -/
noncomputable def coreReading {AH : AtiyahHitchinData} (m : CoreModel AH) (y : AH.Y) (p : E7) :
    Alt 3 :=
  elemForm ![1, 2, 3] + ∑ i : Fin 3, (m.κ ^ 2) • ContinuousAlternatingMap.wedge
    (elemForm (k := 1) ![![1, 2, 3] i])
    (((AH.W i).val (m.chartY y (wProj p))).compContinuousLinearMap
      ((mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p)).comp wProj))

/-- **The core approximation clause** at `x` with size `R` and error `ε`: a map
`Ψ : ℝ³ × Y → M` (the covering `(t, y) ↦ [n_x exp(s t), y]` of the core, scaled) with base point
`Ψ(0, y₀) = x`, `r_Y(y₀) ≤ R`, such that for `|t₀| ≤ R`, `r_Y(y) ≤ R`, in the chart
`Φ p = Ψ(t₀ + tProj p, chartY y (wProj p))` on `B(0, 1/2)`:
`‖s⁻³Φ^*φ − coreReading‖_{C^{1,α}} ≤ ε` and `|ρ∘Φ/s − κ max(r_Y, 1)| ≤ ε`.
(No transition clause: transitions are the identity of `ℝ³ × Y`.) -/
def CoreApprox (D : G2Datum) (α : ℝ≥0) (AH : AtiyahHitchinData) (x : D.M) (m : CoreModel AH)
    (R ε : ℝ) : Prop :=
  ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M) (y₀ : AH.Y), Ψ 0 y₀ = x ∧ AH.r y₀ ≤ R ∧
    ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : AH.Y, AH.r y ≤ R →
      let Φ : E7 → D.M := fun p ↦ Ψ (t₀ + tProj p) (m.chartY y (wProj p))
      ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧
      holderENormOn 1 α (ball 0 (1 / 2))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p - coreReading m y p) ≤ ENNReal.ofReal ε ∧
      ∀ p ∈ ball (0 : E7) (1 / 2),
        |D.ρ (Φ p) / D.ρ x - m.κ * max (AH.r (m.chartY y (wProj p))) 1| ≤ ε

/-- **The models assumption, final form (uniform approximation).** There are `R i → ∞`, `ε i → 0` such that every
point of every member has a flat or a core model approximated to error `ε i` at size `R i`
(kernel forms `κ`, invariant basis `kb`, covering function `K` enter only the type-(v) clause). -/
def HModelsApprox (D : ℕ → G2Datum) (α : ℝ≥0) (AH : AtiyahHitchinData)
    (κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3) (kb : Fin 7 → Alt 3) (K : ℝ → ℝ) :
    Prop :=
  ∃ R ε : ℕ → ℝ, Tendsto R atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ i (x : (D i).M),
      (∃ m : FlatModel, FlatApprox (D i) α (κ i) kb K x m (R i) (ε i)) ∨
      (∃ m : CoreModel AH, CoreApprox (D i) α AH x m (R i) (ε i))

/-! ### Measure, the approximate-kernel and reduced-operator assumptions -/

/-- The normalised Riemannian volume `μ = vol_{g_φ}/Vol` (on the copy `WithMetric g_φ`). -/
noncomputable def normVol (D : G2Datum) : Measure (TauCeti.WithMetric (formMetric D)) :=
  (TauCeti.riemannianVolume 𝓘₇ (TauCeti.WithMetric (formMetric D)) Set.univ)⁻¹ •
    TauCeti.riemannianVolume 𝓘₇ (TauCeti.WithMetric (formMetric D))

/-- `4 + 3 = 7`, for the Hodge star `Λ⁴ → Λ³`. -/
theorem four_add_three : 4 + 3 = Module.finrank ℝ E7 := by
  rw [Nat.add_comm]; exact three_add_four

/-- **The approximate-kernel assumption** ((a), (d); (b), (c) are the clause (K) of `FlatApprox`) for kernel forms `κ`:
`κ_a` smooth with `‖κ_a‖_{C^{1,α}_0} ≤ C₁` (in the atlas `G`), (a) `μ{ρ ≤ σL_b} ≤ C₁σ²`, (d)
`∫ |dκ_a|_{g_φ} w_δ dμ ≤ C₁|τ₀|`. -/
structure HKernel (D : ℕ → G2Datum) (α : ℝ≥0) (G : HGeometry D α) (δ : ℝ)
    (κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3) : Prop where
  smooth : ∀ i a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ i a)
  C₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    (∀ i a, (G.atlas i).weightedNorm 1 0 0 (κ i a) ≤ ENNReal.ofReal C₁) ∧
    (∀ i, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      normVol (D i) {z | (D i).ρ z.ofWithMetric ≤ σ * (D i).Lb} ≤ ENNReal.ofReal (C₁ * σ ^ 2)) ∧
    (∀ i a, ∫⁻ z, ENNReal.ofReal (formNorm ((D i).φ z.ofWithMetric)
        (atPoint (k := 4) (TauCeti.mextDeriv (κ i a)) z.ofWithMetric) * (D i).w δ z.ofWithMetric)
        ∂normVol (D i) ≤ ENNReal.ofReal (C₁ * |(D i).τ₀|))

/-- **The reduced-operator assumption**: an invertible `7 × 7` matrix `𝖬` (`Mr`) (independent of `i`) and `ε₃ → 0` with
`∫ |∗_φ P κ_a − τ₀ Σ_b Mr_ab κ_b|_{g_φ} w_δ dμ ≤ ε₃ |τ₀|`. -/
structure HReduced (D : ℕ → G2Datum) (δ : ℝ) (κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3) :
    Prop where
  matrix : ∃ (Mr : Matrix (Fin 7) (Fin 7) ℝ) (ε₃ : ℕ → ℝ), IsUnit Mr.det ∧
    Tendsto ε₃ atTop (𝓝 0) ∧
    ∀ i a, ∫⁻ z, ENNReal.ofReal (formNorm ((D i).φ z.ofWithMetric)
        (starφ ((D i).φ z.ofWithMetric) four_add_three (atPoint (k := 4) ((D i).P (κ i a)) z.ofWithMetric) -
          (D i).τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ i b) z.ofWithMetric) * (D i).w δ z.ofWithMetric)
        ∂normVol (D i) ≤ ENNReal.ofReal (ε₃ i * |(D i).τ₀|)

end Models
end EinsteinSmallDiameter
