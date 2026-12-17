import EinsteinSmallDiameter.Approx.AtlasModelsSplit
import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Approx.PointRefChartsBase
import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Definitions of the atlas chart families

Definitions: `GoodScaleChart`,
`ChartFam`, `Subordinate`, `atlas_of_chartFams`, `CoverClause3`, `KernelClause`. The explicit chart
families of one member, as raw maps `E8 × E7 → M` (`E8 = ℝ⁸` parameters) with compact parameter sets, cut off by
smooth squashes so that they are smooth on ALL of `E8 × E7` (`ChartFam.smooth` is global):

* **bulk** (centres `r ≥ 3r_c/2`): `bulkPsi` = `bulkMap ∘ bulkChartUp`, where `bulkChartUp p₀ s v` = rotate by
  `s v⁰/g_s` the time-1 flow of the horizontal lift `hLift (s v_H)` from `p₀` (`hFlow`, Tau Ceti `flowOf`). The bulk cover
  is an abstract circle bundle with only LOCAL sections, while a chart of scale `ρ ≤ L_b` wraps around the base and the
  fibre many times: horizontal flows give the needed big smooth lifts (radial/exponential gauge). Pieces `BulkPiece`
  (reference point `p₀`, parameter box) with the conservative validity `BulkPieceOK`.
* **core end** (centres `3R/2 ≤ r ≤ 3r_c/2`): `coreEndPsi` = `coreMap F ∘ endChartU` — literally the unwrapped Gibbons–Hawking chart `PointRefChartsBase.endChartU` of the
  shell block (north/south Hopf section `ghHopf`, circle angle `ψ/4`, `Q₈` quotient: the loop is `ψ ∈ [0, 2π]`), with
  squashed parameters.
* **core compact** (centres `r ≤ 3R/2`): `coreCptPsi` = `coreMap F ∘ (N-translation × Y-chart)`, the `Y`-chart a reference
  chart `extChartAt yc` normalised by a linear map, with quantitative bounds in `CoreCptPieceOK` (arbitrary charts of
  the smooth structure have no uniform bounds).

The parameter of every family is `q ∈ E8`; the parameter set `…Kp` fixes the scale coordinate `q 7` to `ρ` of the centre.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The per-chart clauses of `ScaleAtlas` for a chart `Φ` centred at `x`. -/
structure GoodScaleChart (D : G2Datum) (c₀ C₀ : ℝ) (α : ℝ≥0) (x : D.M) (Φ : E7 → D.M) : Prop where
  smooth : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ
  zero : Φ 0 = x
  isInvertible : ∀ p ∈ ball (0 : E7) c₀, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible
  form_bound : holderENormOn 2 α (ball 0 c₀) (fun p => (D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p) ≤
    ENNReal.ofReal C₀
  metric_equiv : ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7,
    C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p) v‖ ^ 2 ∧
    ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p) v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2
  rho_compare : ∀ p ∈ ball (0 : E7) c₀, D.ρ x / 2 ≤ D.ρ (Φ p) ∧ D.ρ (Φ p) ≤ 2 * D.ρ x

/-- A parametrised family of good charts of one member (parameter space `ℝ^d`, compact parameter set). -/
structure ChartFam (D : G2Datum) (c₀ C₀ : ℝ) (α : ℝ≥0) (d : ℕ) where
  Ψ : EuclideanSpace ℝ (Fin d) × E7 → D.M
  Kp : Set (EuclideanSpace ℝ (Fin d))
  compact : IsCompact Kp
  smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × E7) 𝓘₇ ∞ Ψ
  good : ∀ q ∈ Kp, GoodScaleChart D c₀ C₀ α (Ψ (q, 0)) (fun v ↦ Ψ (q, v))

/-- An atlas all of whose charts are family charts. -/
def Subordinate {D : G2Datum} {c₀ C₀ c₀' C₀' : ℝ} {α α' : ℝ≥0} {d : ℕ} {ι : Type} (fam : ι → ChartFam D c₀ C₀ α d)
    (A : ScaleAtlas D c₀' C₀' α') : Prop :=
  ∀ x, ∃ l, ∃ q ∈ (fam l).Kp, A.chart x = fun v ↦ (fam l).Ψ (q, v)

/-- **Gluing**: families covering all centres (with a per-chart property `Q`) give a scale atlas with
`ParamAtlas`, subordinate to the families, all of whose charts satisfy `Q`. -/
theorem atlas_of_chartFams {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} {d : ℕ} {ι : Type} [Fintype ι]
    (fam : ι → ChartFam D c₀ C₀ α d)
    (Q : D.M → (E7 → D.M) → Prop)
    (hcov : ∀ x, ∃ l, ∃ q ∈ (fam l).Kp, (fam l).Ψ (q, 0) = x ∧ Q x (fun v ↦ (fam l).Ψ (q, v))) :
    ∃ A : ScaleAtlas D c₀ C₀ α, ParamAtlas A ∧ Subordinate fam A ∧ ∀ x, Q x (A.chart x) := by
  choose l q hq h0 hQ using hcov
  have hg : ∀ x, GoodScaleChart D c₀ C₀ α x (fun v ↦ (fam (l x)).Ψ (q x, v)) := fun x ↦ by
    have h := (fam (l x)).good (q x) (hq x)
    rw [h0 x] at h
    exact h
  refine ⟨{ chart := fun x v ↦ (fam (l x)).Ψ (q x, v)
            smooth := fun x ↦ (hg x).smooth
            chart_zero := fun x ↦ (hg x).zero
            isInvertible := fun x ↦ (hg x).isInvertible
            form_bound := fun x ↦ (hg x).form_bound
            metric_equiv := fun x ↦ (hg x).metric_equiv
            rho_compare := fun x ↦ (hg x).rho_compare }, ?_, fun x ↦ ⟨l x, q x, hq x, rfl⟩, hQ⟩
  refine ⟨d, Fintype.card ι, fun l ↦ (fam ((Fintype.equivFin ι).symm l)).Ψ, ⋃ l, (fam l).Kp,
    isCompact_iUnion fun l ↦ (fam l).compact, fun l ↦ (fam _).smooth, fun x ↦ ⟨Fintype.equivFin ι (l x), q x,
      Set.mem_iUnion.2 ⟨l x, hq x⟩, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]

variable {Is : ℕ → ConstructionInput}

/-- The clause of `CoverAtlas3` for one chart `Ψx` centred at `x` (member `k`, radius `c₀`, constant `A₀`). -/
def CoverClause3 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (c₀ A₀ : ℝ) (x : (Sf.datum hI k).M)
    (Ψx : E7 → (Sf.datum hI k).M) : Prop :=
  (∃ Φ : E7 → BulkCover (Is (k + Sf.N₀)).D, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
      Ψx = Sf.bulkMapD hI k ∘ Φ ∧
      (∀ p ∈ ball (0 : E7) c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) ∧
      holderENormOn 3 0 (ball 0 c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ ∧
      ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) ∨
    (∃ (F : Fam) (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧ Ψx = Sf.coreMapD hI k F ∘ Φ ∧
      CoreRegion hI Sf k c₀ Φ ∧
      (∀ p ∈ ball (0 : E7) c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) ∧
      holderENormOn 3 0 (ball 0 c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ ∧
      ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2)

/-- The clause of `KernelAtlas` for one chart. -/
def KernelClause (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (c₀ A₁ : ℝ) (x : (Sf.datum hI k).M)
    (Ψx : E7 → (Sf.datum hI k).M) : Prop :=
  (∀ p ∈ ball (0 : E7) c₀, (Sf.datum hI k).r (Ψx p) ≤ 2 * (Is (k + Sf.N₀)).P.R) ∨
    (∃ Φ : E7 → BulkCover (Is (k + Sf.N₀)).D, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
      (∀ p ∈ ball (0 : E7) c₀, Ψx p = Sf.bulkMapD hI k (Φ p)) ∧
      holderENormOn 2 0 (ball 0 c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ •
        chartReading Φ (thetaCover (Is (k + Sf.N₀)).D).val p) ≤ ENNReal.ofReal A₁ ∧
      (∀ i : Fin 6, holderENormOn 2 0 (ball 0 c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ •
        chartReading Φ (coframeCover (Is (k + Sf.N₀)).D i) p) ≤ ENNReal.ofReal A₁) ∧
      holderENormOn 2 0 (ball 0 c₀) (fun p ↦ cutoff (rmin (Is (k + Sf.N₀)).P.L2
        (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ p)) /
          (2 * (Is (k + Sf.N₀)).P.R))) ≤ ENNReal.ofReal A₁)


/-! ### Squashes and coordinates -/

/-- The parameter space `ℝ⁸` of all chart families. -/
abbrev E8 : Type := EuclideanSpace ℝ (Fin 8)

/-- Smooth squash: `v ↦ χ(2 − ‖v‖²/r²)·v` (`χ = smoothTransition`); the identity on `closedBall 0 r`, values in
`closedBall 0 (√2 r)`. -/
noncomputable def sqBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) (v : E) : E :=
  Real.smoothTransition (2 - ‖v‖ ^ 2 / r ^ 2) • v

/-- Smooth squash of a real number towards `[a, b]`: the identity on `[a, b]`, values within `(√2 − 1)(b − a)/2` of it. -/
noncomputable def sqIcc (a b s : ℝ) : ℝ := (a + b) / 2 + sqBall ((b - a) / 2) (s - (a + b) / 2)

/-- The coordinates `0..5` of `q ∈ ℝ⁸`. -/
noncomputable def q06 (q : E8) : E6 := WithLp.toLp 2 (fun a : Fin 6 ↦ q (Fin.castLE (by omega) a))

/-- The coordinates `0..2` of `q ∈ ℝ⁸`. -/
noncomputable def q03 (q : E8) : E3 := WithLp.toLp 2 (fun a : Fin 3 ↦ q (Fin.castLE (by omega) a))

/-- The coordinates `3..5` of `q ∈ ℝ⁸`. -/
noncomputable def q36 (q : E8) : E3 := WithLp.toLp 2 (fun a : Fin 3 ↦ q ⟨a.1 + 3, by omega⟩)

/-- The coordinates `3..6` of `q ∈ ℝ⁸`, as a vector of `E4`. -/
noncomputable def q37 (q : E8) : E4 :=
  (WithLp.toLp 2 (fun a : Fin 4 ↦ q ⟨a.1 + 3, by omega⟩) : EuclideanSpace ℝ (Fin 4))

/-- The coordinates `1..6` of `v ∈ ℝ⁷` (the horizontal part of a bulk chart vector). -/
noncomputable def v16 (v : E7) : E6 := WithLp.toLp 2 (fun a : Fin 6 ↦ E7.coord a.succ v)

/-- The coordinates `0..2` of `v ∈ ℝ⁷` (the `N`-part of a core chart vector). -/
noncomputable def v03 (v : E7) : E3 := WithLp.toLp 2 (fun a : Fin 3 ↦ E7.coord (Fin.castLE (by omega) a) v)

/-- The coordinates `3..5` of `v ∈ ℝ⁷` (the `x`-part of a core end chart vector). -/
noncomputable def v36 (v : E7) : E3 := WithLp.toLp 2 (fun a : Fin 3 ↦ E7.coord ⟨a.1 + 3, by omega⟩ v)

/-- The coordinates `3..6` of `v ∈ ℝ⁷` (the `Y`-part of a core compact chart vector). -/
noncomputable def v37 (v : E7) : E4 :=
  (WithLp.toLp 2 (fun a : Fin 4 ↦ E7.coord ⟨a.1 + 3, by omega⟩ v) : EuclideanSpace ℝ (Fin 4))

/-- `ρ` of a member, written through the input: `min(max(r_M, g_s), L_b)` (defeq to `(S.datum …).ρ`). -/
noncomputable def rhoI (I : ConstructionInput) (x : I.sevenManifold.M) : ℝ :=
  min (max (I.rM x) I.P.gs) (Scales.Lb I.P)

/-! ### Bulk family -/

/-- The horizontal lift at `p` of the coframe vector `w`: the tangent vector with `θ̃ = 0`, `eᵃ = wᵃ`
(`cofr I p` is invertible, `bt_cofr_iso`; `ContinuousLinearMap.inverse` is the inverse there). -/
noncomputable def hLift (I : ConstructionInput) (w : E6) (p : BulkCover I.D) : E7 :=
  (BulkTorsion.cofr I p).inverse (E7.ofFun (Fin.cons 0 (fun a : Fin 6 ↦ w a)))

/-- The parametric horizontal flow: the time-`1` flow of `hLift w` from `p`, computed as the flow of the vertical field
`(0, hLift w p)` on `E6 × BulkCover` (Tau Ceti `flowOf`; junk outside the flow domain). -/
noncomputable def hFlow (I : ConstructionInput) (w : E6) (p : BulkCover I.D) : BulkCover I.D :=
  (TauCeti.flowOf (I := 𝓘(ℝ, E6).prod 𝓘₇)
    (fun z : E6 × BulkCover I.D ↦ (((0 : E6), hLift I z.1 z.2) : E6 × E7)) 1 (w, p)).2

/-- The circle action on the bulk cover (`rTot` is `rot`-invariant). -/
noncomputable def rotB (I : ConstructionInput) (t : ℝ) (p : BulkCover I.D) : BulkCover I.D :=
  ⟨I.D.rot t p.1, by
    show I.P.R < rTot I.D (I.D.rot t p.1)
    unfold rTot
    rw [I.D.proj_rot]
    exact p.2⟩

/-- The bulk chart upstairs at `p₀`, scale `s`: `v ↦ rot(s v⁰/g_s) · hFlow(s v_H)(p₀)` (coframe-length `s|v|` to first
order: `θ̃(ξ) = g_s`, `eᵃ(hLift w) = wᵃ`). -/
noncomputable def bulkChartUp (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (v : E7) : BulkCover I.D :=
  rotB I (s * E7.coord 0 v / I.P.gs) (hFlow I (s • v16 v) p₀)

/-- Data of a bulk piece: reference point `p₀`, box radius `δ` of the horizontal offset (coframe units), scale
interval `[s₁, s₂]`. -/
structure BulkPiece (I : ConstructionInput) where
  p₀ : BulkCover I.D
  δ : ℝ
  s₁ : ℝ
  s₂ : ℝ

/-- Conservative validity of a bulk piece for the chart radius `c₀`: positive sizes, `s₁ < s₂ ≤ 2s₁`, and a margin
`r_c + 8(δ + 2c₀s₂) ≤ rmin(π p₀)` (all squashed flows, also those of the raw charts on `B(0, 2c₀)`, move the base point by
a coframe distance `≤ 1.5δ + 2.25c₀s₂ ≤ 2(δ + 2c₀s₂)`, and `rmin` is `2`-Lipschitz for the coframe metric: `RminLip7.rml_rmin_lip_free`, hypothesis `m̃ℓ ≤ 1/10` automatic since `ℓ ≤ rmin/4` and `m̃ rmin ≤ 9/32`).
(Here `s₁ < s₂` is required: for `s₁ = s₂` the squash `sqIcc s₁ s₂` is the identity, the scale is
unbounded and `bulkPsi_smooth` is false.) -/
def BulkPieceOK (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) : Prop :=
  0 < c₀ ∧ 0 < B.δ ∧ 0 < B.s₁ ∧ B.s₁ < B.s₂ ∧ B.s₂ ≤ 2 * B.s₁ ∧
    Scales.rc I.P + 8 * (B.δ + 2 * c₀ * B.s₂) ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀)

/-- The centre upstairs of the parameter `q`: `rot(q₆) · hFlow(q₀..₅)(p₀)` (squashed into the piece's box). -/
noncomputable def bulkCentre (I : ConstructionInput) (B : BulkPiece I) (q : E8) : BulkCover I.D :=
  rotB I (sqIcc 0 (2 * Real.pi) (q 6)) (hFlow I (sqBall B.δ (q06 q)) B.p₀)

/-- **The bulk chart family** of a piece: `Ψ(q, v) = bulkMap(bulkChartUp(centre q, s̃, ṽ))`, `s̃ = sqIcc s₁ s₂ q₇`,
`ṽ = sqBall c₀ v`. -/
noncomputable def bulkPsi (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (q : E8) (v : E7) :
    I.sevenManifold.M :=
  bulkMap I (bulkChartUp I (bulkCentre I B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ v))

/-- The parameter set of a bulk piece: box, angle in `[0, 2π]`, scale `q₇ = ρ(centre)` in `[s₁, s₂]`. -/
def bulkKp (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) : Set E8 :=
  {q | ‖q06 q‖ ≤ B.δ ∧ q 6 ∈ Set.Icc 0 (2 * Real.pi) ∧ q 7 ∈ Set.Icc B.s₁ B.s₂ ∧
    q 7 = rhoI I (bulkPsi I c₀ B q 0)}

/-! ### Core families -/

/-- The group law of `N_σ` in the coordinates `(n¹, n², n³)`: `(a·b)¹ = a¹ + b¹ + a²b³` (restriction of `mul_y1`). -/
noncomputable def nMul (a b : E3) : E3 := WithLp.toLp 2 ![a 0 + b 0 + a 1 * b 2, a 1 + b 1, a 2 + b 2]

/-- The `N`-point of a chart vector at scale `s`: `(s v⁰/L_T, s v¹/L₂, s v²/L₃)` (so that `λ` has length `s|v_N|`
to first order). -/
noncomputable def nScale (P : Params) (s : ℝ) (u : E3) : E3 :=
  WithLp.toLp 2 ![s * u 0 / P.LT, s * u 1 / P.L2, s * u 2 / P.L3]

/- The core end family uses `PointRefChartsBase.endChartU` (with `ghHopf`, `ghZ`). -/

/-- A point of `E3 × Y` as a point of the core cover (junk `d` outside; the families only use points inside). -/
noncomputable def toCoreCover (I : ConstructionInput) (d : CoreCover I.P I.AH) (y : E3 × I.AH.Y) :
    CoreCover I.P I.AH :=
  open Classical in if h : y ∈ coreCoverOpens I.P I.AH then ⟨y, h⟩ else d

/-- Data of a core end piece: family `F`, section `north`, centres `nc` (of the `N`-box) and `xc` (of the `x`-box),
radii `δn`, `δx`, scale interval `[s₁, s₂]`, junk point `d`. -/
structure CoreEndPiece (I : ConstructionInput) where
  F : Fam
  north : Bool
  nc : E3
  xc : E3
  δn : ℝ
  δx : ℝ
  s₁ : ℝ
  s₂ : ℝ
  d : CoreCover I.P I.AH

/-- The `x`-ball reached by the squashed charts of a core end piece and by their raw charts on `B(0, 2c₀)`
(radius `2δx + c₀s₂/g_s`: the squashed centre offset is `≤ 1.5δx`, the chart offset `ghκ s̃·|w| ≤ (1.125s₂/(8g_s))·2c₀`). -/
noncomputable def CoreEndPiece.xBall {I : ConstructionInput} (c₀ : ℝ) (B : CoreEndPiece I) : Set E3 :=
  closedBall B.xc (2 * B.δx + c₀ * B.s₂ / I.P.gs)

/-- Validity of a core end piece positive sizes,
`s₁ < s₂ ≤ 2s₁` (for `s₁ = s₂` the scale squash is the identity and the family is not smooth), `2r_c ≤ r₁` (true in the
family, `r₁ = L_T/4`; for a general input only `r₁ ≤ L_T/4` is known, and the second region must lie in the core cover), and
on the `x`-ball reached by the squashed charts: inside the end `|x| > R₁(AH)`, with the margin `5R/4 ≤ g_s|x|` (uniform
constants: `|x| ≥ (5/4)R₁'` with `R₁' = R/g_s > R₁` fixed in the family; it also gives `r > R` on the chart balls, needed by
the kernel clause, and `|x| > R₁'` on the unit ball of the raw `endChartU` at every parameter centre), away from the Dirac
string (`|x| ± x³ ≥ |x|/2`), and in one of the two regions of `CoreRegion` (`g_s|x| < r_c`, or `r_c/2 ≤ g_s|x| ≤ 7r_c/4`). -/
def CoreEndPieceOK (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) : Prop :=
  0 < c₀ ∧ 0 < B.δn ∧ 0 < B.δx ∧ 0 < B.s₁ ∧ B.s₁ < B.s₂ ∧ B.s₂ ≤ 2 * B.s₁ ∧ 2 * Scales.rc I.P ≤ I.P.r1 ∧
    (∀ x ∈ B.xBall c₀, I.AH.R₁ < ‖x‖ ∧ 5 * I.P.R / 4 ≤ I.P.gs * ‖x‖ ∧
      ‖x‖ / 2 ≤ ‖x‖ + (if B.north then x 2 else -x 2)) ∧
    ((∀ x ∈ B.xBall c₀, I.P.gs * ‖x‖ < Scales.rc I.P) ∨
      (∀ x ∈ B.xBall c₀, Scales.rc I.P / 2 ≤ I.P.gs * ‖x‖ ∧ I.P.gs * ‖x‖ ≤ 7 * Scales.rc I.P / 4))

/-- **The core end chart family** (the shell block's unwrapped chart `endChartU`, squashed):
`Ψ(q, v) = coreMap F (endChartU (nc + ñ₀) north (xc + x̃₀) ψ̃₀ s̃ (sqBall c₀ v))`, i.e.
`v ↦ (ñ₀ · s̃Λ⁻¹tProj ṽ, endMap(ghZ(x̃₀ + (s̃/(8g_s))(ṽ⁴, ṽ⁵, ṽ⁶), ψ̃₀ + (s̃/(8g_s))ṽ⁰)))` (tilde: squashed; coordinates
as in L2's `coreReading`: `N` = coordinates `1, 2, 3`, circle = coordinate `0`). -/
noncomputable def coreEndPsi (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (q : E8) (v : E7) :
    I.sevenManifold.M :=
  coreMap I B.F (toCoreCover I B.d
    (endChartU I.P I.AH (B.nc + sqBall B.δn (q03 q)) B.north (B.xc + sqBall B.δx (q36 q))
      (sqIcc 0 (2 * Real.pi) (q 6)) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ v)))

/-- The centres of the raw end charts used by the atlas (variant of `GHPt` with the atlas' lower radius `5R/4 ≤ g_s|x₀|`
instead of `2R₁ < |x₀|`, upper radius `7r_c/4`, and the Dirac margin `|x₀| ± x₀³ ≥ |x₀|/2`). -/
def AEndPt (I : ConstructionInput) (north : Bool) (x₀ : E3) (s : ℝ) : Prop :=
  0 < s ∧ s ≤ I.P.gs * ‖x₀‖ ∧ 5 * I.P.R / 4 ≤ I.P.gs * ‖x₀‖ ∧ I.P.gs * ‖x₀‖ ≤ 7 * Scales.rc I.P / 4 ∧
    I.AH.R₁ < ‖x₀‖ ∧ ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2)

/-- The parameter set of a core end piece. -/
def coreEndKp (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) : Set E8 :=
  {q | ‖q03 q‖ ≤ B.δn ∧ ‖q36 q‖ ≤ B.δx ∧ q 6 ∈ Set.Icc 0 (2 * Real.pi) ∧ q 7 ∈ Set.Icc B.s₁ B.s₂ ∧
    q 7 = rhoI I (coreEndPsi I c₀ B q 0)}

/-- Data of a core compact piece: family `F`, reference point `yc` of `Y` (chart `extChartAt yc`), linear normaliser
`A` and centre `zc` in that chart, centre `nc` of the `N`-box, radii `δn`, `δz`, scale interval, junk point. -/
structure CoreCptPiece (I : ConstructionInput) where
  F : Fam
  yc : I.AH.Y
  A : E4 →L[ℝ] E4
  zc : E4
  nc : E3
  δn : ℝ
  δz : ℝ
  s₁ : ℝ
  s₂ : ℝ
  d : CoreCover I.P I.AH

/-- The standard basis vectors of `E4`. -/
noncomputable def basisE4 (a : Fin 4) : E4 := (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 4))

/-- The normalised `Y`-chart of a core compact piece: `z ↦ (extChartAt yc).symm (zc + A z)`. -/
noncomputable def cptChartY (I : ConstructionInput) (B : CoreCptPiece I) (z : E4) : I.AH.Y :=
  (extChartAt 𝓘(ℝ, E4) B.yc).symm (B.zc + B.A z)

/-- The reading of the triple `Wᵢ` in `cptChartY` (coefficients in the standard basis of `E4`). -/
noncomputable def cptWRead (I : ConstructionInput) (B : CoreCptPiece I) (i : Fin 3) (z : E4) : Fin 4 → Fin 4 → ℝ :=
  fun a b ↦ (I.AH.W i).val (cptChartY I B z)
    ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (cptChartY I B) z (basisE4 a),
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (cptChartY I B) z (basisE4 b)]

/-- Validity of a core compact piece with bound `Cy`: positive sizes, `s₂ ≤ 2s₁`, and on the ball `B(0, ϱ)`,
`ϱ = 2δz + 4c₀s₂/g_s`: `zc + A z` in the chart target, in `{g_s r_Y < r_c}` (first region of `CoreRegion`), `½|w|² ≤ g_Y(d cptChartY w) ≤ 2|w|²`, and the
readings of the triple `W` (rough `2`-forms on `Y`) in `cptChartY` have `C³` norm `≤ Cy` (the quantitative data that make
the chart bounds uniform; arbitrary charts of the smooth structure have none). -/
def CoreCptPieceOK0 (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I) : Prop :=
  0 < c₀ ∧ 0 < B.δn ∧ 0 < B.δz ∧ 0 < B.s₁ ∧ B.s₁ ≤ B.s₂ ∧ B.s₂ ≤ 2 * B.s₁ ∧
    ∀ z ∈ closedBall (0 : E4) (2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs),
      B.zc + B.A z ∈ (extChartAt 𝓘(ℝ, E4) B.yc).target ∧
      I.P.gs * I.AH.r (cptChartY I B z) < Scales.rc I.P ∧
      (∀ w : E4, (1 / 2) * ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (cptChartY I B) z w‖ ^ 2 ∧
        ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (cptChartY I B) z w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2) ∧
      ∀ i : Fin 3, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWRead I B i) z‖ ≤ Cy

/-- **Validity of a core compact piece** (the body is
`CoreCptPieceOK0`, on which the proved lemmas of `AtlasCptAux1–4` are stated): `CoreCptPieceOK0` and
* `r_c ≤ r₁` (true in the family, `r₁ = L_T/4 = 2r_c`; for a general input only `r₁ ≤ L_T/4` is known, and
  `toCoreCover` needs `g_s r_Y < r₁` on the chart range);
* `s₁ < s₂` (for `s₁ = s₂` the squash `sqIcc s₁ s₂` is the identity, the scale is unbounded and the chart lemmas the ball
  of `CoreCptPieceOK0`);
* `s₂ ≤ 2R` (every parameter centre then has `ρ ≤ 2R`, i.e. `r_Y ≤ 2R₁'`, `R₁' = R/g_s`, and every chart ball has `Y`-radius
  `≤ √2·2c₀R₁'`: the variation of the only continuous `r_Y` is controlled by compactness of `{r_Y ≤ 2R₁' + 1}` of the
  FIXED package; without it a valid piece may sit far out in the end).
The norms `‖mfderiv … w‖` of `CoreCptPieceOK0` are the Riemannian norms of `T Y` (`RiemannianBundle` instance), so the
metric clause is intrinsic and satisfiable for every package (Gram–Schmidt at the centre, small balls). -/
def CoreCptPieceOK (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I) : Prop :=
  CoreCptPieceOK0 I c₀ Cy B ∧ Scales.rc I.P ≤ I.P.r1 ∧ B.s₁ < B.s₂ ∧ B.s₂ ≤ 2 * I.P.R

/-- **The core compact chart family**: centre `(nc·ñ₀, cptChartY z̃₀)`, chart
`v ↦ (ñ₀ · nScale(s̃ ṽ_N), cptChartY(z̃₀ + (s̃/g_s)ṽ_Y))`. -/
noncomputable def coreCptPsi (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) (q : E8) (v : E7) :
    I.sevenManifold.M :=
  let s := sqIcc B.s₁ B.s₂ (q 7)
  let w := sqBall c₀ v
  coreMap I B.F (toCoreCover I B.d
    (nMul (B.nc + sqBall B.δn (q03 q)) (nScale I.P s (v03 w)),
      cptChartY I B (sqBall B.δz (q37 q) + (s / I.P.gs) • v37 w)))

/-- The parameter set of a core compact piece. -/
def coreCptKp (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) : Set E8 :=
  {q | ‖q03 q‖ ≤ B.δn ∧ ‖q37 q‖ ≤ B.δz ∧ q 7 ∈ Set.Icc B.s₁ B.s₂ ∧ q 7 = rhoI I (coreCptPsi I c₀ B q 0)}

/-! ### Raw charts

Every family chart is `raw ∘ sqBall c₀` for an unsquashed chart `raw` (same formula without the squash of the chart
vector) that is controlled with THREE derivatives on the double ball `B(0, 2c₀)`.
This one record feeds both the scale-atlas clauses (`good_of_rawChart`) and the transitions (A5)
(`transition_of_rawChart`: path lifting through the local diffeomorphism `raw_y` + `ShellReduce.isometry_transfer'`). -/

/-- **A raw chart** of a chart `Φ` centred at `x`, radius `c₀`, constant `A`: `Φ = raw ∘ sqBall c₀`, `raw 0 = x`, `raw` smooth
with invertible differential on `B(0, 2c₀)`, the scaled reading `ρ(x)⁻³ raw^*φ` is `C³` with `C³`-norm `≤ A`, positive, with
metric `≥ A⁻¹·eucl` there, and `ρ(x)/2 ≤ ρ ∘ raw ≤ 2ρ(x)` there. -/
structure RawChart (D : G2Datum) (c₀ A : ℝ) (x : D.M) (Φ raw : E7 → D.M) : Prop where
  eq : ∀ v, Φ v = raw (sqBall c₀ v)
  zero : raw 0 = x
  smooth : ContMDiffOn 𝓘₇ 𝓘₇ ∞ raw (ball 0 (2 * c₀))
  isInvertible : ∀ p ∈ ball (0 : E7) (2 * c₀), (mfderiv 𝓘₇ 𝓘₇ raw p).IsInvertible
  c3 : ContDiffOn ℝ 3 (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) (ball 0 (2 * c₀))
  bound : holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) ≤
    ENNReal.ofReal A
  pos : ∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) ∧
    ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) v‖ ^ 2
  rho : ∀ p ∈ ball (0 : E7) (2 * c₀), D.ρ x / 2 ≤ D.ρ (raw p) ∧ D.ρ (raw p) ≤ 2 * D.ρ x

end Approx
end EinsteinSmallDiameter
