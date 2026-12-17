import EinsteinSmallDiameter.Approx.AtlasModelsLeavesGroup
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.ShellBoundsDefs4

/-!
# Models in threshold form for the concrete family: statement shapes and the generic assembly

* `ModelsStmt hI Sf` — what the atlas lemma `famAtlas_models` needs, phrased with RAW CHARTS of the atlas charts (constant
  `A`) instead of `IsFamChart`, so that it can be a field of `BulkTail` (the tail mechanism;
  `famAtlas_models` is then `isFamChart_raw` + this field).
* `modelS t = t^{-1/4}` — the size of coarse models, FIXED here once for all lemmas (`FlatCharts` is not monotone in the size,
  so the size cannot be combined by a minimum).
* `ModelAt` — the three alternatives of `ModelAmendments.model` at one point with explicit parameters (group
  `typeVGroupStd`, kernel basis `kbStd`).
* `RegionModels … Reg` — the conclusion of a regional lemma: for the points of a region `Reg k t x` (member `k`, threshold
  `t`), `ModelAt` holds for EVERY pair of sequences `(R, ε)` obeying the lemma's growth conditions
  (`modelRlo AH ≤ R ≤ RX`, `ε ≥ εX`, `R ε ≥ Cre`), with parameters `K, η, Nc, Dc, Cu, Ncoarse, Cucoarse, r₂, CA` chosen by the lemma
  AFTER `(R, ε)`. Regions are arbitrary (each regional lemma concludes the full disjunction), so the split into regions
  carries no truth risk; it only divides the work.
* Monotonicity of `FlatCharts` in `K`, of `FlatGood`, `FlatAtlasCompat`, `CoreAtlasCompat`, `GoodCore`, `FlatAt`,
  `ModelAt` in the parameters, `RegionModels.or` / `.mono_reg`, and `RegionModels.toAmend`: a region
  covering everything gives `ModelAmendments` (`R := RX`, `ε k := max (εX k) (max Cre 0 / RX k)`).
* The four regions `RegCore`, `RegNear`, `RegBulkLow`, `RegBulkHigh` (cover: `regions_cover`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-! ### The statement used as a field of `BulkTail` -/

/-- **The models statement for one family** (field `models` of `BulkTail`). For the package `AH` of the family and
kernel forms `κ` with `KernelSpec`: a radius bound `cM > 0` such that for every `c₀ ≤ cM`, every raw-chart constant
`A > 0` and every scale atlas `G` (radius `c₀`) whose charts all have raw charts with constant `A`, there are `K` and
`ModelAmendments` with the explicit type (v) data `kbStd`. (Raw charts are what (A8) uses; `IsFamChart` implies them by
`isFamChart_raw`.) -/
def ModelsStmt (hI : FamilyScales Is) (Sf : SolFamily Is) : Prop :=
  ∀ AH : AtiyahHitchinData, (∀ N, (Is N).AH = AH) →
  ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘₇ (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
  ∃ cM > 0, ∀ c₀ ∈ Set.Ioc 0 cM, ∀ A : ℝ, 0 < A → ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
    (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
    ∃ K : ℝ → ℝ, Nonempty (ModelAmendments (Sf.datum hI) α₀ AH κ kbStd K G)

/-! ### Fixed size of coarse models and the pointwise alternative -/

/-- The size of coarse models, `S(t) = 2 t^{-1/4}` (the coarse errors are `≲ t^{3/8}` with this size).
The factor `2` makes `S t ≥ 2` for `t ≤ 1`;
with `S 1 = 1` the coarse size `min R (S 1) = 1` forces `dist(0, L) ≥ 1`, which the concrete models miss by `O(L_T/s)`.) -/
noncomputable def modelS (t : ℝ) : ℝ := 2 * t ^ (-(1 / 4 : ℝ))

/-- `S(t) → ∞` as `t → 0⁺`. -/
theorem modelS_tendsto : Tendsto modelS (𝓝[>] 0) atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (by norm_num)

/-- **Lower bound of the model sizes**, `R₁(AH) + 2`. A core model needs a base point `y₀` with `r_Y(y₀) ≤ R` (`CoreCharts`); the package `AtiyahHitchinData` only
guarantees points with `r_Y = ρ` for `ρ > R₁` (`r_endMap`), and the real Atiyah–Hitchin radius is `> 2` everywhere, so
`GoodCore` can be unsatisfiable for `R < R₁`. With `R ≥ R₁ + 2` the crude core models of `models_core` have room for their
transition region. `> 4`, so the bound `2 ≤ R` (needed for `0 ∈ Adm R`) is implied. -/
def modelRlo (AH : AtiyahHitchinData) : ℝ := AH.R₁ + 2

/-- `modelRlo AH > 4`. -/
theorem four_lt_modelRlo (AH : AtiyahHitchinData) : 4 < modelRlo AH := by
  unfold modelRlo; linarith [AH.two_lt_R₁]

/-- **The three alternatives of `ModelAmendments.model` at one point**, with explicit parameters, the group
`typeVGroupStd` and threshold `t`: a good core model, a good flat model (bounds `Nc, Dc, Cu`; size `R`, error `ε`), or a
coarse uncapped flat model (bounds `Ncs, Cus`; size `min R S`, error `ε + η`). -/
def ModelAt (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (AH : AtiyahHitchinData) {c₀ C₀ : ℝ}
    (A : ScaleAtlas D c₀ C₀ α₀) (chartY : AH.Y → E4 → AH.Y) (Kf r₂ CA : ℝ → ℝ) (Nc : ℕ) (Dc Cu : ℝ) (Ncs : ℕ)
    (Cus : ℝ) (t : ℝ) (x : D.M) (R ε S η : ℝ) : Prop :=
  GoodCore D α₀ AH A chartY r₂ CA t x R ε ∨
    FlatAt D α₀ κ Kf A typeVGroupStd r₂ CA Nc Dc Cu (fun _ => True) x R ε ∨
    FlatAt D α₀ κ Kf A typeVGroupStd r₂ CA Ncs 0 Cus (fun m => m.cap = none) x (min R S) (ε + η)

/-! ### Monotonicity in the parameters -/

section Mono

variable {D : G2Datum} {α : ℝ≥0} {κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3} {kb : Fin 7 → Alt 3}

/-- `FlatCharts` is monotone in the covering function `K` of (K). -/
theorem amFlatCharts_monoK {K K' : ℝ → ℝ} (hK : ∀ σ, K σ ≤ K' σ) {x : D.M} {m : FlatModel} {R ε : ℝ}
    {Ψ : E7 → E7 → D.M} (h : FlatCharts D α κ kb K x m R ε Ψ) : FlatCharts D α κ kb K' x m R ε Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun hc => ⟨(h6 hc).1, fun d hd σ hσ hR z hz => ?_⟩⟩
  have hKd : K σ * d ≤ K' σ * d := mul_le_mul_of_nonneg_right (hK σ) (by linarith [m.cap_ge d hd])
  obtain ⟨v, hv, hvK, hzv⟩ := (h6 hc).2 d hd σ hσ (hKd.trans hR) z hz
  exact ⟨v, hv, hvK.trans hKd, hzv⟩

/-- `FlatGood` is monotone in its three bounds. -/
theorem amFlatGood_mono {grp : TypeVGroup kb} {N N' : ℕ} {Dm Dm' Cu Cu' : ℝ} (hN : N ≤ N') (hD : Dm ≤ Dm')
    (hC : Cu ≤ Cu') {m : FlatModel} (h : FlatGood grp N Dm Cu m) : FlatGood grp N' Dm' Cu' m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.trans hN, fun d hd => ?_, fun hc T hT => ?_⟩
  · obtain ⟨a, b, c⟩ := h2 d hd
    refine ⟨a.trans hD, fun p => (b p).trans hD, fun A hA => ?_⟩
    obtain ⟨g, hg, hgA, hgb⟩ := c A hA
    exact ⟨g, hg, hgA, hgb.trans hD⟩
  · obtain ⟨p, hp, hpT⟩ := h3 hc T hT
    exact ⟨p, hp.trans (mul_le_mul_of_nonneg_right hC (by linarith)), hpT⟩

/-- (A8), flat, is monotone: smaller radii `r₂`, larger bounds `CA`. -/
theorem amFlatAtlasCompat_mono {c₀ C₀ : ℝ} {A : ScaleAtlas D c₀ C₀ α} {Ψ : E7 → E7 → D.M} {m : FlatModel} {R : ℝ}
    {r₂ r₂' CA CA' : ℝ → ℝ} (hr : ∀ r > 0, r₂' r ≤ r₂ r) (hC : ∀ r > 0, CA r ≤ CA' r)
    (h : FlatAtlasCompat A Ψ m R r₂ CA) : FlatAtlasCompat A Ψ m R r₂' CA' := by
  intro r hr0 v hv hrv p hp
  obtain ⟨τ, h0, h1, h2, h3⟩ := h r hr0 v hv hrv p hp
  have hb : ball p (r₂' r) ⊆ ball p (r₂ r) := ball_subset_ball (hr r hr0)
  exact ⟨τ, h0, fun q hq => h1 q (hb hq),
    ((holderENormOn_mono 2 α hb τ).trans h2).trans (ENNReal.ofReal_le_ofReal (hC r hr0)), h3.mono hb⟩

/-- (A8), core, is monotone: smaller radii `r₂`, larger bounds `CA`. -/
theorem amCoreAtlasCompat_mono {c₀ C₀ : ℝ} {A : ScaleAtlas D c₀ C₀ α} {AH : AtiyahHitchinData}
    {Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M} {m : CoreModel AH} {R : ℝ} {r₂ r₂' CA CA' : ℝ → ℝ}
    (hr : ∀ r > 0, r₂' r ≤ r₂ r) (hC : ∀ r > 0, CA r ≤ CA' r)
    (h : CoreAtlasCompat A Ψ m R r₂ CA) : CoreAtlasCompat A Ψ m R r₂' CA' := by
  intro r hr0 hrκ t₀ ht₀ y hy p hp
  obtain ⟨τ, h0, h1, h2, h3⟩ := h r hr0 hrκ t₀ ht₀ y hy p hp
  have hb : ball p (r₂' r) ⊆ ball p (r₂ r) := ball_subset_ball (hr r hr0)
  exact ⟨τ, h0, fun q hq => h1 q (hb hq),
    ((holderENormOn_mono 2 α hb τ).trans h2).trans (ENNReal.ofReal_le_ofReal (hC r hr0)), h3.mono hb⟩

/-- `GoodCore` is monotone in `(r₂, CA)`. -/
theorem amGoodCore_mono {AH : AtiyahHitchinData} {c₀ C₀ : ℝ} {A : ScaleAtlas D c₀ C₀ α}
    {chartY : AH.Y → E4 → AH.Y} {r₂ r₂' CA CA' : ℝ → ℝ} (hr : ∀ r > 0, r₂' r ≤ r₂ r)
    (hC : ∀ r > 0, CA r ≤ CA' r) {t : ℝ} {x : D.M} {R ε : ℝ}
    (h : GoodCore D α AH A chartY r₂ CA t x R ε) : GoodCore D α AH A chartY r₂' CA' t x R ε := by
  obtain ⟨m, Ψ, y₀, h1, h2, h3, h4⟩ := h
  exact ⟨m, Ψ, y₀, h1, h2, h3, amCoreAtlasCompat_mono hr hC h4⟩

/-- `FlatAt` is monotone in `K, r₂, CA, N, Dm, Cu` and in the error. -/
theorem amFlatAt_mono {c₀ C₀ : ℝ} {A : ScaleAtlas D c₀ C₀ α} {grp : TypeVGroup kb} {K K' r₂ r₂' CA CA' : ℝ → ℝ}
    {N N' : ℕ} {Dm Dm' Cu Cu' : ℝ} {P : FlatModel → Prop} {x : D.M} {R ε ε' : ℝ}
    (hK : ∀ σ, K σ ≤ K' σ) (hr : ∀ r > 0, r₂' r ≤ r₂ r) (hC : ∀ r > 0, CA r ≤ CA' r) (hN : N ≤ N')
    (hD : Dm ≤ Dm') (hCu : Cu ≤ Cu') (hε : ε ≤ ε')
    (h : FlatAt D α κ K A grp r₂ CA N Dm Cu P x R ε) : FlatAt D α κ K' A grp r₂' CA' N' Dm' Cu' P x R ε' := by
  obtain ⟨m, Ψ, hP, hF, hCC, hA, hG⟩ := h
  exact ⟨m, Ψ, hP, amFlatCharts_monoK hK (hF.mono hε), hCC.mono hε, amFlatAtlasCompat_mono hr hC hA,
    amFlatGood_mono hN hD hCu hG⟩

end Mono

/-- `ModelAt` is monotone in all parameters except the size and the error `ε`. -/
theorem ModelAt.mono {D : G2Datum} {κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3} {AH : AtiyahHitchinData}
    {c₀ C₀ : ℝ} {A : ScaleAtlas D c₀ C₀ α₀} {chartY : AH.Y → E4 → AH.Y} {Kf Kf' r₂ r₂' CA CA' : ℝ → ℝ}
    {Nc Nc' : ℕ} {Dc Dc' Cu Cu' : ℝ} {Ncs Ncs' : ℕ} {Cus Cus' : ℝ} {t : ℝ} {x : D.M} {R ε S η η' : ℝ}
    (hK : ∀ σ, Kf σ ≤ Kf' σ) (hr : ∀ r > 0, r₂' r ≤ r₂ r) (hC : ∀ r > 0, CA r ≤ CA' r) (hN : Nc ≤ Nc')
    (hD : Dc ≤ Dc') (hCu : Cu ≤ Cu') (hNs : Ncs ≤ Ncs') (hCs : Cus ≤ Cus') (hη : η ≤ η')
    (h : ModelAt D κ AH A chartY Kf r₂ CA Nc Dc Cu Ncs Cus t x R ε S η) :
    ModelAt D κ AH A chartY Kf' r₂' CA' Nc' Dc' Cu' Ncs' Cus' t x R ε S η' := by
  rcases h with h | h | h
  · exact Or.inl (amGoodCore_mono hr hC h)
  · exact Or.inr (Or.inl (amFlatAt_mono hK hr hC hN hD hCu le_rfl h))
  · exact Or.inr (Or.inr (amFlatAt_mono hK hr hC hNs le_rfl hCs (by linarith) h))

/-! ### Regional lemmas: statement shape and generic assembly -/

/-- **Conclusion of a regional models lemma** for the region `Reg k t x` (member `k`, threshold `t`, point `x`).
Quantifier order (each choice may depend on everything to its left): `cX`; `c₀ ≤ cX`, `A`, `G` with raw atlas charts;
growth bounds `RX` (`→ ∞`, `≥ modelRlo AH`), `εX` (`→ 0`), `Cre`; then for EVERY `(R, ε)` with `modelRlo AH ≤ R ≤ RX`,
`ε ≥ εX`, `R ε ≥ Cre`
the parameters `Kf, η, Nc, Dc, Cu, Ncs, Cus, r₂, CA` and the alternative at every point of the region.
Why `∀ (R, ε)`: `FlatCharts`/`CoreCharts` are not monotone in the size `R`, so the common `R` must be admissible for every
lemma at once; the lemmas only constrain it from above. Why `R ε ≥ Cre`: the crude core models of `models_core`
need the error to dominate `1/R`. -/
def RegionModels (hI : FamilyScales Is) (Sf : SolFamily Is) (AH : AtiyahHitchinData)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘₇ (Sf.datum hI k).M ℝ 3) (chartY : AH.Y → E4 → AH.Y)
    (Reg : ∀ k : ℕ, ℝ → (Sf.datum hI k).M → Prop) : Prop :=
  ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
    (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
    ∃ (RX εX : ℕ → ℝ) (Cre : ℝ), Tendsto RX atTop atTop ∧ Tendsto εX atTop (𝓝 0) ∧ (∀ k, modelRlo AH ≤ RX k) ∧
      ∀ R ε : ℕ → ℝ, (∀ k, modelRlo AH ≤ R k ∧ R k ≤ RX k) → (∀ k, εX k ≤ ε k) → (∀ k, Cre ≤ R k * ε k) →
      ∃ (Kf η : ℝ → ℝ) (Nc : ℝ → ℕ) (Dc Cu : ℝ → ℝ) (Ncs : ℕ) (Cus : ℝ) (r₂ CA : ℝ → ℝ),
        (∀ t, 0 ≤ η t) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧ (∀ r > 0, 0 < r₂ r) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k (x : (Sf.datum hI k).M), Reg k t x →
          ModelAt (Sf.datum hI k) (κ k) AH (G.atlas k) chartY Kf r₂ CA (Nc t) (Dc t) (Cu t) Ncs Cus t x
            (R k) (ε k) (modelS t) (η t)

section Assembly

variable {hI : FamilyScales Is} {Sf : SolFamily Is} {AH : AtiyahHitchinData}
  {κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘₇ (Sf.datum hI k).M ℝ 3} {chartY : AH.Y → E4 → AH.Y}

/-- A smaller region. -/
theorem RegionModels.mono_reg {Reg Reg' : ∀ k : ℕ, ℝ → (Sf.datum hI k).M → Prop}
    (hsub : ∀ k t x, Reg' k t x → Reg k t x) (h : RegionModels hI Sf AH κ chartY Reg) :
    RegionModels hI Sf AH κ chartY Reg' := by
  obtain ⟨cX, hcX, H⟩ := h
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨RX, εX, Cre, h1, h2, h3, H'⟩ := H c₀ hc₀ A hA G hG hraw
  refine ⟨RX, εX, Cre, h1, h2, h3, fun R ε hR hε hRε => ?_⟩
  obtain ⟨Kf, η, Nc, Dc, Cu, Ncs, Cus, r₂, CA, k1, k2, k3, k4⟩ := H' R ε hR hε hRε
  exact ⟨Kf, η, Nc, Dc, Cu, Ncs, Cus, r₂, CA, k1, k2, k3, fun t ht k x hx => k4 t ht k x (hsub k t x hx)⟩

/-- **Union of two regions**: minimum of the radius bounds and of `RX`, maximum of `εX`, `Cre` and of all
parameters, minimum of `r₂`; then `ModelAt.mono`. -/
theorem RegionModels.or {Reg₁ Reg₂ : ∀ k : ℕ, ℝ → (Sf.datum hI k).M → Prop}
    (h₁ : RegionModels hI Sf AH κ chartY Reg₁) (h₂ : RegionModels hI Sf AH κ chartY Reg₂) :
    RegionModels hI Sf AH κ chartY (fun k t x => Reg₁ k t x ∨ Reg₂ k t x) := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨RX₁, εX₁, Cr₁, hR₁, hε₁, h2₁, K₁⟩ :=
    H₁ c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ A hA G hG hraw
  obtain ⟨RX₂, εX₂, Cr₂, hR₂, hε₂, h2₂, K₂⟩ :=
    H₂ c₀ ⟨hc₀.1, hc₀.2.trans (min_le_right _ _)⟩ A hA G hG hraw
  have hRt : Tendsto (fun k => min (RX₁ k) (RX₂ k)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact ((tendsto_atTop.1 hR₁ b).and (tendsto_atTop.1 hR₂ b)).mono fun k h => le_min h.1 h.2
  have hεt : Tendsto (fun k => max (εX₁ k) (εX₂ k)) atTop (𝓝 0) := by
    simpa using hε₁.max hε₂
  refine ⟨fun k => min (RX₁ k) (RX₂ k), fun k => max (εX₁ k) (εX₂ k), max Cr₁ Cr₂, hRt, hεt,
    fun k => le_min (h2₁ k) (h2₂ k), fun R ε hR hε hRε => ?_⟩
  obtain ⟨Kf₁, η₁, Nc₁, Dc₁, Cu₁, Ncs₁, Cus₁, r₂₁, CA₁, hη0₁, hη₁, hr₁, M₁⟩ :=
    K₁ R ε (fun k => ⟨(hR k).1, (hR k).2.trans (min_le_left _ _)⟩)
      (fun k => (le_max_left _ _).trans (hε k)) (fun k => (le_max_left _ _).trans (hRε k))
  obtain ⟨Kf₂, η₂, Nc₂, Dc₂, Cu₂, Ncs₂, Cus₂, r₂₂, CA₂, hη0₂, hη₂, hr₂, M₂⟩ :=
    K₂ R ε (fun k => ⟨(hR k).1, (hR k).2.trans (min_le_right _ _)⟩)
      (fun k => (le_max_right _ _).trans (hε k)) (fun k => (le_max_right _ _).trans (hRε k))
  have hηt : Tendsto (fun t => max (η₁ t) (η₂ t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hη₁.max hη₂
  refine ⟨fun σ => max (Kf₁ σ) (Kf₂ σ), fun t => max (η₁ t) (η₂ t), fun t => max (Nc₁ t) (Nc₂ t),
    fun t => max (Dc₁ t) (Dc₂ t), fun t => max (Cu₁ t) (Cu₂ t), max Ncs₁ Ncs₂, max Cus₁ Cus₂,
    fun r => min (r₂₁ r) (r₂₂ r), fun r => max (CA₁ r) (CA₂ r), fun t => le_max_of_le_left (hη0₁ t), hηt,
    fun r hr => lt_min (hr₁ r hr) (hr₂ r hr), fun t ht k x hx => ?_⟩
  rcases hx with hx | hx
  · exact (M₁ t ht k x hx).mono (fun σ => le_max_left _ _) (fun r _ => min_le_left _ _)
      (fun r _ => le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (le_max_left _ _)
  · exact (M₂ t ht k x hx).mono (fun σ => le_max_right _ _) (fun r _ => min_le_right _ _)
      (fun r _ => le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _)

/-- **A region covering everything gives the models statement's conclusion**: `R := RX`,
`ε k := max (εX k) (max Cre 0 / RX k)` (so `R ε ≥ Cre` and `ε → 0`), `S := modelS`, `grp := typeVGroupStd`. -/
theorem RegionModels.toAmend (h : RegionModels hI Sf AH κ chartY (fun _ _ _ => True)) :
    ∃ cM > 0, ∀ c₀ ∈ Set.Ioc 0 cM, ∀ A : ℝ, 0 < A → ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
      (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
      ∃ K : ℝ → ℝ, Nonempty (ModelAmendments (Sf.datum hI) α₀ AH κ kbStd K G) := by
  obtain ⟨cX, hcX, H⟩ := h
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨RX, εX, Cre, hRX, hεX, h2, H'⟩ := H c₀ hc₀ A hA G hG hraw
  have hRpos : ∀ k, 0 < RX k := fun k =>
    lt_of_lt_of_le (by linarith [four_lt_modelRlo AH]) (h2 k)
  have hεt : Tendsto (fun k => max (εX k) (max Cre 0 / RX k)) atTop (𝓝 0) := by
    simpa using hεX.max (hRX.const_div_atTop (max Cre 0))
  have hRε : ∀ k, Cre ≤ RX k * max (εX k) (max Cre 0 / RX k) := fun k => by
    have h1 : max Cre 0 / RX k ≤ max (εX k) (max Cre 0 / RX k) := le_max_right _ _
    have h2' : max Cre 0 ≤ RX k * max (εX k) (max Cre 0 / RX k) := by
      rw [div_le_iff₀ (hRpos k)] at h1
      linarith
    exact (le_max_left _ _).trans h2'
  obtain ⟨Kf, η, Nc, Dc, Cu, Ncs, Cus, r₂, CA, hη0, hη, hr₂, M⟩ :=
    H' RX (fun k => max (εX k) (max Cre 0 / RX k)) (fun k => ⟨h2 k, le_rfl⟩) (fun k => le_max_left _ _) hRε
  let MA : ModelAmendments (Sf.datum hI) α₀ AH κ kbStd Kf G :=
    { R := RX
      ε := fun k => max (εX k) (max Cre 0 / RX k)
      hR := hRX
      hε := hεt
      η := η
      η_nonneg := hη0
      hη := hη
      S := modelS
      hS := modelS_tendsto
      Nc := Nc
      Dc := Dc
      Cu := Cu
      Ncoarse := Ncs
      Cucoarse := Cus
      chartY := chartY
      grp := typeVGroupStd
      r₂ := r₂
      r₂_pos := hr₂
      CA := CA
      model := fun t ht k x => M t ht k x trivial }
  exact ⟨Kf, ⟨MA⟩⟩

end Assembly

/-! ### The four regions (a division of the work; any partition is truth-safe, see `RegionModels`) -/

/-- **Core region**: `ρ(x) ≤ L_T/32` (inside the core regions of the planes) and `t ρ(x) ≤ g_s` (i.e. `κ = g_s/ρ(x) ≥ t`).
Intended alternative: `GoodCore` (honest for `κ R ≥ 1`, crude for `κ R < 1`). -/
def RegCore (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (t : ℝ) (x : (Sf.datum hI k).M) : Prop :=
  (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 32 ∧ t * (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).gs

/-- **Near-plane flat region**: `ρ(x) ≤ L_T/32` and `κ < t`. Intended alternative: coarse uncapped flat model (one plane
and possibly the partner array). -/
def RegNear (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (t : ℝ) (x : (Sf.datum hI k).M) : Prop :=
  (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 32 ∧ (Sf.datum hI k).gs < t * (Sf.datum hI k).ρ x

/-- **Lower bulk**: `L_T/32 < ρ(x) ≤ √(L_T L_b)`. Intended alternatives: good uncapped type (iii) arrays, coarse type (iv). -/
def RegBulkLow (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (_t : ℝ) (x : (Sf.datum hI k).M) : Prop :=
  (Sf.datum hI k).LT / 32 < (Sf.datum hI k).ρ x ∧
    (Sf.datum hI k).ρ x ≤ Real.sqrt ((Sf.datum hI k).LT * (Sf.datum hI k).Lb)

/-- **Upper bulk**: `ρ(x) > √(L_T L_b)`. Intended alternatives: good capped type (v), coarse type (iv). -/
def RegBulkHigh (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (_t : ℝ) (x : (Sf.datum hI k).M) : Prop :=
  Real.sqrt ((Sf.datum hI k).LT * (Sf.datum hI k).Lb) < (Sf.datum hI k).ρ x

/-- The four regions cover every point. -/
theorem regions_cover (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (t : ℝ) (x : (Sf.datum hI k).M) :
    (RegCore hI Sf k t x ∨ RegNear hI Sf k t x) ∨ (RegBulkLow hI Sf k t x ∨ RegBulkHigh hI Sf k t x) := by
  rcases le_or_gt ((Sf.datum hI k).ρ x) ((Sf.datum hI k).LT / 32) with h1 | h1
  · rcases le_or_gt (t * (Sf.datum hI k).ρ x) ((Sf.datum hI k).gs) with h2 | h2
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · rcases le_or_gt ((Sf.datum hI k).ρ x) (Real.sqrt ((Sf.datum hI k).LT * (Sf.datum hI k).Lb)) with h3 | h3
    · exact Or.inr (Or.inl ⟨h1, h3⟩)
    · exact Or.inr (Or.inr h3)

end Approx
end EinsteinSmallDiameter
