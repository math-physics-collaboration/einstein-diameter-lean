import EinsteinSmallDiameter.Existence.BlowupReadings
import EinsteinSmallDiameter.Existence.BlowupCoreSteps
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC5

/-!
# Readings of `k`-forms (general degree) — used for the uniform estimate for the gauge pairs `(V,u)`

The convergence of rescaled readings does not depend on the degree. This file states the degree-`k`
versions of the reading lemmas; the degree-3 lemmas of `BlowupReadings.lean` /
`BlowupCoreSteps.lean` are their instances `k = 3` (`rescRead = rescReadK … 3 …` by `rfl`), and the
pair case uses `k = 1` (`V♭ = flatφ φ V`) and `k = 0` (`u`, `RoughForm.ofFunction`).
Lemmas: `rescReadK_contDiff`, `flat_readings_bounded_k`, `flat_readings_compat_k`,
`core_readings_limit_k`. Proved: `rescRead_eq_K`, `FlatReadConvK.comp`, `flat_readings_limit_k'`
(from `glue_limit`, `flat_centres_adm` and the lemmas).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The rescaled reading `w_δ(x)⁻¹ ρ(x)⁻ᵏ Φ^*η` of a `k`-form. -/
noncomputable def rescReadK (D : G2Datum) (δ : ℝ) (x : D.M) (k : ℕ) (Φ : E7 → D.M)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (p : E7) : Alt k :=
  ((D.w δ x)⁻¹ * (D.ρ x)⁻¹ ^ k) • chartReading Φ η p

/-- The degree-3 reading is the instance `k = 3`. -/
theorem rescRead_eq_K (D : G2Datum) (δ : ℝ) (x : D.M) (Φ : E7 → D.M)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : rescRead D δ x Φ η = rescReadK D δ x 3 Φ η := rfl

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- `FlatReadConv` for a sequence of `k`-forms `η n` (degree-`k` version). -/
def FlatReadConvK {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x)
    {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (φs : ℕ → ℕ) (L : Set E7)
    (u : E7 → Alt k) : Prop :=
  ∀ Kc : Set E7, IsCompact Kc → Kc ⊆ Lᶜ → ∀ e > 0, ∀ᶠ n in atTop,
    ∀ v ∈ (S.m (φs n)).Adm (S.R (φs n)), ∀ p ∈ ball v ((S.m (φs n)).rad v / 2) ∩ Kc,
      ‖rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) v) (η (φs n)) p - u p‖ ≤ e ∧
      ‖fderiv ℝ (rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) v) (η (φs n))) p -
        fderiv ℝ u p‖ ≤ e

/-- `FlatReadConvK` passes to subsequences. -/
theorem FlatReadConvK.comp {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    {S : FlatSeq H i x} {k : ℕ} {η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k} {φs : ℕ → ℕ}
    {L : Set E7} {u : E7 → Alt k} (h : FlatReadConvK S η φs L u) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : FlatReadConvK S η (φs ∘ ψ) L u := fun Kc hK hKL e he =>
  hψ.tendsto_atTop.eventually (h Kc hK hKL e he)

/-- **Lemma (`rescRead_contDiff` in degree `k`; the degree-3 lemma is the instance `k = 3`).** -/
theorem rescReadK_contDiff (D : G2Datum) (δ : ℝ) (x : D.M) (k : ℕ) {Φ : E7 → D.M}
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {η : TauCeti.RoughForm 𝓘₇ D.M ℝ k}
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) : ContDiff ℝ 1 (rescReadK D δ x k Φ η) := by
  unfold rescReadK
  exact (contDiff_chartReading Φ hΦ η hη).const_smul _

/-- **Lemma (`flat_readings_bounded` in degree `k`).** Same statement and proof plan as
`flat_readings_bounded` (`BlowupReadings.lean`, which is the instance `k = 3`, `η = F.η`), for any
`C¹` `k`-forms `η n` with `‖η n‖_{C^{1,α}_δ} ≤ 1`; the pull-back estimate is
`pullAlt_comp_holder_bound k`. -/
theorem flat_readings_bounded_k (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hL : IsClosed (deletedSet 𝓕))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) (hKL : Kc ⊆ (deletedSet 𝓕)ᶜ) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ v ∈ Kc,
      (∀ p ∈ ball v ((S.m n).rad v / 2),
        ‖rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n) p‖ ≤ C ∧
        ‖fderiv ℝ (rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n)) p‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ (rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n)))
        (ball v ((S.m n).rad v / 2)) := by
  obtain ⟨r, hr, hadm⟩ := flat_centres_adm H S 𝓕 hL hconv Kc hK hKL
  exact brc_flat_bounded_core H S η hη1 hηb 𝓕 hconv Kc hK hr hadm

/-- **Lemma (`flat_readings_compat` in degree `k`).** Same statement and proof plan as
`flat_readings_compat` (instance `k = 3`). -/
theorem flat_readings_compat_k (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hL : IsClosed (deletedSet 𝓕))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) (hKL : Kc ⊆ (deletedSet 𝓕)ᶜ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ v ∈ (S.m n).Adm (S.R n), ∀ w ∈ (S.m n).Adm (S.R n),
        ∀ p ∈ ball v ((S.m n).rad v / 2) ∩ ball w ((S.m n).rad w / 2) ∩ Kc,
          ‖rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n) p -
              rescReadK (D (i n)) δ (x n) k (S.Ψ n w) (η n) p‖ ≤ e n ∧
          ‖fderiv ℝ (rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n)) p -
              fderiv ℝ (rescReadK (D (i n)) δ (x n) k (S.Ψ n w) (η n)) p‖ ≤ e n := by
  obtain ⟨r, hr, hadm⟩ := flat_centres_adm H S 𝓕 hL hconv Kc hK hKL
  exact brc_flat_compat_core H S η hη1 hηb 𝓕 hconv Kc hK hr hadm

/-- **The limit of the readings in degree `k` (`flat_readings_limit'` is the
same argument for `k = 3`).** -/
theorem flat_readings_limit_k' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hloc : DeletedFamily 𝓕 S.N)
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop) :
    ∃ (φs : ℕ → ℕ) (u : E7 → Alt k), StrictMono φs ∧ ContDiffOn ℝ 1 u (deletedSet 𝓕)ᶜ ∧
      FlatReadConvK S η φs (deletedSet 𝓕) u := by
  have hL : IsClosed (deletedSet 𝓕) := hloc.isClosed
  obtain ⟨φ, u, hφ, hu, hlim⟩ := glue_limit (F := Alt k) hL.isOpen_compl H.hα
    (fun n => (S.m n).Adm (S.R n)) (fun n => (S.m n).rad)
    (fun n v => rescReadK (D (i n)) δ (x n) k (S.Ψ n v) (η n))
    (fun n v _ => (rescReadK_contDiff (D (i n)) δ (x n) k ((S.charts n).1 v) (hη1 n)).contDiffOn)
    (fun K hKU hK => flat_centres_adm H S 𝓕 hL hconv K hK hKU)
    (fun K hKU hK => flat_readings_bounded_k H hi S η hη1 hηb 𝓕 hL hconv K hK hKU)
    (fun K hKU hK => flat_readings_compat_k H hi S η hη1 hηb 𝓕 hL hconv K hK hKU)
  exact ⟨φ, u, hφ, hu, fun Kc hK hKL e he => hlim Kc hKL hK e he⟩

/-- `CoreReadConv` for a sequence of `k`-forms (degree-`k` version, without the forms' structure).
PER CHART (as `CoreReadConv`). -/
def CoreReadConvK {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x)
    {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) (φs : ℕ → ℕ)
    (ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ k) (κl : ℝ) (yl : H.Yc.ah.Y) : Prop :=
  Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl) ∧ Tendsto (fun n => S.y₀ (φs n)) atTop (𝓝 yl) ∧
  ∀ (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y), ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : E7) (1 / 8),
      ‖rescReadK (D (i (φs n))) δ (x (φs n)) k
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (η (φs n)) p -
        chartReading (coreChart H.models.chartY t₀ y) ζ p‖ ≤ ε ∧
      ‖fderiv ℝ (rescReadK (D (i (φs n))) δ (x (φs n)) k
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (η (φs n))) p -
        fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζ) p‖ ≤ ε

end Existence
end EinsteinSmallDiameter
