import EinsteinSmallDiameter.Approx.AtlasModelsDefsBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAux1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT5
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT7
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT9
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxR1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxR2

/-!
# M3 regimes (b), (c): the M4 clause lemmas in generalised form, part B

Each lemma is the M4 lemma of the same name (`hi…` → `lo…`) with the region
hypothesis `RegBulkHigh` replaced by `HiGen hI Sf k p₀ τ Rm` (`L_T ≤ τ s`, `τ ≤ 1/8`, `2τ Rm ≤ 1`; `Rm` the model size) and the
error `C · hiErr` replaced by `C (hiErr + τ)`. M3 uses `τ = hiErr` in the capped regime (`loC_hiGen`) and `τ = 1/loB t` in the
coarse regime (`loB_hiGen`); M4 is the case `τ = hiErr²` (`hiGen_of_high`).

`HiGen`'s third clause is `4τRm ≤ 1`.
(the docstrings below still say `2τRm ≤ 1`, which follows). `loV_realize`, `loIV_realize` carry the extra hypothesis
`128 · Cd · τ · Rm ≤ 1` (`Cd` the lemma's own constant; the deck realisation shifts the fibre by `≤ 4τ`) and
are wired to `loV_realize'`, `loIV_realize'`; the three reading lemmas are wired to their `HiGen` twins.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **Generalised `hiV_reading`** (M3 regimes (b)/(c); statement of `hiV_reading` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_reading` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_reading` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cr * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, holderENormOn 1 α₀ (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  exact loV_reading' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_reading`** (M3 regimes (b)/(c); statement of `hiIV_reading` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_reading` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_reading` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cr * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), holderENormOn 1 α₀ (ball v ((hiMIV hI Sf k p₀ t hne).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  exact loIV_reading' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_kernel`** (M3 regimes (b)/(c); statement of `hiV_kernel` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_kernel` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_kernel` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_kernel (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Ck * (hiErr Sf k + τ) ≤ ε →
        ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ a, holderENormOn 1 0 (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (κ k a) p - kbStd a) ≤ ENNReal.ofReal ε := by
  exact loV_kernel' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_coinc`** (M3 regimes (b)/(c); statement of `hiV_coinc` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_coinc` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_coinc` is its corollary via `hiGen_of_high` (`τ = hiErr²`). Stated in the form `q ∈ ball w (rad w / 2)`, true for `mdlPsi`. -/
theorem loV_coinc (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ w ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          ∀ q ∈ ball w ((hiMV hI Sf k p₀).rad w / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w q →
          ∃ g ∈ (hiMV hI Sf k p₀).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  exact loV_coinc' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_coinc`** (M3 regimes (b)/(c); statement of `hiIV_coinc` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_coinc` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_coinc` is its corollary via `hiGen_of_high` (`τ = hiErr²`). Stated in the form `q ∈ ball w (rad w / 2)`, true for `mdlPsi`. -/
theorem loIV_coinc (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ w ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          ∀ q ∈ ball w ((hiMIV hI Sf k p₀ t hne).rad w / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w q →
          ∃ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  exact loIV_coinc' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_realize`** (M3 regimes (b)/(c); statement of `hiV_realize` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_realize` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_realize` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R → 128 * Cd * τ * R ≤ 1 →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ g ∈ (hiMV hI Sf k p₀).allowed, g.toFun v ∈ (hiMV hI Sf k p₀).Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMV hI Sf k p₀).rad v / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball v ((hiMV hI Sf k p₀).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMV hI Sf k p₀).rad v / 2)) := by
  exact loV_realize' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_realize`** (M3 regimes (b)/(c); statement of `hiIV_realize` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_realize` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_realize` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) → 128 * Cd * τ * (min R (modelS t)) ≤ 1 →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, g.toFun v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) → ‖g.toFun v - v‖ ≤ (min R (modelS t)) →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) := by
  exact loIV_realize' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_compat`** (M3 regimes (b)/(c); statement of `hiV_compat` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_compat` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_compat` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cc * (hiErr Sf k + τ) ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R ε := by
  exact loV_compat' hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_compat`** (M3 regimes (b)/(c); statement of `hiIV_compat` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_compat` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_compat` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cc * (hiErr Sf k + τ) ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ε := by
  exact loIV_compat' hI hF Yc hY C K Kt Cp

/-- **Generalised `hi_atlas`** (M3 regimes (b)/(c); statement of `hi_atlas` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hi_atlas` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hi_atlas` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem lo_atlas (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
          ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R r₂ CA) ∧
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
          ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) r₂ CA) := by
  exact lo_atlas' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
