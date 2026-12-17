import EinsteinSmallDiameter.Approx.AtlasModelsDefsBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenAAux3

/-!
# M3 regimes (b), (c): the M4 clause lemmas in generalised form, part A

Each lemma is the M4 lemma of the same name (`hi…` → `lo…`) with the region
hypothesis `RegBulkHigh` replaced by `HiGen hI Sf k p₀ τ Rm` (`L_T ≤ τ s`, `τ ≤ 1/8`, `2τ Rm ≤ 1`; `Rm` the model size) and the
error `C · hiErr` replaced by `C (hiErr + τ)`. M3 uses `τ = hiErr` in the capped regime (`loC_hiGen`) and `τ = 1/loB t` in the
coarse regime (`loB_hiGen`); M4 is the case `τ = hiErr²` (`hiGen_of_high`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **Generalised `hiV_smooth`** (M3 regimes (b)/(c); statement of `hiV_smooth` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_smooth` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_smooth` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) := by
  exact lo_msm_hiV hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_smooth`** (M3 regimes (b)/(c); statement of `hiIV_smooth` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_smooth` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_smooth` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) := by
  exact lo_msm_hiIV hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_nonempty`** (M3 regimes (b)/(c); statement of `hiIV_nonempty` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_nonempty` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_nonempty` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_nonempty (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), ∀ τ : ℝ, HiGen hI Sf k p₀ τ 0 →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t → (hiCl hI Sf k p₀ t).Nonempty := by
  exact lo_hiIV_nonempty hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_weight`** (M3 regimes (b)/(c); statement of `hiV_weight` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_weight` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_weight` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cw * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMV hI Sf k p₀).dInf p| ≤ ε := by
  exact lo_hiV_weight hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_weight`** (M3 regimes (b)/(c); statement of `hiIV_weight` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_weight` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_weight` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cw * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMIV hI Sf k p₀ t hne).dInf p| ≤ ε := by
  exact lo_hiIV_weight hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_base`** (M3 regimes (b)/(c); statement of `hiV_base` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_base` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_base` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R ∧ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) 0 0 = (Sf.bulkMapD hI k p₀) := by
  exact lo_hiV_base hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_base`** (M3 regimes (b)/(c); statement of `hiIV_base` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_base` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_base` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        (0 : E7) ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) ∧ (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) 0 0 = (Sf.bulkMapD hI k p₀) := by
  exact lo_hiIV_base hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_cover`** (M3 regimes (b)/(c); statement of `hiV_cover` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_cover` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_cover` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_cover (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ d ∈ (hiMV hI Sf k p₀).cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, (Ck + 2 / σ) * d ≤ R → ∀ z : (Sf.datum hI k).M,
          σ * (Sf.datum hI k).Lb ≤ (Sf.datum hI k).ρ z →
          ∃ v ∈ (hiMV hI Sf k p₀).Adm R, ‖v‖ ≤ (Ck + 2 / σ) * d ∧ z ∈ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v '' ball v ((hiMV hI Sf k p₀).rad v / 2) := by
  exact lo_hiV_cover hI hF Yc hY C K Kt Cp

/-- **Generalised `hiV_good`** (M3 regimes (b)/(c); statement of `hiV_good` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiV_good` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiV_good` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P →
        FlatGood typeVGroupStd 16 (hiDc t) 0 (hiMV hI Sf k p₀) := by
  exact lo_hiV_good hI hF Yc hY C K Kt Cp

/-- **Generalised `hiIV_good`** (M3 regimes (b)/(c); statement of `hiIV_good` with `RegBulkHigh` replaced by `HiGen τ Rm` and error `C(hiErr + τ)`; same proof plan as `hiIV_good` — the hypothesis `2τ Rm ≤ 1` keeps the chart points at true distance `≥ 0.58 L_T > 2r_c` and `L_T/s ≤ τ` bounds the fibre/array terms). `hiIV_good` is its corollary via `hiGen_of_high` (`τ = hiErr²`). -/
theorem loIV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, FlatGood typeVGroupStd 16 0 6 (hiMIV hI Sf k p₀ t hne) := by
  exact lo_hiIV_good hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
