import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGeom
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmooth
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAtlasAux2
import EinsteinSmallDiameter.Approx.AtlasModelsArrNear5

/-!
# Array charts vs. the scale atlas (A8): `arr_atlas'`

`arr_atlas'` (same statement as the lemma `arr_atlas`) follows from
* `arr_smooth` (lemma A1, statement),
* T1 `tra_atlas_of_model` — `flatAtlas_of_model` with SCALE-INVARIANT jets (`‖D^j‖·rad^j ≤ B`) and a weight lower bound
  `c₁ rad v ≤ ρ/s` (copy of `AtlasModelsBulkHighAtlasAux1` with `μ = κ₁ c₁ r`);
* T2 `tra_reading_c3` — scale-invariant `C³` bound, positivity and metric bound of the array readings (same
  near-plane analysis as `arr_reading`);
* T3 `tra_weight_low` — `ρ(Ψ_v p)/s ≥ c₁ rad v` directly from the geometry (not from `arr_weight`, whose error
  `Ca·arrErr` may exceed `rad v/4` when `g_s Rm²/s` is not small).
Why scale-invariant: near a plane the `j`-th derivative of the reading on `B(v, rad v)` is `≍ (s/r)^j g_s/r` with
`r ≍ s·dist(v,L)`, unbounded in `Rm` without the factor `rad^j` (`flatAtlas_of_model`'s absolute `C³` bound fails there).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **T1 (generic).** `flatAtlas_of_model` with scale-invariant jets and a weight constant `c₁`.
Test (by hand): `transition_of_modelChart` at `p ∈ B(v, rad v/2)`, `μ := κ₁ c₁ r` with `κ₁ = min κ₀ 1`, `r ≤ rad v`:
`s/ρ(z)·μ ≤ κ₀` (from `ρ(z)/s ≥ c₁ rad v ≥ c₁ r`), `B(p, μ) ⊆ B(v, rad v)` (`μ ≤ rad v/2` if `c₁ ≤ 1/2`, else use
`min c₁ (1/2)`), `μ^j‖D^j‖ ≤ rad^j ‖D^j‖ ≤ B`; output on `B(p, μ/2)`: `r₂ r = κ₁ min(c₁,1/2) r/4`, `CA r` from
`C (s/ρ)(μ/2)·(μ/2)^{-j}` and the Hölder seminorm from `D³` (as in `flatAtlas_of_model`). Plan: copy
`AtlasModelsBulkHighAtlasAux1.flatAtlas_of_model` (117 lines) with these two changes. -/
theorem tra_atlas_of_model (c₀ A B c₁ : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A)
    (hB : 0 < B) (hc₁ : 0 < c₁) :
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
      ∀ {D : G2Datum} {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α) (Ψ : E7 → E7 → D.M) (m : FlatModel) (R s : ℝ),
        0 < s → 0 < R →
        (∀ x : D.M, ∃ raw, RawChart D c₀ A x (At.chart x) raw) →
        (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) →
        (∀ v ∈ m.Adm R,
          ContDiffOn ℝ 3 (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) (ball v (m.rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v (m.rad v),
            ‖iteratedFDeriv ℝ j (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) p‖ * m.rad v ^ j ≤ B) ∧
          (∀ p ∈ ball v (m.rad v), IsPositive (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) ∧
            ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) w‖ ^ 2)) →
        (∀ v ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), c₁ * m.rad v ≤ D.ρ (Ψ v p) / s) →
        FlatAtlasCompat At Ψ m R r₂ CA := by
  exact tra_atlas_of_model' c₀ A B c₁ α hα hc hc1 hA hB hc₁

/-- **T2 (scale-invariant `C³` reading of the array charts).** Test (by hand): on `B(v, rad v)` the true
distance to the planes is `r ≥ 0.4·s·dist(v,L)` (`rad ≤ dist/2`, distortion `≤ L_T/L_b`); the reading is
`φ₀ + O(m̃ s Rm² + g_s/r + ε log)` with `j`-th derivatives `O((s/r)^j (g_s/r) + …)`, so `rad^j ‖D^j‖ ≤ C(1 + g_s Rm/s) ≤ 2C`
(margin `50 R₁ g_s Rm ≤ s`), positivity and metric `≥ 1/2` since `g_s/r ≤ g_s Rm/(0.4 s) ≤ 1/(20 R₁)`. Plan: as `arr_reading`
(A2) with three derivatives: bulk part `cvr_theta_gen`/`cvr_cF_gen`/`cvr_phi_gen` (orders `≤ 3`) where `rmin ≥ L_T/64`;
near-plane part through `close3` on core-end charts at the local scale (see `arr_reading`'s docstring). -/
theorem tra_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 3 (fun p => (hiS hI Sf k p₀)⁻¹ ^ 3 •
          chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p)
          (ball v ((arrM hI Sf k p₀ fr).rad v)) ∧
        (∀ j ≤ 3, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
          ‖iteratedFDeriv ℝ j (fun p => (hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) p‖ *
              (arrM hI Sf k p₀ fr).rad v ^ j ≤ Cc) ∧
        (∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
          IsPositive ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) ∧
          ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  exact ArrNear.tra_reading_c3' hI hF Yc hY C K Kt Cp

/-- **T3.** Weight lower bound on the half balls, uniform in `Rm`: `ρ(Ψ_v p)/s ≥ c₁ rad v`.
Test (by hand): `p ∈ B(v, rad v/2)` has `dist(p, L) ≥ 3/4 dist(v,L) ≥ 3/2 rad v`; true distance `r(Ψ_v p) ≥ 0.7 s dist(p,L)`
(G1's `arr_rmin`, `bulkMap_radius`); `ρ ≥ c min(r, L_b)` on the bulk image (property of the scale function of the datum:
`ρ` is defined in `Sf.datum`; if only `ρ ≍ r` up to `g_s` is available, `r ≥ 4R ≫ g_s` suffices);
`s·rad ≤ s ≤ L_b`. It is not derived from `arr_weight` (error not small in the whole `ArrHyp` range). -/
theorem tra_weight_low (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (c₁ : ℝ), 0 < c₁ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
        c₁ * (arrM hI Sf k p₀ fr).rad v ≤
          (Sf.datum hI k).ρ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p) / hiS hI Sf k p₀ := by
  exact tra_weight_low' hI hF Yc hY C K Kt Cp

/-- **`arr_atlas`** (from `arr_smooth`, T1, T2, T3; same statement as the lemma). -/
theorem arr_atlas' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
          FlatAtlasCompat (G.atlas k) (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm r₂ CA := by
  obtain ⟨N1, hsm⟩ := arr_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨N2, Cc, hCc, hc3⟩ := tra_reading_c3 hI hF Yc hY C K Kt Cp
  obtain ⟨N3, c₁, hc₁, hwl⟩ := tra_weight_low hI hF Yc hY C K Kt Cp
  refine ⟨max N1 (max N2 N3), fun Sf hT => ?_⟩
  have hT1 : TailHyp C K Kt Cp N1 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, (le_max_left _ _).trans hT.2.2.2⟩
  have hT2 : TailHyp C K Kt Cp N2 Sf :=
    ⟨hT.1, hT.2.1, hT.2.2.1, ((le_max_left _ _).trans (le_max_right _ _)).trans hT.2.2.2⟩
  have hT3 : TailHyp C K Kt Cp N3 Sf :=
    ⟨hT.1, hT.2.1, hT.2.2.1, ((le_max_right _ _).trans (le_max_right _ _)).trans hT.2.2.2⟩
  refine ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA => ?_⟩
  have hc1 : c₀ < 1 := by linarith [hc₀.2]
  obtain ⟨r₂, CA, hr₂, h⟩ := tra_atlas_of_model c₀ A Cc c₁ α₀ alpha0_le_one hc₀.1 hc1 hA (by linarith) hc₁
  refine ⟨r₂, CA, hr₂, fun G hG hraw k p₀ fr Rm hAr => ?_⟩
  subst hG
  exact h (G.atlas k) _ (arrM hI Sf k p₀ fr) Rm (hiS hI Sf k p₀) (hi_scale hI Sf k p₀).pos
    (by linarith [hAr.2.1]) (hraw k) (hsm Sf hT1 k p₀ fr Rm hAr) (hc3 Sf hT2 k p₀ fr Rm hAr)
    (hwl Sf hT3 k p₀ fr Rm hAr)

end Approx
end EinsteinSmallDiameter
