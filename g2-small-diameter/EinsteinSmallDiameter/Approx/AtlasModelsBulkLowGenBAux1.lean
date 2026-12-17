import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenA
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT9
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxR3

/-!
# `lo_atlas` from `flatAtlas_of_model`

Copy of `hi_atlas'` (`AtlasModelsBulkHighAtlasAux3`) with `RegBulkHigh` replaced by `HiGen τ Rm`.

WHY NOT `flatAtlas_of_weight`: that route needs the weight error `ε = Cw (hiErr + τ) ≤ 1/(4R)`; under `HiGen` only
`2τR ≤ 1` is available and `Cw` is an arbitrary constant, so `Cw τ ≤ 1/(4R)` does not follow (for M4, `τ = hiErr²`
and `hi_tail` gives it). What (A8) needs is only `rad v/2 ≤ ρ(Ψ_v p)/s` (`flatAtlas_of_model`); this is the lemma
`loV_rho_lb`/`loIV_rho_lb` (a LOWER bound of the weight, true under `HiGen` with room: chart points at true
distance `≥ 0.58 L_T`, `ρ/s ≥ 1.5 rad v − c τ`, `τ ≤ 1/(2R) ≤ rad v`).
Also the lemmas `loV_reading_c3`, `loIV_reading_c3` (`HiGen` twins of `hiV_reading_c3`, `hiIV_reading_c3`).
Inputs: `loV_smooth`, `loIV_smooth` (GenA), the four lemmas.
`HiGen`'s third clause is `4τRm ≤ 1`, so `loV_rho_lb`, `loIV_rho_lb` are true as stated and follow from
`loV_rho_lb'`, `loIV_rho_lb'` (`…GenBAuxT9`); the two `C³` lemmas follow from `loV_reading_c3'`,
`loIV_reading_c3'` (`…GenBAuxR3`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **Lemma (weight lower bound, capped model).** -/
theorem loV_rho_lb (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          (hiMV hI Sf k p₀).rad v / 2 ≤ (Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, H⟩ := loV_rho_lb' hI hF Yc hY C K Kt Cp
  exact ⟨N₁, fun Sf hT k p₀ R hR1 hR2 τ hτ => H Sf hT k p₀ R hR1 hR2 τ hτ hτ.2.2⟩

/-- **Lemma (weight lower bound, coarse model).** -/
theorem loIV_rho_lb (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          (hiMIV hI Sf k p₀ t hne).rad v / 2 ≤ (Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, H⟩ := loIV_rho_lb' hI hF Yc hY C K Kt Cp
  exact ⟨N₁, fun Sf hT k p₀ t ht hr hne R hR1 hR2 τ hτ => H Sf hT k p₀ t ht hr hne R hR1 hR2 τ hτ hτ.2.2⟩

/-- **Lemma (`C³` readings, capped model; `HiGen` twin of `hiV_reading_c3`).** -/
theorem loV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R,
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) (ball v ((hiMV hI Sf k p₀).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  exact loV_reading_c3' hI hF Yc hY C K Kt Cp

/-- **Lemma (`C³` readings, coarse model; `HiGen` twin of `hiIV_reading_c3`).** -/
theorem loIV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)),
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) (ball v ((hiMIV hI Sf k p₀ t hne).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  exact loIV_reading_c3' hI hF Yc hY C K Kt Cp

/-- **`lo_atlas`** (proved from the lemmas listed in the header). -/
theorem lo_atlas' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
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
  obtain ⟨N1, hsmV⟩ := loV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨N2, hsmI⟩ := loIV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨N3, hlbV⟩ := loV_rho_lb hI hF Yc hY C K Kt Cp
  obtain ⟨N4, hlbI⟩ := loIV_rho_lb hI hF Yc hY C K Kt Cp
  obtain ⟨N5, Cc1, hCc1, hcV⟩ := loV_reading_c3 hI hF Yc hY C K Kt Cp
  obtain ⟨N6, Cc2, hCc2, hcI⟩ := loIV_reading_c3 hI hF Yc hY C K Kt Cp
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max N5 N6), fun Sf hT => ?_⟩
  have hm : ∀ n, n ≤ max (max (max N1 N2) (max N3 N4)) (max N5 N6) → TailHyp C K Kt Cp n Sf :=
    fun n hn => tailHyp_mono hT hn
  have t1 := hm N1 (by omega); have t2 := hm N2 (by omega); have t3 := hm N3 (by omega)
  have t4 := hm N4 (by omega); have t5 := hm N5 (by omega); have t6 := hm N6 (by omega)
  refine ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA => ?_⟩
  have hc1 : c₀ < 1 := by linarith [hc₀.2]
  set Cc : ℝ := max Cc1 Cc2 with hCc
  have hCcpos : 0 < Cc := lt_of_lt_of_le one_pos (le_trans hCc1 (le_max_left _ _))
  obtain ⟨r₂, CA, hr₂, h⟩ := flatAtlas_of_model c₀ A Cc α₀ alpha0_le_one hc₀.1 hc1 hA hCcpos
  refine ⟨r₂, CA, hr₂, fun G hG hraw => ?_⟩
  subst hG
  have hRlo : ∀ R, modelRlo Yc.ah ≤ R → 1 ≤ R := fun R hR => by linarith [four_lt_modelRlo Yc.ah]
  have hCc1pos : 0 < Cc1 := lt_of_lt_of_le one_pos hCc1
  have hCc2pos : 0 < Cc2 := lt_of_lt_of_le one_pos hCc2
  refine ⟨fun k p₀ R hRlo' hRhi τ hτ => ?_, fun k p₀ t ht hreg2 hne R hRlo' hRhi τ hτ => ?_⟩
  · have hR1 := hRlo R hRlo'
    have hRpos : 0 < R := by linarith
    refine h (G.atlas k) _ (hiMV hI Sf k p₀) R ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))
      ((Sf.datum hI k).ρ_pos _) hRpos (hraw k) (hsmV Sf t1 k p₀ R hRlo' hRhi τ hτ) (fun v hv => ?_)
      (fun v hv p hp => hlbV Sf t3 k p₀ R hRlo' hRhi τ hτ v hv p hp)
    obtain ⟨a, b, c⟩ := hcV Sf t5 k p₀ R hRlo' hRhi τ hτ v hv
    refine ⟨a, fun j hj p hp => (b j hj p hp).trans (le_max_left _ _), fun p hp => ⟨(c p hp).1, fun w => le_trans ?_ ((c p hp).2 w)⟩⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hCc1pos (le_max_left _ _)) (sq_nonneg _)
  · have hR1 := le_min (hRlo R hRlo') (modelS_ge_one ht)
    have hRpos : 0 < min R (modelS t) := by linarith
    refine h (G.atlas k) _ (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))
      ((Sf.datum hI k).ρ_pos _) hRpos (hraw k) (hsmI Sf t2 k p₀ t ht hreg2 hne R hRlo' hRhi τ hτ) (fun v hv => ?_)
      (fun v hv p hp => hlbI Sf t4 k p₀ t ht hreg2 hne R hRlo' hRhi τ hτ v hv p hp)
    obtain ⟨a, b, c⟩ := hcI Sf t6 k p₀ t ht hreg2 hne R hRlo' hRhi τ hτ v hv
    refine ⟨a, fun j hj p hp => (b j hj p hp).trans (le_max_right _ _), fun p hp => ⟨(c p hp).1, fun w => le_trans ?_ ((c p hp).2 w)⟩⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hCc2pos (le_max_right _ _)) (sq_nonneg _)

end Approx
end EinsteinSmallDiameter
