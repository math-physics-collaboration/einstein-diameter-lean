import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasModelsC3Leaves
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreBase
import EinsteinSmallDiameter.Approx.AtlasModelsCoreWeight
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScales

/-!
# `co_atlas`, honest half, from `coreAtlas_of_model`

Inputs (lemma STATEMENTS): `coH_smooth`, `coH_weight`, `coRX_ge`, and `coH_reading_c3`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Construction.AHEndModel

variable {Is : ℕ → ConstructionInput}

/-- `coErr · coRX² = 1`. -/
theorem coErr_mul_coRX (Sf : SolFamily Is) (k : ℕ) : coErr Sf k * coRX Sf k ^ 2 = 1 := by
  have hx : 0 < coRatio Sf k := div_pos (Is (k + Sf.N₀)).P.gs_pos (Is (k + Sf.N₀)).P.LT_pos
  unfold coErr coRX
  have h1 : ((coRatio Sf k)⁻¹ ^ (1 / 8 : ℝ)) ^ 2 = (coRatio Sf k)⁻¹ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hx.le)]; norm_num
  rw [h1, Real.inv_rpow hx.le]
  exact mul_inv_cancel₀ (by positivity)

/-- **Tail**: `Cw · coErr ≤ 1/(2 coRX)`. -/
theorem co_tail (hI : FamilyScales Is) (Cw : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, Cw * coErr Sf k ≤ 1 / (2 * coRX Sf k) := by
  obtain ⟨N₁, hN⟩ := coRX_ge hI (1 + 2 * |Cw|)
  refine ⟨N₁, fun Sf hSf k => ?_⟩
  have hB := hN Sf hSf k
  have hRpos : 0 < coRX Sf k := by have := abs_nonneg Cw; linarith
  have h4 := coErr_mul_coRX Sf k
  have hE : coErr Sf k = 1 / coRX Sf k ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact h4
  rw [hE, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set R := coRX Sf k with hR
  have hR1 : 1 ≤ R := by have := abs_nonneg Cw; linarith
  have hCw : Cw ≤ |Cw| := le_abs_self Cw
  have h5 : 2 * Cw ≤ R := by linarith
  calc Cw * (2 * R) = (2 * Cw) * R := by ring
    _ ≤ R * R := by gcongr
    _ = 1 * R ^ 2 := by ring

/-- **`co_atlas`, honest half** (proved from the lemmas listed in the header). -/
theorem co_atlasH (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          1 ≤ coK hI Sf k F q * R →
          CoreAtlasCompat (G.atlas k) (coPsiH hI Sf Yc hY k F q) (coMH hI Sf Yc k F q chartY hc) R r₂ CA) := by
  intro Cy
  obtain ⟨N1, hsm⟩ := coH_smooth hI hF Yc hY C K Kt Cp Cy
  obtain ⟨N2, Cw, hw⟩ := coH_weight hI hF Yc hY C K Kt Cp Cy
  obtain ⟨N3, Cc, hCc, hc3⟩ := coH_reading_c3 hI hF Yc hY C K Kt Cp Cy
  obtain ⟨N4, htail⟩ := co_tail hI Cw
  refine ⟨max (max N1 N2) (max N3 N4), fun Sf hT => ?_⟩
  have hm : ∀ n, n ≤ max (max N1 N2) (max N3 N4) → TailHyp C K Kt Cp n Sf :=
    fun n hn => tailHyp_mono hT hn
  have t1 := hm N1 (by omega); have t2 := hm N2 (by omega); have t3 := hm N3 (by omega)
  have hN0 : max (max N1 N2) (max N3 N4) ≤ Sf.N₀ := hT.2.2.2
  refine ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA => ?_⟩
  have hc1 : c₀ < 1 := by linarith [hc₀.2]
  have hCcpos : 0 < Cc := lt_of_lt_of_le one_pos hCc
  obtain ⟨r₂, CA, hr₂, h⟩ := coreAtlas_of_model c₀ A Cc α₀ alpha0_le_one hc₀.1 hc1 hA hCcpos
  refine ⟨r₂, CA, hr₂, fun G hG hraw => ?_⟩
  subst hG
  intro chartY hc k F q hρ R hRlo hRhi hκR
  have hR0 : 0 < R := by linarith [four_lt_modelRlo Yc.ah]
  have hs : 0 < (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) := (Sf.datum hI k).ρ_pos _
  have hκpos : 0 < coK hI Sf k F q := by
    unfold coK; exact div_pos (Is (k + Sf.N₀)).P.gs_pos hs
  have hκ1 : 1 / R ≤ coK hI Sf k F q := by rw [div_le_iff₀ hR0]; linarith
  have hκle : coK hI Sf k F q ≤ 1 := (div_le_one hs).2 ((Sf.datum hI k).gs_le_ρ (Sf.coreMapD hI k F q))
  have hκ : (coMH hI Sf Yc k F q chartY hc).κ = coK hI Sf k F q := coreMdl_κ _ _ hc hκpos hκle
  have hε : Cw * coErr Sf k ≤ 1 / (2 * R) := by
    refine (htail Sf (by omega) k).trans ?_
    have : R ≤ coRX Sf k := hRhi
    gcongr
  refine h (G.atlas k) (coPsiH hI Sf Yc hY k F q) (coMH hI Sf Yc k F q chartY hc) R
    ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q)) hs (hraw k) (fun t₀ ht₀ y hy => ⟨?_, ?_, ?_⟩)
  · exact hsm Sf t1 chartY hc k F q hρ R hRlo hRhi hκR t₀ ht₀ y hy
  · intro p hp
    have h1 := hw Sf t2 chartY hc k F q hρ R hRlo hRhi hκR _ le_rfl t₀ ht₀ y hy p hp
    have h2 := (abs_le.1 h1).1
    have h3 : 1 ≤ max (Yc.ah.r ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) 1 := le_max_right _ _
    have h4 := hκ
    rw [hκ]
    rw [h4] at h2
    nlinarith [mul_le_mul_of_nonneg_left h3 hκpos.le, show 1 / (2 * R) = 1 / R / 2 by field_simp]
  · have := hc3 Sf t3 chartY hc k F q hρ R hRlo hRhi hκR t₀ ht₀ y hy
    rw [hκ]
    exact this

end Approx
end EinsteinSmallDiameter
