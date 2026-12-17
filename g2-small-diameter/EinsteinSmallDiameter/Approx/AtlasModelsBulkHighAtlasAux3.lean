import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux2
import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.AtlasModelsC3Leaves
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmooth
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeight
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScales

/-!
# `hi_atlas` from `flatAtlas_of_weight`

Inputs: `hiV_smooth`, `hiIV_smooth`, `hiV_weight`, `hiIV_weight`,
`hiRX_ge`, and `hiV_reading_c3`, `hiIV_reading_c3` of `AtlasModelsC3Leaves.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem tailHyp_mono {C : ℝ} {K Kt : ℝ → ℝ} {Cp : ℝ} {N N' : ℕ} {Sf : SolFamily Is} (h : TailHyp C K Kt Cp N Sf)
    (hN : N' ≤ N) : TailHyp C K Kt Cp N' Sf := ⟨h.1, h.2.1, h.2.2.1, hN.trans h.2.2.2⟩

/-- `ε_k · RX_k⁴ = 1` for the error and size scales of the upper bulk. -/
theorem hiErr_mul_hiRX (Sf : SolFamily Is) (k : ℕ) : hiErr Sf k * hiRX Sf k ^ 4 = 1 := by
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
    unfold Scales.Lb
    exact Real.sqrt_pos.2 (mul_pos (Params.L2_pos _) (Params.L3_pos _))
  have hx : 0 < famRatio Sf k := div_pos hLT hLb
  unfold hiErr hiRX
  have h1 : ((famRatio Sf k)⁻¹ ^ (1 / 16 : ℝ)) ^ 4 = (famRatio Sf k)⁻¹ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hx.le)]; norm_num
  rw [h1, Real.inv_rpow hx.le]
  exact mul_inv_cancel₀ (by positivity)

/-- **Tail**: `Cw · hiErr ≤ 1/(4 hiRX)` for all members of every family past a threshold. -/
theorem hi_tail (hI : FamilyScales Is) (Cw : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, Cw * hiErr Sf k ≤ 1 / (4 * hiRX Sf k) := by
  obtain ⟨N₁, hN⟩ := hiRX_ge hI (1 + 4 * |Cw|)
  refine ⟨N₁, fun Sf hSf k => ?_⟩
  have hB := hN Sf hSf k
  have hRpos : 0 < hiRX Sf k := by have := abs_nonneg Cw; linarith
  have h4 := hiErr_mul_hiRX Sf k
  have hE : hiErr Sf k = 1 / hiRX Sf k ^ 4 := by
    rw [eq_div_iff (by positivity)]; exact h4
  rw [hE, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set R := hiRX Sf k with hR
  have hR1 : 1 ≤ R := by have := abs_nonneg Cw; linarith
  have hR3 : R ≤ R ^ 3 := by nlinarith [pow_le_pow_right₀ hR1 (show 1 ≤ 3 by norm_num)]
  have hCw : Cw ≤ |Cw| := le_abs_self Cw
  have : Cw * (4 * R) ≤ 1 * R ^ 4 := by
    have h5 : 4 * Cw ≤ R := by linarith
    calc Cw * (4 * R) = (4 * Cw) * R := by ring
      _ ≤ R * R := by gcongr
      _ ≤ R ^ 3 * R := by gcongr
      _ = 1 * R ^ 4 := by ring
  exact this

theorem modelS_ge_one {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 1 ≤ modelS t := by
  unfold modelS
  have : 1 ≤ t ^ (-(1 / 4 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  linarith

/-- **`hi_atlas`** (proved from the lemmas listed in the header). -/
theorem hi_atlas' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
          ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R r₂ CA) ∧
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
          ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) r₂ CA) := by
  obtain ⟨N1, hsmV⟩ := hiV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨N2, hsmI⟩ := hiIV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨N3, Cw1, hwV⟩ := hiV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨N4, Cw2, hwI⟩ := hiIV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨N5, Cc1, hCc1, hcV⟩ := hiV_reading_c3 hI hF Yc hY C K Kt Cp
  obtain ⟨N6, Cc2, hCc2, hcI⟩ := hiIV_reading_c3 hI hF Yc hY C K Kt Cp
  obtain ⟨N7, htail⟩ := hi_tail hI (max Cw1 Cw2)
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) N7), fun Sf hT => ?_⟩
  have hm : ∀ n, n ≤ max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) N7) → TailHyp C K Kt Cp n Sf :=
    fun n hn => tailHyp_mono hT hn
  have t1 := hm N1 (by omega); have t2 := hm N2 (by omega); have t3 := hm N3 (by omega)
  have t4 := hm N4 (by omega); have t5 := hm N5 (by omega); have t6 := hm N6 (by omega)
  have t7 := hm N7 (by omega)
  have hN0 : max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) N7) ≤ Sf.N₀ := hT.2.2.2
  refine ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA => ?_⟩
  have hc1 : c₀ < 1 := by linarith [hc₀.2]
  set Cc : ℝ := max Cc1 Cc2 with hCc
  have hCcpos : 0 < Cc := lt_of_lt_of_le one_pos (le_trans hCc1 (le_max_left _ _))
  obtain ⟨r₂, CA, hr₂, h⟩ := flatAtlas_of_weight c₀ A Cc α₀ alpha0_le_one hc₀.1 hc1 hA hCcpos
  refine ⟨r₂, CA, hr₂, fun G hG hraw => ?_⟩
  subst hG
  have hRlo : ∀ R, modelRlo Yc.ah ≤ R → 1 ≤ R := fun R hR => by linarith [four_lt_modelRlo Yc.ah]
  have hCc1pos : 0 < Cc1 := lt_of_lt_of_le one_pos hCc1
  have hCc2pos : 0 < Cc2 := lt_of_lt_of_le one_pos hCc2
  refine ⟨fun k p₀ hreg R hRlo' hRhi => ?_, fun k p₀ hreg t ht hreg2 hne R hRlo' hRhi => ?_⟩
  · have hR1 := hRlo R hRlo'
    have hRpos : 0 < R := by linarith
    have hε : Cw1 * hiErr Sf k ≤ 1 / (4 * R) := by
      calc Cw1 * hiErr Sf k ≤ max Cw1 Cw2 * hiErr Sf k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hiErr_nonneg Sf k)
        _ ≤ 1 / (4 * hiRX Sf k) := htail Sf (by omega) k
        _ ≤ 1 / (4 * R) := by gcongr
    refine h (G.atlas k) _ (hiMV hI Sf k p₀) R ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀)) (Cw1 * hiErr Sf k)
      ((Sf.datum hI k).ρ_pos _) hR1 hε (hraw k) (hsmV Sf t1 k p₀ hreg R hRlo' hRhi) (fun v hv => ?_)
      (fun v hv p hp => hwV Sf t3 k p₀ hreg R hRlo' hRhi _ le_rfl v hv p hp)
    obtain ⟨a, b, c⟩ := hcV Sf t5 k p₀ hreg R hRlo' hRhi v hv
    refine ⟨a, fun j hj p hp => (b j hj p hp).trans (le_max_left _ _), fun p hp => ⟨(c p hp).1, fun w => le_trans ?_ ((c p hp).2 w)⟩⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hCc1pos (le_max_left _ _)) (sq_nonneg _)
  · have hR1 := le_min (hRlo R hRlo') (modelS_ge_one ht)
    have hRpos : 0 < min R (modelS t) := by linarith
    have hε : Cw2 * hiErr Sf k ≤ 1 / (4 * min R (modelS t)) := by
      calc Cw2 * hiErr Sf k ≤ max Cw1 Cw2 * hiErr Sf k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hiErr_nonneg Sf k)
        _ ≤ 1 / (4 * hiRX Sf k) := htail Sf (by omega) k
        _ ≤ 1 / (4 * min R (modelS t)) := by
            have : min R (modelS t) ≤ hiRX Sf k := (min_le_left _ _).trans hRhi
            gcongr
    refine h (G.atlas k) _ (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀)) (Cw2 * hiErr Sf k)
      ((Sf.datum hI k).ρ_pos _) hR1 hε (hraw k) (hsmI Sf t2 k p₀ hreg t ht hreg2 hne R hRlo' hRhi) (fun v hv => ?_)
      (fun v hv p hp => hwI Sf t4 k p₀ hreg t ht hreg2 hne R hRlo' hRhi _ le_rfl v hv p hp)
    obtain ⟨a, b, c⟩ := hcI Sf t6 k p₀ hreg t ht hreg2 hne R hRlo' hRhi v hv
    refine ⟨a, fun j hj p hp => (b j hj p hp).trans (le_max_right _ _), fun p hp => ⟨(c p hp).1, fun w => le_trans ?_ ((c p hp).2 w)⟩⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hCc2pos (le_max_right _ _)) (sq_nonneg _)

end Approx
end EinsteinSmallDiameter
