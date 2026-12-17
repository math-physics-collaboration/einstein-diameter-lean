import EinsteinSmallDiameter.Approx.AtlasModelsCoreBase
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReading
import EinsteinSmallDiameter.Approx.AtlasModelsCoreWeight
import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlas
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScales

/-!
# M1 (`models_core`) from its clause lemmas

Assembled from the lemmas of `AtlasModelsCore<Topic>.lean`: the atlas
`chartY` is the one of `exists_goodChartY`; at `x = coreMap F q` with `ρ(x) ≤ L_T/32` and `tρ(x) ≤ g_s`, the honest model
`coMH` if `1 ≤ κR`, the crude model `coMC R` (scale `1/R ≥ κ ≥ t`) if `κR < 1`. Choices: `RX = coRX`, `εX = Ctot · coErr`,
`Cre = |Cq| + |Cq'|` (the crude lemmas' constants).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M1 from its clause lemmas** (from the lemmas; same statement as `models_core`). -/
theorem models_core' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∃ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegCore hI Sf) := by
  obtain ⟨Cy, chartY, hc⟩ := exists_goodChartY Yc
  obtain ⟨n1, hbH⟩ := coH_base hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n2, hbC⟩ := coC_base hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n3, hsH⟩ := coH_smooth hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n4, hsC⟩ := coC_smooth hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n5, c5, hrH⟩ := coH_reading hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n6, c6, q6, hrC⟩ := coC_reading hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n7, c7, hwH⟩ := coH_weight hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n8, c8, q8, hwC⟩ := coC_weight hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n9, hat⟩ := co_atlas hI hF Yc hY C K Kt Cp Cy
  obtain ⟨n10, hRX⟩ := coRX_ge hI (modelRlo Yc.ah)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 := ⟨_, rfl⟩
  refine ⟨N, fun Sf hC hK hT hN κ hκ => ⟨chartY, ?_⟩⟩
  have TH : ∀ n, n ≤ N → TailHyp C K Kt Cp n Sf := fun n hn => ⟨hC, hK, hT, hn.trans hN⟩
  obtain ⟨Ctot, hCdef⟩ : ∃ Ctot : ℝ, Ctot = |c5| + |c6| + |c7| + |c8| := ⟨_, rfl⟩
  obtain ⟨Cq, hQdef⟩ : ∃ Cq : ℝ, Cq = |q6| + |q8| := ⟨_, rfl⟩
  have a5 := abs_nonneg c5; have a6 := abs_nonneg c6; have a7 := abs_nonneg c7; have a8 := abs_nonneg c8
  have b5 := le_abs_self c5; have b6 := le_abs_self c6; have b7 := le_abs_self c7; have b8 := le_abs_self c8
  have d6 := abs_nonneg q6; have d8 := abs_nonneg q8; have e6 := le_abs_self q6; have e8 := le_abs_self q8
  obtain ⟨cX, hcX, hat'⟩ := hat Sf (TH n9 (by omega))
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨r₂, CA, hr₂, hatG⟩ := hat' c₀ hc₀ A hA
  obtain ⟨hatH, hatC⟩ := hatG G hG hraw
  have hεX : Tendsto (fun k => Ctot * coErr Sf k) atTop (𝓝 0) := by
    simpa using (coErr_tendsto hI Sf).const_mul Ctot
  refine ⟨coRX Sf, fun k => Ctot * coErr Sf k, Cq, coRX_tendsto hI Sf, hεX, hRX Sf (by omega),
    fun R ε hR hε hRε => ?_⟩
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, r₂, CA, fun _ => le_rfl,
    tendsto_const_nhds, hr₂, ?_⟩
  intro t ht k x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨F, q, rfl⟩ := co_lift hI Sf k x hx1
  obtain ⟨hR1, hR2⟩ := hR k
  have hεk : ∀ c : ℝ, c ≤ Ctot → c * coErr Sf k ≤ ε k := fun c hc' =>
    (mul_le_mul_of_nonneg_right hc' (coErr_nonneg Sf k)).trans (hε k)
  have hqk : ∀ c : ℝ, c ≤ Cq → c ≤ R k * ε k := fun c hc' => hc'.trans (hRε k)
  have hρ := (Sf.datum hI k).ρ_pos (Sf.coreMapD hI k F q)
  have hκpos : 0 < coK hI Sf k F q := div_pos (Is (k + Sf.N₀)).P.gs_pos hρ
  have hκle : coK hI Sf k F q ≤ 1 :=
    (div_le_one hρ).2 ((Sf.datum hI k).gs_le_ρ (Sf.coreMapD hI k F q))
  have htκ : t ≤ coK hI Sf k F q := (le_div_iff₀ hρ).2 hx2
  have hRpos : 0 < R k := lt_of_lt_of_le (by linarith [four_lt_modelRlo Yc.ah]) hR1
  left
  by_cases hcase : 1 ≤ coK hI Sf k F q * R k
  · -- honest core model
    refine ⟨coMH hI Sf Yc k F q chartY hc, coPsiH hI Sf Yc hY k F q, coY0H Sf Yc hY k q, ?_, rfl, ?_,
      hatH chartY hc k F q hx1 (R k) hR1 hR2 hcase⟩
    · rw [coMH, coreMdl_κ _ _ _ hκpos hκle]; exact htκ
    · obtain ⟨h1, h2⟩ := hbH Sf (TH n1 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hcase
      exact ⟨h1, h2, fun t₀ ht₀ y hy =>
        ⟨hsH Sf (TH n3 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hcase t₀ ht₀ y hy,
          hrH Sf (TH n5 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hcase (ε k) (hεk c5 (by linarith))
            t₀ ht₀ y hy,
          hwH Sf (TH n7 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hcase (ε k) (hεk c7 (by linarith))
            t₀ ht₀ y hy⟩⟩
  · -- crude core model
    have hlt : coK hI Sf k F q * R k < 1 := lt_of_not_ge hcase
    have h1R : 1 / R k ≤ 1 := by
      rw [div_le_one hRpos]; linarith [four_lt_modelRlo Yc.ah]
    refine ⟨coMC Yc chartY hc (R k), coPsiC hI Sf Yc hY k F q (R k), coY0C Sf Yc hY k q (R k), ?_, rfl, ?_,
      hatC chartY hc k F q hx1 (R k) hR1 hR2 hlt⟩
    · rw [coMC, coreMdl_κ _ _ _ (one_div_pos.2 hRpos) h1R]
      rw [le_div_iff₀ hRpos]
      nlinarith
    · obtain ⟨h1, h2⟩ := hbC Sf (TH n2 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hlt
      exact ⟨h1, h2, fun t₀ ht₀ y hy =>
        ⟨hsC Sf (TH n4 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hlt t₀ ht₀ y hy,
          hrC Sf (TH n6 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hlt (ε k) (hεk c6 (by linarith))
            (hqk q6 (by linarith)) t₀ ht₀ y hy,
          hwC Sf (TH n8 (by omega)) chartY hc k F q hx1 (R k) hR1 hR2 hlt (ε k) (hεk c8 (by linarith))
            (hqk q8 (by linarith)) t₀ ht₀ y hy⟩⟩

end Approx
end EinsteinSmallDiameter
