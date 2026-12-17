import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScales
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmooth
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReading
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeight
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighDeck
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCover
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCompat
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlas
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighGood

/-!
# M4 (`models_bulkHigh`) from its clause lemmas

Assembled from the lemmas of `AtlasModelsBulkHigh<Topic>.lean` and
`AtlasModelsDefsFields.lean`: at a point `x = bulkMap p₀` of the upper bulk and threshold `t`,
* capped regime `hiC1 t ≤ s/L_b`: the good type (v) model `hiMV` (second alternative of `ModelAt`, bounds `16, hiDc t, 0`);
* coarse regime `s/L_b < hiC1 t`: the coarse type (iv) model `hiMIV t` (third alternative, bounds `16, 6`, `η = 0`).
Choices: `RX = hiRX = (L_b/L_T)^{1/16}`, `εX = Ctot · hiErr`, `Cre = 0`, `K σ = Ck + 2/σ`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M4 from its clause lemmas** (from the lemmas; same statement as `models_bulkHigh`). -/
theorem models_bulkHigh' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegBulkHigh hI Sf) := by
  obtain ⟨n1, hsmV⟩ := hiV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n2, hsmIV⟩ := hiIV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n3, c3, hrdV⟩ := hiV_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n4, c4, hrdIV⟩ := hiIV_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n5, c5, hkV⟩ := hiV_kernel hI hF Yc hY C K Kt Cp
  obtain ⟨n6, hneL⟩ := hiIV_nonempty hI hF Yc hY C K Kt Cp
  obtain ⟨n7, c7, hwV⟩ := hiV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n8, c8, hwIV⟩ := hiIV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n9, hbV⟩ := hiV_base hI hF Yc hY C K Kt Cp
  obtain ⟨n10, hbIV⟩ := hiIV_base hI hF Yc hY C K Kt Cp
  obtain ⟨n11, c11, hcoV⟩ := hiV_coinc' hI hF Yc hY C K Kt Cp
  obtain ⟨n12, c12, hcoIV⟩ := hiIV_coinc' hI hF Yc hY C K Kt Cp
  obtain ⟨n13, c13, hreV⟩ := hiV_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n14, c14, hreIV⟩ := hiIV_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n15, Ck, hcov⟩ := hiV_cover hI hF Yc hY C K Kt Cp
  obtain ⟨n16, c16, hccV⟩ := hiV_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n17, c17, hccIV⟩ := hiIV_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n18, hat⟩ := hi_atlas hI hF Yc hY C K Kt Cp
  obtain ⟨n19, hgV⟩ := hiV_good hI hF Yc hY C K Kt Cp
  obtain ⟨n20, hgIV⟩ := hiIV_good hI hF Yc hY C K Kt Cp
  obtain ⟨n21, hRX⟩ := hiRX_ge hI (modelRlo Yc.ah)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 +
      n15 + n16 + n17 + n18 + n19 + n20 + n21 := ⟨_, rfl⟩
  refine ⟨N, fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  have TH : ∀ n, n ≤ N → TailHyp C K Kt Cp n Sf := fun n hn => ⟨hC, hK, hT, hn.trans hN⟩
  -- one constant for all error bounds
  obtain ⟨Ctot, hCdef⟩ : ∃ Ctot : ℝ, Ctot = |c3| + |c4| + |c5| + |c7| + |c8| + |c11| + |c12| + |c13| + |c14| +
      |c16| + |c17| := ⟨_, rfl⟩
  have a3 := abs_nonneg c3; have a4 := abs_nonneg c4; have a5 := abs_nonneg c5; have a7 := abs_nonneg c7
  have a8 := abs_nonneg c8; have a11 := abs_nonneg c11; have a12 := abs_nonneg c12; have a13 := abs_nonneg c13
  have a14 := abs_nonneg c14; have a16 := abs_nonneg c16; have a17 := abs_nonneg c17
  have b3 := le_abs_self c3; have b4 := le_abs_self c4; have b5 := le_abs_self c5; have b7 := le_abs_self c7
  have b8 := le_abs_self c8; have b11 := le_abs_self c11; have b12 := le_abs_self c12; have b13 := le_abs_self c13
  have b14 := le_abs_self c14; have b16 := le_abs_self c16; have b17 := le_abs_self c17
  obtain ⟨cX, hcX, hat'⟩ := hat Sf (TH n18 (by omega))
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨r₂, CA, hr₂, hatG⟩ := hat' c₀ hc₀ A hA
  obtain ⟨hatV, hatIV⟩ := hatG G hG hraw
  have hεX : Tendsto (fun k => Ctot * hiErr Sf k) atTop (𝓝 0) := by
    simpa using (hiErr_tendsto hI Sf).const_mul Ctot
  refine ⟨hiRX Sf, fun k => Ctot * hiErr Sf k, 0, hiRX_tendsto hI Sf, hεX, hRX Sf (by omega),
    fun R ε hR hε _ => ?_⟩
  refine ⟨fun σ => Ck + 2 / σ, fun _ => 0, fun _ => 16, hiDc, fun _ => 0, 16, 6, r₂, CA, fun _ => le_rfl,
    tendsto_const_nhds, hr₂, ?_⟩
  intro t ht k x hx
  obtain ⟨p₀, rfl⟩ := hi_lift hI Sf k x hx
  have hx1 : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) := hx
  obtain ⟨hR1, hR2⟩ := hR k
  have hεk : ∀ c : ℝ, c ≤ Ctot → c * hiErr Sf k ≤ ε k := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (hiErr_nonneg Sf k)).trans (hε k)
  by_cases hc : hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P
  · -- capped good type (v)
    refine Or.inr (Or.inl ⟨hiMV hI Sf k p₀, hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) (R k), trivial,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
    · exact hsmV Sf (TH n1 (by omega)) k p₀ hx1 (R k) hR1 hR2
    · intro v hv
      exact ⟨hrdV Sf (TH n3 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c3 (by linarith)) v hv,
        hwV Sf (TH n7 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c7 (by linarith)) v hv⟩
    · exact hbV Sf (TH n9 (by omega)) k p₀ hx1 (R k) hR1 hR2
    · exact hcoV Sf (TH n11 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c11 (by linarith))
    · exact hreV Sf (TH n13 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c13 (by linarith))
    · intro _
      exact ⟨hkV Sf (TH n5 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c5 (by linarith)) κ hκ,
        hcov Sf (TH n15 (by omega)) k p₀ hx1 (R k) hR1 hR2⟩
    · exact hccV Sf (TH n16 (by omega)) k p₀ hx1 (R k) hR1 hR2 (ε k) (hεk c16 (by linarith))
    · exact hatV k p₀ hx1 (R k) hR1 hR2
    · exact hgV Sf (TH n19 (by omega)) k p₀ hx1 t ht hc
  · -- coarse type (iv)
    have hlt : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t := lt_of_not_ge hc
    have hne := hneL Sf (TH n6 (by omega)) k p₀ hx1 t ht hlt
    have hε' : ∀ c : ℝ, c ≤ Ctot → c * hiErr Sf k ≤ ε k + (fun _ : ℝ => (0 : ℝ)) t := fun c hc' => by
      simpa using hεk c hc'
    refine Or.inr (Or.inr ⟨hiMIV hI Sf k p₀ t hne,
      hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min (R k) (modelS t)), rfl,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
    · exact hsmIV Sf (TH n2 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2
    · intro v hv
      exact ⟨hrdIV Sf (TH n4 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2 _ (hε' c4 (by linarith)) v hv,
        hwIV Sf (TH n8 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2 _ (hε' c8 (by linarith)) v hv⟩
    · exact hbIV Sf (TH n10 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2
    · exact hcoIV Sf (TH n12 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2 _ (hε' c12 (by linarith))
    · exact hreIV Sf (TH n14 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2 _ (hε' c14 (by linarith))
    · intro h
      simp [hiMIV, mdlIV] at h
    · exact hccIV Sf (TH n17 (by omega)) k p₀ hx1 t ht hlt hne (R k) hR1 hR2 _ (hε' c17 (by linarith))
    · exact hatIV k p₀ hx1 t ht hlt hne (R k) hR1 hR2
    · exact hgIV Sf (TH n20 (by omega)) k p₀ hx1 t ht hlt hne

end Approx
end EinsteinSmallDiameter
