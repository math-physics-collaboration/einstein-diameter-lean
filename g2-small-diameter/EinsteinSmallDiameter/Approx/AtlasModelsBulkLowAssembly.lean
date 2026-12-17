import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScales
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmooth
import EinsteinSmallDiameter.Approx.AtlasModelsArrReading
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeight
import EinsteinSmallDiameter.Approx.AtlasModelsArrDeck
import EinsteinSmallDiameter.Approx.AtlasModelsArrCompat
import EinsteinSmallDiameter.Approx.AtlasModelsArrAtlas
import EinsteinSmallDiameter.Approx.AtlasModelsArrGood
import EinsteinSmallDiameter.Approx.AtlasModelsArrScales
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenA
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenB
import EinsteinSmallDiameter.Approx.AtlasModelsNearAssembly

/-!
# M3 (`models_bulkLow`) from its clause lemmas

Assembled from the array
lemmas (`AtlasModelsArr*.lean`), the generalised M4 lemmas (`AtlasModelsBulkLowGen{A,B}.lean`), the scale lemmas
(`AtlasModelsArrScales.lean`) and the trivial model (`triv_region`, `AtlasModelsNearAssembly.lean`). Region `RegBulkLow`
(`L_T/32 < ρ ≤ √(L_T L_b)`), split at `ρ = loB(t) L_T` and, above it, at a threshold `T₂` on `t`:
* (a) `ρ ≤ loB(t) L_T`: the GOOD array model (second alternative, bounds `Nc t = 2(⌈loB t⌉ + 1)`, `Dc = 0`, `Cu = 2`);
  the smallness `Ca · arrErr3 ≤ 2 D hiErr ≤ 1` of the transition lemmas is a tail;
* `ρ > loB(t) L_T`, `t < T₂ = (32 D₄)⁻⁴` (`D₄ = |Cd| + 1`, `Cd` the constant of `loIV_realize`):
  (b) `s/L_b < hiC1 t`: the coarse model `hiMIV t` (third alternative, `τ = 1/loB t`, `η t = Ctot |1/loB t|`;
  `128 Cd τ min(R, S t) ≤ 32 D₄ t^{1/4} ≤ 1`); (c) `s/L_b ≥ hiC1 t`: the capped model `hiMV` (second alternative,
  `τ = hiErr`, bounds `16, hiDc t, 0`; `128 Cd hiErr R ≤ 128 |Cd| hiRX⁻³ ≤ 1`, tail);
* `ρ > loB(t) L_T`, `t ≥ T₂`: the trivial model (`triv_region`, `η t = Eb` for `t ≥ T₂`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M3 regime (a)** (from the array lemmas): the good array model. -/
theorem lo_arr_region (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y,
        RegionModels hI Sf Yc.ah κ chartY (fun k t x => RegBulkLow hI Sf k t x ∧
          (Sf.datum hI k).ρ x ≤ loB t * (Sf.datum hI k).LT) := by
  obtain ⟨n1, hsm⟩ := arr_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n2, hbase⟩ := arr_base hI hF Yc hY C K Kt Cp
  obtain ⟨n3, c3, hrd⟩ := arr_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n4, c4, hwt⟩ := arr_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n5, c5, hco⟩ := arr_coinc hI hF Yc hY C K Kt Cp
  obtain ⟨n6, c6, hre⟩ := arr_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n7, c7, hcc⟩ := arr_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n8, hat⟩ := arr_atlas hI hF Yc hY C K Kt Cp
  obtain ⟨n9, hgd⟩ := arr_good hI hF Yc hY C K Kt Cp
  obtain ⟨n10, hah⟩ := lo_arrHyp hI
  obtain ⟨n11, hRX⟩ := hiRX_ge hI (modelRlo Yc.ah)
  obtain ⟨nR, hR32⟩ := ars_R32 hI
  obtain ⟨Ctot, hCdef⟩ : ∃ Ctot : ℝ, Ctot = |c3| + |c4| + |c5| + |c6| + |c7| := ⟨_, rfl⟩
  have a3 := abs_nonneg c3; have a4 := abs_nonneg c4; have a5 := abs_nonneg c5; have a6 := abs_nonneg c6
  have a7 := abs_nonneg c7
  have b3 := le_abs_self c3; have b4 := le_abs_self c4; have b5 := le_abs_self c5; have b6 := le_abs_self c6
  have b7 := le_abs_self c7
  have hC0 : 0 ≤ Ctot := by rw [hCdef]; positivity
  obtain ⟨n12, hsmall⟩ := ars_err_small hI (2 * (Ctot + 1))
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + nR + n12 := ⟨_, rfl⟩
  refine ⟨N, fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  have TH : ∀ n, n ≤ N → TailHyp C K Kt Cp n Sf := fun n hn => ⟨hC, hK, hT, hn.trans hN⟩
  obtain ⟨cX, hcX, hat'⟩ := hat Sf (TH n8 (by omega))
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨r₂, CA, hr₂, hatG⟩ := hat' c₀ hc₀ A hA
  have hatG' := hatG G hG hraw
  have hεX : Tendsto (fun k => Ctot * (2 * hiErr Sf k)) atTop (𝓝 0) := by
    simpa using ((hiErr_tendsto hI Sf).const_mul 2).const_mul Ctot
  refine ⟨hiRX Sf, fun k => Ctot * (2 * hiErr Sf k), 0, hiRX_tendsto hI Sf, hεX, hRX Sf (by omega),
    fun R ε hR hε _ => ?_⟩
  refine ⟨fun _ => 0, fun _ => 0, fun t => 2 * (⌈loB t⌉₊ + 1), fun _ => 0, fun _ => 2, 0, 0, r₂, CA,
    fun _ => le_rfl, tendsto_const_nhds, hr₂, ?_⟩
  intro t ht k x hx
  obtain ⟨hxL, hxB⟩ := hx
  obtain ⟨p₀, rfl⟩ := lo_lift hI Sf k t (hR32 Sf (by omega) k) _ hxL
  obtain ⟨fr, hfr⟩ := arr_frame (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
  obtain ⟨hR1, hR2⟩ := hR k
  obtain ⟨hAH, hE0, hE1, hN0⟩ := hah Sf (by omega) Yc.ah t ht k p₀ hxL hxB fr hfr (R k) hR1 hR2
  obtain ⟨hw0, -, hwle⟩ := arrErr_le_arrErr3 hI Sf k p₀ (show (1 : ℝ) ≤ R k by linarith [hAH.2.1])
  have hE : ∀ c : ℝ, c ≤ Ctot → c * arrErr3 hI Sf k p₀ (R k) ≤ ε k := fun c hc => by
    have h1 : c * arrErr3 hI Sf k p₀ (R k) ≤ Ctot * arrErr3 hI Sf k p₀ (R k) :=
      mul_le_mul_of_nonneg_right hc hE0
    have h2 : Ctot * arrErr3 hI Sf k p₀ (R k) ≤ Ctot * (2 * hiErr Sf k) := mul_le_mul_of_nonneg_left hE1 hC0
    have h4 : Ctot * (2 * hiErr Sf k) ≤ ε k := hε k
    linarith
  have hEw : ∀ c : ℝ, c ≤ Ctot → c * arrErr hI Sf k p₀ (R k) ≤ ε k := fun c hc => by
    have h1 : c * arrErr hI Sf k p₀ (R k) ≤ Ctot * arrErr hI Sf k p₀ (R k) := mul_le_mul_of_nonneg_right hc hw0
    have h2 : Ctot * arrErr hI Sf k p₀ (R k) ≤ Ctot * arrErr3 hI Sf k p₀ (R k) := mul_le_mul_of_nonneg_left hwle hC0
    linarith [hE Ctot le_rfl]
  have hS : ∀ c : ℝ, c ≤ Ctot → c * arrErr3 hI Sf k p₀ (R k) ≤ 1 := fun c hc => by
    have h1 : c * arrErr3 hI Sf k p₀ (R k) ≤ (Ctot + 1) * arrErr3 hI Sf k p₀ (R k) :=
      mul_le_mul_of_nonneg_right (by linarith) hE0
    have h2 : (Ctot + 1) * arrErr3 hI Sf k p₀ (R k) ≤ (Ctot + 1) * (2 * hiErr Sf k) :=
      mul_le_mul_of_nonneg_left hE1 (by linarith)
    have h4 : 2 * (Ctot + 1) * hiErr Sf k ≤ 1 := hsmall Sf (by omega) k
    nlinarith
  refine Or.inr (Or.inl ⟨arrM hI Sf k p₀ fr, arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) (R k), trivial,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
  · exact hsm Sf (TH n1 (by omega)) k p₀ fr _ hAH
  · intro v hv
    exact ⟨hrd Sf (TH n3 (by omega)) k p₀ fr _ hAH _ (hE c3 (by linarith)) v hv,
      hwt Sf (TH n4 (by omega)) k p₀ fr _ hAH _ (hEw c4 (by linarith)) v hv⟩
  · exact hbase Sf (TH n2 (by omega)) k p₀ fr _ hAH
  · exact hco Sf (TH n5 (by omega)) k p₀ fr _ hAH (hS c5 (by linarith)) _ (hE c5 (by linarith))
  · exact hre Sf (TH n6 (by omega)) k p₀ fr _ hAH (hS c6 (by linarith)) _ (hE c6 (by linarith))
  · intro h
    simp [arrM, mdlArr] at h
  · exact hcc Sf (TH n7 (by omega)) k p₀ fr _ hAH (hS c7 (by linarith)) _ (hE c7 (by linarith))
  · exact hatG' k p₀ fr _ hAH
  · exact amFlatGood_mono hN0 le_rfl le_rfl (hgd Sf (TH n9 (by omega)) k p₀ fr _ hAH)

/-- **M3 regimes (b), (c) below a threshold `T₂`** (from the generalised M4 lemmas; the proof of
`models_bulkHigh'` with the region hypothesis replaced by `HiGen`). `T₂ = (32 (|Cd| + 1))⁻⁴` comes from the constant `Cd`
of `loIV_realize` (the coarse realisation needs `128 Cd τ min(R, S t) ≤ 1`). -/
theorem lo_high_region (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ T > 0, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y,
        RegionModels hI Sf Yc.ah κ chartY (fun k t x => RegBulkLow hI Sf k t x ∧
          loB t * (Sf.datum hI k).LT < (Sf.datum hI k).ρ x ∧ t < T) := by
  obtain ⟨n1, hsmV⟩ := loV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n2, hsmIV⟩ := loIV_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n3, c3, hrdV⟩ := loV_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n4, c4, hrdIV⟩ := loIV_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n5, c5, hkV⟩ := loV_kernel hI hF Yc hY C K Kt Cp
  obtain ⟨n6, hneL⟩ := loIV_nonempty hI hF Yc hY C K Kt Cp
  obtain ⟨n7, c7, hwV⟩ := loV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n8, c8, hwIV⟩ := loIV_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n9, hbV⟩ := loV_base hI hF Yc hY C K Kt Cp
  obtain ⟨n10, hbIV⟩ := loIV_base hI hF Yc hY C K Kt Cp
  obtain ⟨n11, c11, hcoV⟩ := loV_coinc hI hF Yc hY C K Kt Cp
  obtain ⟨n12, c12, hcoIV⟩ := loIV_coinc hI hF Yc hY C K Kt Cp
  obtain ⟨n13, c13, hreV⟩ := loV_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n14, c14, hreIV⟩ := loIV_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n15, Ck, hcov⟩ := loV_cover hI hF Yc hY C K Kt Cp
  obtain ⟨n16, c16, hccV⟩ := loV_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n17, c17, hccIV⟩ := loIV_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n18, hat⟩ := lo_atlas hI hF Yc hY C K Kt Cp
  obtain ⟨n19, hgV⟩ := loV_good hI hF Yc hY C K Kt Cp
  obtain ⟨n20, hgIV⟩ := loIV_good hI hF Yc hY C K Kt Cp
  obtain ⟨n21, hRX⟩ := hiRX_ge hI (modelRlo Yc.ah)
  obtain ⟨n22, hcapG⟩ := loC_hiGen hI
  obtain ⟨nR, hR32⟩ := ars_R32 hI
  obtain ⟨n23, hcapS⟩ := ars_errRX_small hI (128 * |c13|)
  obtain ⟨D4, hD4def⟩ : ∃ D4 : ℝ, D4 = |c14| + 1 := ⟨_, rfl⟩
  have hD4 : 0 < D4 := by rw [hD4def]; positivity
  have hc14 : c14 ≤ D4 := by rw [hD4def]; linarith [le_abs_self c14]
  refine ⟨(1 / (32 * D4)) ^ 4, by positivity, ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 +
      n15 + n16 + n17 + n18 + n19 + n20 + n21 + n22 + nR + n23 := ⟨_, rfl⟩
  refine ⟨N, fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  have TH : ∀ n, n ≤ N → TailHyp C K Kt Cp n Sf := fun n hn => ⟨hC, hK, hT, hn.trans hN⟩
  obtain ⟨Ctot, hCdef⟩ : ∃ Ctot : ℝ, Ctot = |c3| + |c4| + |c5| + |c7| + |c8| + |c11| + |c12| + |c13| + |c14| +
      |c16| + |c17| := ⟨_, rfl⟩
  have a3 := abs_nonneg c3; have a4 := abs_nonneg c4; have a5 := abs_nonneg c5; have a7 := abs_nonneg c7
  have a8 := abs_nonneg c8; have a11 := abs_nonneg c11; have a12 := abs_nonneg c12; have a13 := abs_nonneg c13
  have a14 := abs_nonneg c14; have a16 := abs_nonneg c16; have a17 := abs_nonneg c17
  have b3 := le_abs_self c3; have b4 := le_abs_self c4; have b5 := le_abs_self c5; have b7 := le_abs_self c7
  have b8 := le_abs_self c8; have b11 := le_abs_self c11; have b12 := le_abs_self c12; have b13 := le_abs_self c13
  have b14 := le_abs_self c14; have b16 := le_abs_self c16; have b17 := le_abs_self c17
  have hC0 : 0 ≤ Ctot := by rw [hCdef]; positivity
  obtain ⟨cX, hcX, hat'⟩ := hat Sf (TH n18 (by omega))
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨r₂, CA, hr₂, hatG⟩ := hat' c₀ hc₀ A hA
  obtain ⟨hatV, hatIV⟩ := hatG G hG hraw
  have hεX : Tendsto (fun k => Ctot * (2 * hiErr Sf k)) atTop (𝓝 0) := by
    simpa using ((hiErr_tendsto hI Sf).const_mul 2).const_mul Ctot
  refine ⟨hiRX Sf, fun k => Ctot * (2 * hiErr Sf k), 0, hiRX_tendsto hI Sf, hεX, hRX Sf (by omega),
    fun R ε hR hε _ => ?_⟩
  have hηt : Tendsto (fun t : ℝ => Ctot * |(loB t)⁻¹|) (𝓝[>] 0) (𝓝 0) := by
    simpa using loB_inv_tendsto.const_mul Ctot
  refine ⟨fun σ => Ck + 2 / σ, fun t => Ctot * |(loB t)⁻¹|, fun _ => 16, hiDc, fun _ => 0, 16, 6, r₂, CA,
    fun t => mul_nonneg hC0 (abs_nonneg _), hηt, hr₂, ?_⟩
  intro t ht k x hx
  obtain ⟨hxL, hxB, htT⟩ := hx
  obtain ⟨p₀, rfl⟩ := lo_lift hI Sf k t (hR32 Sf (by omega) k) _ hxL
  obtain ⟨hR1, hR2⟩ := hR k
  have hε2 : Ctot * (2 * hiErr Sf k) ≤ ε k := hε k
  have he0 := hiErr_nonneg Sf k
  have hRk0 : 0 ≤ R k := by linarith [four_lt_modelRlo Yc.ah]
  by_cases hc : hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P
  · -- (c) capped good type (v), `τ = hiErr`
    have hτ := hcapG Sf (by omega) t ht k p₀ hxB hc (R k) hR2
    have hεk : ∀ c : ℝ, c ≤ Ctot → c * (hiErr Sf k + hiErr Sf k) ≤ ε k := fun c hc' => by
      have h1 : c * (hiErr Sf k + hiErr Sf k) ≤ Ctot * (hiErr Sf k + hiErr Sf k) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
      linarith
    have hsV : 128 * c13 * hiErr Sf k * R k ≤ 1 := by
      have h1 : hiErr Sf k * R k ≤ hiErr Sf k * hiRX Sf k := mul_le_mul_of_nonneg_left hR2 he0
      have h2 : 128 * c13 * hiErr Sf k * R k ≤ 128 * |c13| * (hiErr Sf k * R k) := by
        have : 0 ≤ hiErr Sf k * R k := mul_nonneg he0 hRk0
        nlinarith
      have h3 : 128 * |c13| * (hiErr Sf k * R k) ≤ 128 * |c13| * (hiErr Sf k * hiRX Sf k) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 := hcapS Sf (by omega) k
      linarith
    refine Or.inr (Or.inl ⟨hiMV hI Sf k p₀, hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) (R k), trivial,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
    · exact hsmV Sf (TH n1 (by omega)) k p₀ (R k) hR1 hR2 _ hτ
    · intro v hv
      exact ⟨hrdV Sf (TH n3 (by omega)) k p₀ (R k) hR1 hR2 _ hτ (ε k) (hεk c3 (by linarith)) v hv,
        hwV Sf (TH n7 (by omega)) k p₀ (R k) hR1 hR2 _ hτ (ε k) (hεk c7 (by linarith)) v hv⟩
    · exact hbV Sf (TH n9 (by omega)) k p₀ (R k) hR1 hR2 _ hτ
    · exact hcoV Sf (TH n11 (by omega)) k p₀ (R k) hR1 hR2 _ hτ (ε k) (hεk c11 (by linarith))
    · exact hreV Sf (TH n13 (by omega)) k p₀ (R k) hR1 hR2 _ hτ hsV (ε k) (hεk c13 (by linarith))
    · intro _
      exact ⟨hkV Sf (TH n5 (by omega)) k p₀ (R k) hR1 hR2 _ hτ (ε k) (hεk c5 (by linarith)) κ hκ,
        hcov Sf (TH n15 (by omega)) k p₀ (R k) hR1 hR2 _ hτ⟩
    · exact hccV Sf (TH n16 (by omega)) k p₀ (R k) hR1 hR2 _ hτ (ε k) (hεk c16 (by linarith))
    · exact hatV k p₀ (R k) hR1 hR2 _ hτ
    · exact hgV Sf (TH n19 (by omega)) k p₀ t ht hc
  · -- (b) coarse type (iv), `τ = 1/loB t`
    have hlt : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t := lt_of_not_ge hc
    obtain ⟨hτ, hτ0⟩ := loB_hiGen hI Sf t ht k p₀ hxB (R k)
    have hτ' : HiGen hI Sf k p₀ (loB t)⁻¹ 0 := ⟨hτ.1, hτ.2.1, by norm_num⟩
    have hne := hneL Sf (TH n6 (by omega)) k p₀ _ hτ' t ht hlt
    have hε' : ∀ c : ℝ, c ≤ Ctot → c * (hiErr Sf k + (loB t)⁻¹) ≤ ε k + Ctot * |(loB t)⁻¹| := fun c hc' => by
      have h1 : c * (hiErr Sf k + (loB t)⁻¹) ≤ Ctot * (hiErr Sf k + (loB t)⁻¹) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
      have h2 : Ctot * (loB t)⁻¹ ≤ Ctot * |(loB t)⁻¹| := mul_le_mul_of_nonneg_left (le_abs_self _) hC0
      have h3 : 0 ≤ Ctot * hiErr Sf k := mul_nonneg hC0 he0
      linarith
    have hsIV : 128 * c14 * (loB t)⁻¹ * min (R k) (modelS t) ≤ 1 := by
      have hm0 : 0 ≤ min (R k) (modelS t) := le_min hRk0 (by linarith [modelS_ge_two ht])
      have h1 : (loB t)⁻¹ * min (R k) (modelS t) ≤ (loB t)⁻¹ * modelS t :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hτ0.le
      have ha : 0 ≤ (loB t)⁻¹ * min (R k) (modelS t) := mul_nonneg hτ0.le hm0
      have h2 : 128 * c14 * (loB t)⁻¹ * min (R k) (modelS t) ≤ 128 * D4 * ((loB t)⁻¹ * min (R k) (modelS t)) := by
        nlinarith
      have h3 : 128 * D4 * ((loB t)⁻¹ * min (R k) (modelS t)) ≤ 128 * D4 * ((loB t)⁻¹ * modelS t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 := ars_loB_real_small ht.1 hD4 htT
      linarith
    refine Or.inr (Or.inr ⟨hiMIV hI Sf k p₀ t hne,
      hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min (R k) (modelS t)), rfl,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
    · exact hsmIV Sf (TH n2 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ
    · intro v hv
      exact ⟨hrdIV Sf (TH n4 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ _ (hε' c4 (by linarith)) v hv,
        hwIV Sf (TH n8 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ _ (hε' c8 (by linarith)) v hv⟩
    · exact hbIV Sf (TH n10 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ
    · exact hcoIV Sf (TH n12 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ _ (hε' c12 (by linarith))
    · exact hreIV Sf (TH n14 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ hsIV _ (hε' c14 (by linarith))
    · intro h
      simp [hiMIV, mdlIV] at h
    · exact hccIV Sf (TH n17 (by omega)) k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ _ (hε' c17 (by linarith))
    · exact hatIV k p₀ t ht hlt hne (R k) hR1 hR2 _ hτ
    · exact hgIV Sf (TH n20 (by omega)) k p₀ t ht hlt hne

/-- **M3 from its clause lemmas** (same statement as `models_bulkLow`). -/
theorem models_bulkLow' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegBulkLow hI Sf) := by
  obtain ⟨N1, h1⟩ := lo_arr_region hI hF Yc hY C K Kt Cp
  obtain ⟨T, hT0, N2, h2⟩ := lo_high_region hI hF Yc hY C K Kt Cp
  obtain ⟨N3, h3⟩ := triv_region hI Yc C K Kt Cp T hT0
  refine ⟨max N1 (max N2 N3), fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  refine RegionModels.mono_reg (fun k t x hx => ?_)
    (((h1 Sf hC hK hT ((le_max_left _ _).trans hN) κ hκ chartY).or
      (h2 Sf hC hK hT (((le_max_left _ _).trans (le_max_right _ _)).trans hN) κ hκ chartY)).or
      (h3 Sf hC hK hT (((le_max_right _ _).trans (le_max_right _ _)).trans hN) κ hκ chartY))
  rcases le_or_gt ((Sf.datum hI k).ρ x) (loB t * (Sf.datum hI k).LT) with h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · rcases lt_or_ge t T with h' | h'
    · exact Or.inl (Or.inr ⟨hx, h, h'⟩)
    · exact Or.inr h'

end Approx
end EinsteinSmallDiameter
