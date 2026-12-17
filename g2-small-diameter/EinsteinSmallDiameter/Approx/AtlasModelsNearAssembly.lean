import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScales
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmooth
import EinsteinSmallDiameter.Approx.AtlasModelsArrReading
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeight
import EinsteinSmallDiameter.Approx.AtlasModelsArrDeck
import EinsteinSmallDiameter.Approx.AtlasModelsArrCompat
import EinsteinSmallDiameter.Approx.AtlasModelsArrAtlas
import EinsteinSmallDiameter.Approx.AtlasModelsArrGood
import EinsteinSmallDiameter.Approx.AtlasModelsArrScales
import EinsteinSmallDiameter.Approx.AtlasModelsNearTriv

/-!
# M2 (`models_near`) from its clause lemmas

Assembled from the clause lemmas
of the files `AtlasModelsArr*.lean`, `AtlasModelsNearTriv.lean` and
`AtlasModelsDefsNearFields.lean`. Region `RegNear` (`ρ ≤ L_T/32`, `g_s < tρ`), split at a threshold `T`:
* `t < T`, `T = min (nearT0 R₁) ((16 D)⁻⁴)` with `D = Ctot + 1` (`Ctot` the sum of the lemma constants): the COARSE array
  model `arrM` (third alternative of `ModelAt`, size `min R (S t)`, bounds `Ncs = 2(⌈1/32⌉ + 1) = 4`, `Cus = 2`,
  `η t = Ctot · 8|t|^{1/4}`). The second threshold makes `Ca · arrErr3 ≤ hiErr·D + 8 D t^{1/4} ≤ 1`, the smallness the
  (A4), (B3′), (B4′) lemmas need (the transition stays in the unsquashed ball);
* `t ≥ T`: the trivial model `mdlTriv` (`triv_region`, third alternative, bounds `1, 1`, `η t = Eb` for `t ≥ T`, `0` below;
  region-independent, also used by M3).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- `Ctot · 8|t|^{1/4} → 0` as `t → 0⁺`. -/
theorem near_eta_tendsto (Ctot : ℝ) :
    Tendsto (fun t : ℝ => Ctot * (8 * |t| ^ (1 / 4 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => Ctot * (8 * |t| ^ (1 / 4 : ℝ))) (𝓝 0)
      (𝓝 (Ctot * (8 * |(0 : ℝ)| ^ (1 / 4 : ℝ)))) :=
    ((((continuous_abs.tendsto 0).rpow_const (Or.inr (by norm_num))).const_mul 8).const_mul Ctot)
  have h00 : Ctot * (8 * |(0 : ℝ)| ^ (1 / 4 : ℝ)) = 0 := by
    rw [abs_zero, Real.zero_rpow (by norm_num)]; ring
  rw [h00] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **M2 below the threshold** (from the array lemmas): the coarse array model, for `t < T` with a threshold
`0 < T ≤ nearT0 R₁` chosen from the lemma constants. -/
theorem near_arr_region (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (R₁ : ℝ) (hR₁pos : 0 < R₁)
    (hR₁ : ∀ N, (Is N).P.R = R₁ * (Is N).P.gs) :
    ∃ T > 0, T ≤ nearT0 R₁ ∧
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y,
        RegionModels hI Sf Yc.ah κ chartY (fun k t x => RegNear hI Sf k t x ∧ t < T) := by
  obtain ⟨n1, hsm⟩ := arr_smooth hI hF Yc hY C K Kt Cp
  obtain ⟨n2, hbase⟩ := arr_base hI hF Yc hY C K Kt Cp
  obtain ⟨n3, c3, hrd⟩ := arr_reading hI hF Yc hY C K Kt Cp
  obtain ⟨n4, c4, hwt⟩ := arr_weight hI hF Yc hY C K Kt Cp
  obtain ⟨n5, c5, hco⟩ := arr_coinc hI hF Yc hY C K Kt Cp
  obtain ⟨n6, c6, hre⟩ := arr_realize hI hF Yc hY C K Kt Cp
  obtain ⟨n7, c7, hcc⟩ := arr_compat hI hF Yc hY C K Kt Cp
  obtain ⟨n8, hat⟩ := arr_atlas hI hF Yc hY C K Kt Cp
  obtain ⟨n9, hgd⟩ := arr_good hI hF Yc hY C K Kt Cp
  obtain ⟨n10, hah⟩ := near_arrHyp hI
  obtain ⟨n11, hRX⟩ := hiRX_ge hI (modelRlo Yc.ah)
  obtain ⟨Ctot, hCdef⟩ : ∃ Ctot : ℝ, Ctot = |c3| + |c4| + |c5| + |c6| + |c7| := ⟨_, rfl⟩
  have a3 := abs_nonneg c3; have a4 := abs_nonneg c4; have a5 := abs_nonneg c5; have a6 := abs_nonneg c6
  have a7 := abs_nonneg c7
  have b3 := le_abs_self c3; have b4 := le_abs_self c4; have b5 := le_abs_self c5; have b6 := le_abs_self c6
  have b7 := le_abs_self c7
  have hC0 : 0 ≤ Ctot := by rw [hCdef]; positivity
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Ctot + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hDdef]; linarith
  obtain ⟨n12, hsmall⟩ := ars_err_small hI (2 * D)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = min (nearT0 R₁) ((1 / (16 * D)) ^ 4) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; exact lt_min (nearT0_pos R₁ hR₁pos) (by positivity)
  refine ⟨T, hT0, by rw [hTdef]; exact min_le_left _ _, ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 := ⟨_, rfl⟩
  refine ⟨N, fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  have TH : ∀ n, n ≤ N → TailHyp C K Kt Cp n Sf := fun n hn => ⟨hC, hK, hT, hn.trans hN⟩
  obtain ⟨cX, hcX, hat'⟩ := hat Sf (TH n8 (by omega))
  refine ⟨cX, hcX, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  obtain ⟨r₂, CA, hr₂, hatG⟩ := hat' c₀ hc₀ A hA
  have hatG' := hatG G hG hraw
  have hεX : Tendsto (fun k => Ctot * hiErr Sf k) atTop (𝓝 0) := by
    simpa using (hiErr_tendsto hI Sf).const_mul Ctot
  refine ⟨hiRX Sf, fun k => Ctot * hiErr Sf k, 0, hiRX_tendsto hI Sf, hεX, hRX Sf (by omega),
    fun R ε hR hε _ => ?_⟩
  refine ⟨fun _ => 0, fun t => Ctot * (8 * |t| ^ (1 / 4 : ℝ)), fun _ => 0, fun _ => 0, fun _ => 0,
    2 * (⌈(1 / 32 : ℝ)⌉₊ + 1), 2, r₂, CA, fun t => mul_nonneg hC0 (by positivity), near_eta_tendsto Ctot, hr₂, ?_⟩
  intro t ht k x hx
  obtain ⟨hxN, htT⟩ := hx
  have htN : t < nearT0 R₁ := lt_of_lt_of_le htT (by rw [hTdef]; exact min_le_left _ _)
  have ht1 : t < (1 / (16 * D)) ^ 4 := lt_of_lt_of_le htT (by rw [hTdef]; exact min_le_right _ _)
  obtain ⟨p₀, rfl⟩ := near_lift hI Sf R₁ hR₁ t ht htN k x hxN
  obtain ⟨fr, hfr⟩ := arr_frame (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
  obtain ⟨hR1, hR2⟩ := hR k
  obtain ⟨hAH, hE0, hE1, hN0⟩ :=
    hah Sf (by omega) Yc.ah R₁ hR₁ t ht htN k p₀ hxN fr hfr (R k) hR1 hR2
  obtain ⟨hw0, -, hwle⟩ := arrErr_le_arrErr3 hI Sf k p₀ (show (1 : ℝ) ≤ min (R k) (modelS t) by
    linarith [hAH.2.1])
  have h3 : |t| = t := abs_of_pos ht.1
  have hE : ∀ c : ℝ, c ≤ Ctot → c * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤
      ε k + Ctot * (8 * |t| ^ (1 / 4 : ℝ)) := fun c hc => by
    have h1 : c * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤
        Ctot * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) := mul_le_mul_of_nonneg_right hc hE0
    have h2 : Ctot * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤
        Ctot * (hiErr Sf k + 8 * t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hE1 hC0
    rw [h3]
    have h4 : Ctot * hiErr Sf k ≤ ε k := hε k
    linarith
  have hEw : ∀ c : ℝ, c ≤ Ctot → c * arrErr hI Sf k p₀ (min (R k) (modelS t)) ≤
      ε k + Ctot * (8 * |t| ^ (1 / 4 : ℝ)) := fun c hc => by
    have h1 : c * arrErr hI Sf k p₀ (min (R k) (modelS t)) ≤
        Ctot * arrErr hI Sf k p₀ (min (R k) (modelS t)) := mul_le_mul_of_nonneg_right hc hw0
    have h2 : Ctot * arrErr hI Sf k p₀ (min (R k) (modelS t)) ≤
        Ctot * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) := mul_le_mul_of_nonneg_left hwle hC0
    linarith [hE Ctot le_rfl]
  -- smallness `c · arrErr3 ≤ 1` for the transition lemmas
  have hS : ∀ c : ℝ, c ≤ Ctot → c * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤ 1 := fun c hc => by
    have h1 : c * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤
        D * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) :=
      mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) hE0
    have h2 : D * arrErr3 hI Sf k p₀ (min (R k) (modelS t)) ≤ D * (hiErr Sf k + 8 * t ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hE1 hD0.le
    have h4 : 2 * D * hiErr Sf k ≤ 1 := hsmall Sf (by omega) k
    have h5 : D * (8 * t ^ (1 / 4 : ℝ)) ≤ 1 / 2 := ars_near_real_small ht.1 hD0 ht1
    nlinarith
  refine Or.inr (Or.inr ⟨arrM hI Sf k p₀ fr,
    arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) (min (R k) (modelS t)), rfl,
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

/-- **The trivial model above a threshold** (from the trivial-model lemmas T1–T8): for every `T0 > 0`, every
point with `t ≥ T0` (no other condition: the trivial model is region-independent) has the trivial model, third
alternative, bounds `1, 1`, `η t = Eb` for `t ≥ T0` and `0` below. Used by M2 (`t ≥ T`) and by M3 (`t ≥ T₂`). -/
theorem triv_region (hI : FamilyScales Is) (Yc : CoreY) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (T0 : ℝ)
    (hT0 : 0 < T0) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y,
        RegionModels hI Sf Yc.ah κ chartY (fun _ t _ => T0 ≤ t) := by
  obtain ⟨n11, hRX⟩ := hiRX_ge hI (modelRlo Yc.ah)
  refine ⟨n11, fun Sf _ _ _ hN κ _ chartY => ?_⟩
  refine ⟨1 / 2, by norm_num, fun c₀ hc₀ A hA G hG hraw => ?_⟩
  subst hG
  have hc0 : 0 < G.c₀ := hc₀.1
  have hc1 : G.c₀ < 1 := by linarith [hc₀.2]
  obtain ⟨Smax, hSdef⟩ : ∃ Smax : ℝ, Smax = max 2 (modelS T0) := ⟨_, rfl⟩
  have hS2 : 2 ≤ Smax := by rw [hSdef]; exact le_max_left _ _
  obtain ⟨e1, h1⟩ := triv_readwt G.c₀ hc0 hc1 A hA Smax hS2
  obtain ⟨e2, h2⟩ := triv_coinc G.c₀ hc0 hc1 A hA Smax hS2
  obtain ⟨e3, h3⟩ := triv_realize G.c₀ hc0 hc1 A hA Smax hS2
  obtain ⟨e4, h4⟩ := triv_compat G.c₀ hc0 hc1 A hA Smax hS2
  obtain ⟨r₂, CA, hr₂, h5⟩ := triv_atlas G.c₀ hc0 hc1 A hA Smax hS2
  obtain ⟨Eb, hEbdef⟩ : ∃ Eb : ℝ, Eb = |e1| + |e2| + |e3| + |e4| := ⟨_, rfl⟩
  have hEb0 : 0 ≤ Eb := by rw [hEbdef]; positivity
  have he1 : e1 ≤ Eb := by rw [hEbdef]; linarith [le_abs_self e1, abs_nonneg e2, abs_nonneg e3, abs_nonneg e4]
  have he2 : e2 ≤ Eb := by rw [hEbdef]; linarith [le_abs_self e2, abs_nonneg e1, abs_nonneg e3, abs_nonneg e4]
  have he3 : e3 ≤ Eb := by rw [hEbdef]; linarith [le_abs_self e3, abs_nonneg e2, abs_nonneg e1, abs_nonneg e4]
  have he4 : e4 ≤ Eb := by rw [hEbdef]; linarith [le_abs_self e4, abs_nonneg e2, abs_nonneg e3, abs_nonneg e1]
  refine ⟨hiRX Sf, fun _ => 0, 0, hiRX_tendsto hI Sf, tendsto_const_nhds, hRX Sf hN,
    fun R ε hR hε _ => ?_⟩
  have hηt : Tendsto (fun t : ℝ => if t < T0 then (0 : ℝ) else Eb) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] 0] fun t : ℝ => if t < T0 then (0 : ℝ) else Eb := by
      filter_upwards [Ioo_mem_nhdsGT hT0] with t ht
      simp [ht.2]
    exact tendsto_const_nhds.congr' hev
  refine ⟨fun _ => 0, fun t => if t < T0 then (0 : ℝ) else Eb, fun _ => 0, fun _ => 0, fun _ => 0,
    1, 1, r₂, CA, fun t => by
      show 0 ≤ (if t < T0 then (0 : ℝ) else Eb)
      split_ifs <;> linarith, hηt, hr₂, ?_⟩
  intro t ht k x hx
  have htN : T0 ≤ t := hx
  obtain ⟨hR1, _⟩ := hR k
  have hεk : 0 ≤ ε k := hε k
  have hE : ∀ e : ℝ, e ≤ Eb → e ≤ ε k + (if t < T0 then (0 : ℝ) else Eb) := by
    intro e he
    rw [if_neg (not_lt.2 htN)]
    linarith
  have hRm2 : 2 ≤ min (R k) (modelS t) :=
    le_min (by linarith [four_lt_modelRlo Yc.ah]) (modelS_ge_two ht)
  have hRmS : min (R k) (modelS t) ≤ Smax :=
    (min_le_right _ _).trans ((modelS_anti hT0 htN).trans (by rw [hSdef]; exact le_max_right _ _))
  refine Or.inr (Or.inr ⟨mdlTriv, trivPsi (G.atlas k) x (trivLam G.c₀ Smax), rfl,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
  · exact triv_smooth G.c₀ hc0 hc1 A hA Smax hS2 _ (G.atlas k) (hraw k) x _ hRm2 hRmS
  · exact h1 _ (G.atlas k) (hraw k) x _ hRm2 hRmS _ (hE e1 he1)
  · exact triv_base G.c₀ hc0 hc1 A hA Smax hS2 _ (G.atlas k) (hraw k) x _ hRm2 hRmS
  · exact h2 _ (G.atlas k) (hraw k) x _ hRm2 hRmS _ (hE e2 he2)
  · exact h3 _ (G.atlas k) (hraw k) x _ hRm2 hRmS _ (hE e3 he3)
  · intro h
    simp [mdlTriv] at h
  · exact h4 _ (G.atlas k) (hraw k) x _ hRm2 hRmS _ (hE e4 he4)
  · exact h5 _ (G.atlas k) (hraw k) x _ hRm2 hRmS
  · exact triv_good G.c₀ hc0 hc1 A hA Smax hS2 _ (G.atlas k) (hraw k) x _ hRm2 hRmS

/-- **M2 above the threshold `nearT0`** (`triv_region` restricted). -/
theorem near_triv_region (hI : FamilyScales Is) (Yc : CoreY) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (R₁ : ℝ)
    (hR₁pos : 0 < R₁) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y,
        RegionModels hI Sf Yc.ah κ chartY (fun k t x => RegNear hI Sf k t x ∧ nearT0 R₁ ≤ t) := by
  obtain ⟨N, h⟩ := triv_region hI Yc C K Kt Cp (nearT0 R₁) (nearT0_pos R₁ hR₁pos)
  exact ⟨N, fun Sf hC hK hT hN κ hκ chartY =>
    RegionModels.mono_reg (fun k t x hx => hx.2) (h Sf hC hK hT hN κ hκ chartY)⟩

/-- **M2 from its clause lemmas** (same statement as `models_near`). -/
theorem models_near' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegNear hI Sf) := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hI.R_eq
  obtain ⟨T, hT0, -, N1, h1⟩ := near_arr_region hI hF Yc hY C K Kt Cp R₁ hR₁pos hR₁
  obtain ⟨N2, h2⟩ := triv_region hI Yc C K Kt Cp T hT0
  refine ⟨max N1 N2, fun Sf hC hK hT hN κ hκ chartY => ?_⟩
  refine RegionModels.mono_reg (fun k t x hx => ?_)
    ((h1 Sf hC hK hT ((le_max_left _ _).trans hN) κ hκ chartY).or
      (h2 Sf hC hK hT ((le_max_right _ _).trans hN) κ hκ chartY))
  rcases lt_or_ge t T with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

end Approx
end EinsteinSmallDiameter
