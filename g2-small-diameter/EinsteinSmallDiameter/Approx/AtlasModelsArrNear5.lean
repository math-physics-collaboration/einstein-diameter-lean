import EinsteinSmallDiameter.Approx.AtlasModelsArrNear3
import EinsteinSmallDiameter.Approx.AtlasModelsArrNear4
import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux5
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux5
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN7a
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN8a

/-!
# Array near-plane analysis, file 5: T2 `tra_reading_c3`

`tra_reading_c3'` (statement of the lemma T2 of `AtlasModelsTransArrAtlas`) follows from
* the far jets of order `≤ 3`, `arrF_far_jets3` (`AtlasModelsArrFarAux5`);
* the near jets `arrN_near_c3` (from the frame, the `T`-jets, `RefPhi` and `close3`: BOUNDS only, no
  closeness: `‖Dʲ R‖ ≤ Kt λʲ (A₀ + |K(A₀)||C|)` and `λ·rad v ≤ Cg`);
* two pointwise lemmas for positivity and the metric: `arrN_far_metric` (points with `rmin ≥ 2r_c`; only the VALUE of the
  reading enters, so no "eventually far" is needed and the near/far case split is exhaustive) and `arrN_near_metric`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models AHEndModel EndDefs Phi1RR2 AtlasCpt16

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **Positivity and metric at far points**. At a point `p` of the chart ball with
`rmin(arrUp v p) ≥ 2r_c` the scaled reading `R p = s⁻³ Ψ_v^*φ_app (p)` is positive with metric `≥ Cm⁻¹`.
Test/plan: `bulk_eq` at the single point `arrUp v p` gives `R p = s⁻³ (arrUp v)^*φ_add (p)` (only the value enters;
`SBLTAux2.reading_comp_at`, `arrPsi_eq_up`); the far reading `arrF_read_phi` / `arrF_phiAdd_jets3` at `j = 0` (its
hypotheses hold on the whole ball as soon as one point has `rmin ≥ 2r_c`, see the far files) gives
`‖R p − φ₀‖ ≤ 36Kφ hiErr`, `≤ δ₀` for late members (`hiErr_tendsto`); the perturbation lemma for positivity and metric
(`AtlasEndRawAux16.appRaw_generic`'s step, `pos_metric_of_lower`, or `ShellBoundsLeavesLoc` ~ line 120) with `δ₀` from the
`frame` continuity at `φ₀`. -/
theorem arrN_far_metric (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cm : ℝ), 1 ≤ Cm ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        2 * Scales.rc (Is (k + Sf.N₀)).P ≤
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) →
        IsPositive ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) ∧
          ∀ w : E7, Cm⁻¹ * ‖w‖ ^ 2 ≤ ‖frame ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) w‖ ^ 2 := by
  exact n7_far_metric hI hF Yc hY C K Kt Cp

/-- **Positivity and metric at near points**. At `p` with `rmin(arrUp v p) < 2r_c`.
Plan: frame (`arrN_frame`), `T`-jets with the inverse bound (`arrN_Tjets`), so on `U'`
`R q = (s'/s)³ (DT q)^* W(T q)`, `W = s'⁻³ Φ^*coreMap^*φ_app` (as in `arrN_near_c3` below). `W(T p)` is positive with metric
`≥ (2A₀)⁻¹` for late members: `RefPhi` of `φ_prod` (`arrN_chartRef`) and `close3` (`arrN_close3`, `|K(A₀)||err| → 0`)
with the perturbation step of `CrudeW5.crC_endApp'` (`AtlasModelsCoreReadingCrudeAuxW5a`, the same situation). Then
`t•pullAlt L ω` with `t > 0`, `L` invertible (`‖w‖ ≤ Cn (s'/s)‖DT w‖`) is positive (`isPositive_pullAlt`, positive
scaling) and its metric is `t^{2/3} L^*g_ω` (naturality of `frame`; `t^{2/3} = (s'/s)²`), so
`‖frame(R p) w‖² ≥ (s'/s)²(2A₀)⁻¹‖DT w‖² ≥ (2A₀Cn²)⁻¹‖w‖²`. -/
theorem arrN_near_metric (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cm : ℝ), 1 ≤ Cm ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        IsPositive ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) ∧
          ∀ w : E7, Cm⁻¹ * ‖w‖ ^ 2 ≤ ‖frame ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) w‖ ^ 2 := by
  exact n8_near_metric hI hF Yc hY C K Kt Cp

theorem hiErr_le_one' (Sf : SolFamily Is) (k : ℕ) : hiErr Sf k ≤ 1 := by
  unfold hiErr famRatio Scales.Lb
  set P := (Is (k + Sf.N₀)).P
  have h1 := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have h4 : P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  have hs : P.LT ≤ Real.sqrt (P.L2 * P.L3) := Real.le_sqrt_of_sq_le h4
  have hs0 : 0 < Real.sqrt (P.L2 * P.L3) := lt_of_lt_of_le h1 hs
  exact Real.rpow_le_one (by positivity) ((div_le_one hs0).2 hs) (by norm_num)

set_option maxHeartbeats 1600000 in
/-- **Near jets of order `≤ 3`, scale invariant** (from `arrN_frame`, `arrN_Tjets`, `arrN_chartRef`, `arrN_close3`,
`arrN_transfer3`). -/
theorem arrN_near_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Bn : ℝ), 0 ≤ Bn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun p => (hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) p‖ *
          (arrM hI Sf k p₀ fr).rad v ^ j ≤ Bn := by
  obtain ⟨A₀, hA0, hchart⟩ := arrN_chartRef hI Yc hY
  obtain ⟨N₁f, Cg, hCg, hfr⟩ := arrN_frame hI hF Yc hY C K Kt Cp
  obtain ⟨N₁t, Cn₀, hCn₀, htj⟩ := arrN_Tjets hI hF Yc hY C K Kt Cp Cg
  obtain ⟨Kt', hKt', htr⟩ := arrN_transfer3 Cn₀
  obtain ⟨Ne, hε⟩ := BulkTorsion.bt_eps_small hI 1 one_pos
  set e₀ : ℝ := A₀ + |K A₀| * |C| with he₀
  refine ⟨max (max N₁f N₁t) ⌈Ne⌉₊, Kt' * Cg ^ 3 * e₀, by positivity,
    fun Sf hT k p₀ fr Rm hA v hv p hp hnear j hj => ?_⟩
  have hN : max (max N₁f N₁t) ⌈Ne⌉₊ ≤ Sf.N₀ := hT.2.2.2
  have hTf : TailHyp C K Kt Cp N₁f Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTt : TailHyp C K Kt Cp N₁t Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hNe : Ne ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 : ⌈Ne⌉₊ ≤ k + Sf.N₀ := le_trans (le_trans (le_max_right _ _) hN) (Nat.le_add_left _ _)
    exact (Nat.le_ceil Ne).trans (by exact_mod_cast h1)
  obtain ⟨hε0, -, hE1⟩ := hε (k + Sf.N₀) hNe
  obtain ⟨Fm, n₀, north, x₀, ψ₀, s', Φ, Λ, h, T, U, hfrm, hs's, hsrad, hs'rad, hsRm, hsx⟩ :=
    hfr Sf hTf k p₀ fr Rm hA v hv p hp hnear
  obtain ⟨U', hU'U, hU'o, hpU', hTj, -⟩ :=
    htj Sf hTt k p₀ fr Rm hA v hv p hp Fm n₀ north x₀ ψ₀ s' Φ Λ h T U hfrm hs's hs'rad
  obtain ⟨hΦ, hΦe, hGH, h2s, hΛ, hΛl, hcb, hUo, hpU, hTsm, hTU, hfac⟩ := hfrm
  obtain ⟨hreg, hRef⟩ := hchart (k + Sf.N₀) Φ n₀ north x₀ ψ₀ s' hΦ hGH h2s hΦe
  set s := hiS hI Sf k p₀ with hsdef
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hs'0 : 0 < s' := hGH.1
  obtain ⟨hGc, hGj⟩ := arrN_close3 Sf k Fm Φ hs'0 hΦ hreg hRef
  have hTsm' : ContDiffOn ℝ ∞ T U' := hTsm.mono hU'U
  have hTU' : ∀ q ∈ U', T q ∈ ball (0 : E7) 1 := fun q hq => hTU q (hU'U hq)
  -- the form `W = s'⁻³ Φ^*coreMap^*φ_app` on the unit ball
  set B0 : E7 → Alt 3 := fun w => s'⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) w
    with hB0
  set W : E7 → Alt 3 := fun w => B0 w + arrNG Sf k Fm Φ s' w with hWdef
  have hRΦ : ContDiff ℝ ∞ (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)) :=
    reading_cd_top Φ hΦ _ (phiProd_smooth _ _)
  have hB0c : ContDiff ℝ ∞ B0 := hRΦ.const_smul _
  have hWc : ContDiff ℝ ∞ W := hB0c.add hGc
  have hB0j : ∀ w ∈ ball (0 : E7) 1, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i B0 w‖ ≤ A₀ :=
    fun w hw i hi => jets_of_holder hA0.le hRef.2.1 i hi w hw
  have herr : |(Sf.S k).err| ≤ |C| := by
    rw [Sf.err_eq k, hT.1, mul_assoc, abs_mul]
    have hE0 := arrR_E_nonneg hI (k + Sf.N₀)
    rw [abs_of_nonneg hE0]
    have := abs_nonneg C
    nlinarith
  have hKA : Sf.K = K := hT.2.1
  have hWj : ∀ w ∈ ball (0 : E7) 1, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i W w‖ ≤ e₀ := by
    intro w hw i hi
    rw [hWdef, show (fun w => B0 w + arrNG Sf k Fm Φ s' w) = B0 + arrNG Sf k Fm Φ s' from rfl,
      iteratedFDeriv_add_apply (hB0c.contDiffAt.of_le (by simp)) (hGc.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    have h2 := hGj w hw i hi
    rw [show Sf.K A₀ = K A₀ from congrFun hKA A₀] at h2
    have h3 : |K A₀| * |(Sf.S k).err| ≤ |K A₀| * |C| := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
    rw [he₀]; linarith [hB0j w hw i hi]
  have he₀0 : 0 ≤ e₀ := by positivity
  set lam := s / s' with hlamdef
  have hlam1 : 1 ≤ lam := (one_le_div hs'0).2 hs's
  have hlam0 : 0 < lam := by linarith
  have hH := htr W e₀ he₀0 (hWc.contDiffOn.of_le (by simp)) hWj T U' lam hU'o hTsm' hTU' hlam0
    (fun q hq i h1 h4 => hTj q hq i h1 h4) p hpU' j hj
  set H : E7 → Alt 3 := fun q ↦ pullAlt (fderiv ℝ T q) (W (T q)) with hHdef
  set c : ℝ := s⁻¹ ^ 3 * s' ^ 3 with hcdef
  -- the identity `R = c • H` near `p`
  have hTd : ∀ q ∈ U', DifferentiableAt ℝ T q := fun q hq =>
    (hTsm'.contDiffAt (hU'o.mem_nhds hq)).differentiableAt (by simp)
  have hΦd : ∀ q, MDifferentiableAt 𝓘₇ 𝓘₇ Φ q := fun q => (hΦ q).mdifferentiableAt (by simp)
  have hss : s'⁻¹ ^ 3 * s' ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs'0.ne', one_pow]
  have hid : (fun p => s⁻¹ ^ 3 •
      chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) =ᶠ[𝓝 p]
      fun q => c • H q := by
    filter_upwards [hU'o.mem_nhds hpU'] with q hq
    have hgerm : (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) =ᶠ[𝓝 q]
        (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) := by
      filter_upwards [hU'o.mem_nhds hq] with q' hq'
      have hq'' := hU'U hq'
      show arrPsi (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) Rm v q' = _
      rw [arrPsi_eq_up (Is (k + Sf.N₀)) p₀ fr s _ Rm hv q', hfac q' hq'', bulkMap_invariant]
      exact (hcb (T q') (hTU q' hq'')).symm
    have hcm : MDifferentiableAt 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Φ (T q)) :=
      (coreMap_smooth (Is (k + Sf.N₀)) Fm (Φ (T q))).mdifferentiableAt (by simp)
    have hΦTd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun q' ↦ Φ (T q')) q := (hΦd _).comp q (hTd q hq).mdifferentiableAt
    have e1 : chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ q =
        pullAlt (fderiv ℝ T q) (chartReading Φ
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Sf.S k).φ) (T q)) := by
      rw [reading_congr _ hgerm]
      show chartReading (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) (Sf.S k).φ q = _
      rw [SBLTAux2.reading_comp_at (Φ := fun q' ↦ Φ (T q')) (p := q) hcm hΦTd]
      exact AtlasCpt23.reading_comp_at Φ _ T q (hTd q hq) (hΦd _)
    have e2 : chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Sf.S k).φ) (T q) =
        s' ^ 3 • W (T q) := by
      simp only [hWdef, hB0]
      unfold arrNG
      rw [← smul_add, add_sub_cancel, smul_smul, mul_comm, hss, one_smul]
    show s⁻¹ ^ 3 • chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ q = c • H q
    rw [e1, e2, pullAlt_smul_right, smul_smul]
  have hTa : ContDiffAt ℝ ∞ T p := hTsm'.contDiffAt (hU'o.mem_nhds hpU')
  have hHc : ContDiffAt ℝ 3 H p := pull_contDiffAt (m := 3) hTa (hWc.contDiffAt.of_le (by simp))
  rw [(hid.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply' (hHc.of_le (by exact_mod_cast hj)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hclam : c * lam ^ (3 + j) = lam ^ j := by
    rw [hcdef, hlamdef, pow_add, div_pow, ← mul_assoc, mul_div_assoc', inv_pow, inv_mul_eq_div]
    field_simp
  obtain ⟨hr1, hr2⟩ := rad_bounds (arrM hI Sf k p₀ fr) (by linarith [hA.2.1]) hv
  set r := (arrM hI Sf k p₀ fr).rad v with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by have := hA.2.1; positivity) hr1
  have hlr : lam * r ≤ Cg := by
    rw [hlamdef, div_mul_eq_mul_div, div_le_iff₀ hs'0]; linarith
  have hlrj : (lam * r) ^ j ≤ Cg ^ 3 :=
    (pow_le_pow_left₀ (by positivity) hlr j).trans (pow_le_pow_right₀ hCg hj)
  calc c * ‖iteratedFDeriv ℝ j H p‖ * r ^ j ≤ c * (Kt' * lam ^ (3 + j) * e₀) * r ^ j := by gcongr
    _ = Kt' * (lam * r) ^ j * e₀ := by rw [mul_pow, ← hclam]; ring
    _ ≤ Kt' * Cg ^ 3 * e₀ := by gcongr

/-- **T2 `tra_reading_c3`** (from `arrF_far_jets3`, `arrN_near_c3`, `arrN_far_metric`, `arrN_near_metric`,
`arr_smooth'`; same statement as the lemma). -/
theorem tra_reading_c3' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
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
  obtain ⟨N1, hsm⟩ := arr_smooth' hI hF Yc hY C K Kt Cp
  obtain ⟨N2, Kf, hKf, hfar⟩ := arrF_far_jets3 hI hF Yc hY C K Kt Cp
  obtain ⟨N3, Bn, hBn, hnear⟩ := arrN_near_c3 hI hF Yc hY C K Kt Cp
  obtain ⟨N4, Cm1, hCm1, hfm⟩ := arrN_far_metric hI hF Yc hY C K Kt Cp
  obtain ⟨N5, Cm2, hCm2, hnm⟩ := arrN_near_metric hI hF Yc hY C K Kt Cp
  set Bc : ℝ := ‖stdPhi‖ + Kf + Bn with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨max (max (max N1 N2) (max N3 N4)) N5, Bc + Cm1 + Cm2 + 1, by linarith,
    fun Sf hT k p₀ fr Rm hA v hv => ?_⟩
  have hN : max (max (max N1 N2) (max N3 N4)) N5 ≤ Sf.N₀ := hT.2.2.2
  have hT1 : TailHyp C K Kt Cp N1 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hT2 : TailHyp C K Kt Cp N2 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hT3 : TailHyp C K Kt Cp N3 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hT4 : TailHyp C K Kt Cp N4 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hT5 : TailHyp C K Kt Cp N5 Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  set R : E7 → Alt 3 := fun p => (hiS hI Sf k p₀)⁻¹ ^ 3 •
    chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p with hRdef
  have hRc : ContDiff ℝ ∞ R :=
    (reading_cd_top _ (hsm Sf hT1 k p₀ fr Rm hA v) _ (Sf.S k).smooth).const_smul _
  obtain ⟨hr1, hr2⟩ := rad_bounds (arrM hI Sf k p₀ fr) (by linarith [hA.2.1]) hv
  set r := (arrM hI Sf k p₀ fr).rad v with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by have := hA.2.1; positivity) hr1
  have hFr : arrReadF hI Sf k p₀ fr Rm v = fun p => R p - stdPhi := rfl
  have hFc : ContDiff ℝ ∞ (arrReadF hI Sf k p₀ fr Rm v) := by rw [hFr]; exact hRc.sub contDiff_const
  have hRF : R = fun p => arrReadF hI Sf k p₀ fr Rm v p + stdPhi := by
    funext p; rw [hFr]; simp
  have hconst : ∀ j : ℕ, ∀ x : E7, ‖iteratedFDeriv ℝ j (fun _ : E7 => stdPhi) x‖ ≤ ‖stdPhi‖ := by
    intro j x
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  have hjets : ∀ x ∈ ball v r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j R x‖ ≤ (fun j : ℕ => Bc / r ^ j) j := by
    refine arrN_glue3 isOpen_ball ((hRc.of_le (by simp)).contDiffOn)
      (g := fun q => rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v q)))
      (c := 2 * Scales.rc (Is (k + Sf.N₀)).P) ?_ ?_
    · intro x hx hev j hj
      have h1 := hfar Sf hT2 k p₀ fr Rm hA v hv x hx hev j hj
      have h2 : ‖iteratedFDeriv ℝ j R x‖ ≤ Kf * hiErr Sf k + ‖stdPhi‖ := by
        rw [hRF, show (fun p => arrReadF hI Sf k p₀ fr Rm v p + stdPhi) =
          arrReadF hI Sf k p₀ fr Rm v + (fun _ : E7 => stdPhi) from rfl,
          iteratedFDeriv_add_apply (hFc.contDiffAt.of_le (by simp)) contDiffAt_const]
        exact (norm_add_le _ _).trans (add_le_add h1 (hconst j x))
      have h3 : Kf * hiErr Sf k ≤ Kf := by
        have := hiErr_le_one' Sf k; nlinarith [hiErr_nonneg Sf k]
      have hrj : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr2
      have hrj0 : 0 < r ^ j := by positivity
      show ‖iteratedFDeriv ℝ j R x‖ ≤ Bc / r ^ j
      rw [le_div_iff₀ hrj0]
      have : ‖iteratedFDeriv ℝ j R x‖ ≤ Bc := by rw [hBc]; linarith
      nlinarith [norm_nonneg (iteratedFDeriv ℝ j R x)]
    · intro x hx hlt j hj
      have h1 := hnear Sf hT3 k p₀ fr Rm hA v hv x hx hlt j hj
      have hrj0 : 0 < r ^ j := by positivity
      show ‖iteratedFDeriv ℝ j R x‖ ≤ Bc / r ^ j
      rw [le_div_iff₀ hrj0]
      have : Bn ≤ Bc := by rw [hBc]; linarith [norm_nonneg stdPhi]
      exact h1.trans this
  refine ⟨(hRc.of_le (by simp)).contDiffOn, fun j hj p hp => ?_, fun p hp => ?_⟩
  · have h1 := hjets p hp j hj
    have hrj0 : 0 < r ^ j := by positivity
    have h2 : ‖iteratedFDeriv ℝ j R p‖ * r ^ j ≤ Bc := by
      have := (le_div_iff₀ hrj0).1 h1; exact this
    show ‖iteratedFDeriv ℝ j R p‖ * r ^ j ≤ Bc + Cm1 + Cm2 + 1
    linarith
  · have hCi : ∀ Cm : ℝ, 1 ≤ Cm → Cm ≤ Bc + Cm1 + Cm2 + 1 → (Bc + Cm1 + Cm2 + 1)⁻¹ ≤ Cm⁻¹ :=
      fun Cm h1 h2 => inv_anti₀ (by linarith) h2
    by_cases hnr : rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
        (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P
    · obtain ⟨hpos, hmet⟩ := hnm Sf hT5 k p₀ fr Rm hA v hv p hp hnr
      refine ⟨hpos, fun w => le_trans ?_ (hmet w)⟩
      exact mul_le_mul_of_nonneg_right (hCi Cm2 hCm2 (by linarith)) (by positivity)
    · obtain ⟨hpos, hmet⟩ := hfm Sf hT4 k p₀ fr Rm hA v hv p hp (le_of_not_gt hnr)
      refine ⟨hpos, fun w => le_trans ?_ (hmet w)⟩
      exact mul_le_mul_of_nonneg_right (hCi Cm1 hCm1 (by linarith)) (by positivity)

end ArrNear
end Approx
end EinsteinSmallDiameter
