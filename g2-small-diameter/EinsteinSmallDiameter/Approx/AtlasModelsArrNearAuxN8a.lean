import EinsteinSmallDiameter.Approx.AtlasModelsArrNear2
import EinsteinSmallDiameter.Approx.AtlasBulkCoverTail
import EinsteinSmallDiameter.Approx.AtlasCptAux23
import EinsteinSmallDiameter.Approx.AtlasCptAux16
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.AtlasEndRawAux16
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW5a

/-!
# `arrN_near_metric`: positivity and metric of the array reading at near points

`n8_near_metric`: statement of the lemma `arrN_near_metric` (in `AtlasModelsArrNear5`), proved from the STATEMENTS of the lemmas
`arrN_chartRef`, `arrN_frame`, `arrN_Tjets` of `AtlasModelsArrNear2` (template: `arrN_near_c3` and `CrudeW5.crC_endApp'`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models AHEndModel EndDefs Phi1RR2 Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 1600000 in
theorem n8_near_metric (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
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
  obtain ⟨A₀, hA0, hchart⟩ := arrN_chartRef hI Yc hY
  obtain ⟨N₁f, Cg, hCg, hfr⟩ := arrN_frame hI hF Yc hY C K Kt Cp
  obtain ⟨N₁t, Cn₀, hCn₀, htj⟩ := arrN_Tjets hI hF Yc hY C K Kt Cp Cg
  obtain ⟨δ, hδ0, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * formInner w v v ≤ formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  set Mc : ℝ := |K A₀| + 1 with hMc
  have hMc0 : 0 < Mc := by positivity
  have hthr : 0 < min δ (1 / Mc) := lt_min hδ0 (by positivity)
  obtain ⟨N₁l, hN₁l⟩ := CrudeW5.crW5_late hI C hthr
  refine ⟨max (max N₁f N₁t) N₁l, max 1 (2 * A₀ * Cn₀ ^ 2), le_max_left _ _,
    fun Sf hT k p₀ fr Rm hA v hv p hp hnear => ?_⟩
  have hN : max (max N₁f N₁t) N₁l ≤ Sf.N₀ := hT.2.2.2
  have hTf : TailHyp C K Kt Cp N₁f Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTt : TailHyp C K Kt Cp N₁t Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  obtain ⟨Fm, n₀, north, x₀, ψ₀, s', Φ, Λ, h, T, U, hfrm, hs's, hsrad, hs'rad, hsRm, hsx⟩ :=
    hfr Sf hTf k p₀ fr Rm hA v hv p hp hnear
  obtain ⟨U', hU'U, hU'o, hpU', hTj, hinv⟩ :=
    htj Sf hTt k p₀ fr Rm hA v hv p hp Fm n₀ north x₀ ψ₀ s' Φ Λ h T U hfrm hs's hs'rad
  obtain ⟨hΦ, hΦe, hGH, h2s, hΛ, hΛl, hcb, hUo, hpU, hTsm, hTU, hfac⟩ := hfrm
  obtain ⟨hreg0, hRefA⟩ := hchart (k + Sf.N₀) Φ n₀ north x₀ ψ₀ s' hΦ hGH h2s hΦe
  set s := hiS hI Sf k p₀ with hsdef
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hs'0 : 0 < s' := hGH.1
  have hTsm' : ContDiffOn ℝ ∞ T U' := hTsm.mono hU'U
  have hTU' : ∀ q ∈ U', T q ∈ ball (0 : E7) 1 := fun q hq => hTU q (hU'U hq)
  -- lateness
  obtain ⟨hSC, hSK, -, hNN⟩ := hT
  have herr : |(Sf.S k).err| < min δ (1 / Mc) := by
    rw [Sf.err_eq k, hSC]; exact hN₁l _ (by omega)
  have hδ' : (Sf.S k).err ≤ δ := (le_abs_self _).trans (herr.le.trans (min_le_left _ _))
  have hlate : Sf.K A₀ * (Sf.S k).err * (2 * (1 / 2 : ℝ))⁻¹ ^ 3 ≤ 1 := by
    have h1 : |(Sf.S k).err| ≤ 1 / Mc := herr.le.trans (min_le_right _ _)
    have e : (2 * (1 / 2 : ℝ))⁻¹ ^ 3 = 1 := by norm_num
    rw [e, mul_one]
    have h2 : Sf.K A₀ * (Sf.S k).err ≤ |Sf.K A₀| * |(Sf.S k).err| := by
      have := le_abs_self (Sf.K A₀ * (Sf.S k).err)
      rwa [abs_mul] at this
    refine h2.trans ?_
    have hK : Sf.K A₀ = K A₀ := by rw [hSK]
    have h3 : |Sf.K A₀| ≤ Mc := by rw [hK, hMc]; linarith
    calc |Sf.K A₀| * |(Sf.S k).err| ≤ Mc * (1 / Mc) := by
          gcongr
      _ = 1 := by field_simp
  have e1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hreg : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)),
      (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      2 * (1 / 2 : ℝ) * s' ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2) := by
    intro p hp'
    rw [e1] at hp'
    refine ⟨(hreg0 p hp').1, ?_⟩
    rw [e1, one_mul]
    exact (hreg0 p hp').2
  obtain ⟨hC1, hH1, hP1⟩ := hRefA
  have hC : ContDiffOn ℝ 3 (fun p => s'⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p)
      (ball 0 (2 * (1 / 2 : ℝ))) := by rw [e1]; exact hC1
  have hH : holderENormOn 3 0 (ball 0 (2 * (1 / 2 : ℝ))) (fun p => s'⁻¹ ^ 3 •
      chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀ := by rw [e1]; exact hH1
  have hM : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)), ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s'⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2 := by
    intro p hp'; rw [e1] at hp'; exact (hP1 p hp').2
  have hP : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)),
      IsPositive (s'⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) := by
    intro p hp'; rw [e1] at hp'; exact (hP1 p hp').1
  obtain ⟨-, -, hpm, -⟩ := appRaw_generic Sf k (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hA0 hs'0 hg hδ'
    hlate Fm Φ hΦ hreg hC hH hM hP
    (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) Fm) (Sf.S k).φ) rfl
  rw [e1] at hpm
  -- the reading at `p` through the end chart
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Sf.S k).φ with hωF
  set Wp : Alt 3 := s'⁻¹ ^ 3 • chartReading Φ ωF (T p) with hWp
  have hTd : DifferentiableAt ℝ T p :=
    (hTsm'.contDiffAt (hU'o.mem_nhds hpU')).differentiableAt (by simp)
  have hΦd : ∀ q, MDifferentiableAt 𝓘₇ 𝓘₇ Φ q := fun q => (hΦ q).mdifferentiableAt (by simp)
  have hgerm : (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) =ᶠ[𝓝 p]
      (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) := by
    filter_upwards [hU'o.mem_nhds hpU'] with q' hq'
    have hq'' := hU'U hq'
    show arrPsi (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) Rm v q' = _
    rw [arrPsi_eq_up (Is (k + Sf.N₀)) p₀ fr s _ Rm hv q', hfac q' hq'', bulkMap_invariant]
    exact (hcb (T q') (hTU q' hq'')).symm
  have hcm : MDifferentiableAt 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Φ (T p)) :=
    (coreMap_smooth (Is (k + Sf.N₀)) Fm (Φ (T p))).mdifferentiableAt (by simp)
  have hΦTd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun q' ↦ Φ (T q')) p := (hΦd _).comp p hTd.mdifferentiableAt
  have e1' : chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ p =
      pullAlt (fderiv ℝ T p) (chartReading Φ ωF (T p)) := by
    rw [cvr_reading_congr hgerm]
    show chartReading (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) (Sf.S k).φ p = _
    rw [SBLTAux2.reading_comp_at (Φ := fun q' ↦ Φ (T q')) (p := p) hcm hΦTd]
    exact AtlasCpt23.reading_comp_at Φ _ T p hTd (hΦd _)
  have hss : s'⁻¹ ^ 3 * s' ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs'0.ne', one_pow]
  have e2 : chartReading Φ ωF (T p) = s' ^ 3 • Wp := by
    rw [hWp, smul_smul, mul_comm, hss, one_smul]
  have hR : s⁻¹ ^ 3 • chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ p =
      (s⁻¹ * s') ^ 3 • pullAlt (fderiv ℝ T p) Wp := by
    rw [e1', e2, pullAlt_smul_right, smul_smul, mul_pow]
  -- the metric at `T p`
  obtain ⟨hWpos, hWmet⟩ := hpm (T p) (hTU' p hpU')
  have hinvp := hinv p hpU'
  have hinj : Function.Injective (fderiv ℝ T p) := by
    intro a b hab
    have h1 := hinvp (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  obtain ⟨B0, hB0⟩ := isInv_of_inj _ hinj
  let B : E7 ≃L[ℝ] E7 := B0
  have hBM : (B : E7 →L[ℝ] E7) = fderiv ℝ T p := hB0
  have ht0 : 0 < s⁻¹ * s' := by positivity
  rw [hR, ← hBM]
  have hpullpos : IsPositive (pullAlt (B : E7 →L[ℝ] E7) Wp) := csAux_isPositive_pullAlt hWpos B
  refine ⟨csAux_isPositive_smul hpullpos ht0.ne', fun w => ?_⟩
  have hf1 : ‖frame (pullAlt (B : E7 →L[ℝ] E7) Wp) w‖ ^ 2 = ‖frame Wp (B w)‖ ^ 2 := by
    have := formInner_pullAlt hWpos B w w
    rw [formInner_apply, formInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact this
  rw [apa_frame_smul hpullpos ht0, mul_pow, hf1]
  have hm := hWmet (B w)
  have hBw : ‖w‖ ≤ Cn₀ * (s' / s) * ‖B w‖ := by
    have := hinvp w
    rwa [← hBM] at this
  have hmax : 2 * A₀ * Cn₀ ^ 2 ≤ max 1 (2 * A₀ * Cn₀ ^ 2) := le_max_right _ _
  have hpos2 : 0 < 2 * A₀ * Cn₀ ^ 2 := by have := hCn₀; positivity
  have hts : s⁻¹ * s' = s' / s := by rw [div_eq_inv_mul]
  rw [hts]
  have hw2 : ‖w‖ ^ 2 ≤ Cn₀ ^ 2 * (s' / s) ^ 2 * ‖B w‖ ^ 2 := by
    calc ‖w‖ ^ 2 ≤ (Cn₀ * (s' / s) * ‖B w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBw 2
      _ = _ := by ring
  have hCm : (max 1 (2 * A₀ * Cn₀ ^ 2))⁻¹ ≤ (2 * A₀ * Cn₀ ^ 2)⁻¹ := inv_anti₀ hpos2 hmax
  calc (max 1 (2 * A₀ * Cn₀ ^ 2))⁻¹ * ‖w‖ ^ 2 ≤ (2 * A₀ * Cn₀ ^ 2)⁻¹ * ‖w‖ ^ 2 := by gcongr
    _ ≤ (2 * A₀ * Cn₀ ^ 2)⁻¹ * (Cn₀ ^ 2 * (s' / s) ^ 2 * ‖B w‖ ^ 2) := by gcongr
    _ = (2 * A₀)⁻¹ * ((s' / s) ^ 2 * ‖B w‖ ^ 2) := by
        have : Cn₀ ≠ 0 := by linarith
        field_simp
    _ = (s' / s) ^ 2 * ((2 * A₀)⁻¹ * ‖B w‖ ^ 2) := by ring
    _ ≤ (s' / s) ^ 2 * ‖frame Wp (B w)‖ ^ 2 := mul_le_mul_of_nonneg_left hm (sq_nonneg (s' / s))

end ArrNear
end Approx
end EinsteinSmallDiameter
