import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux4
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.AtlasCptAux23
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4

/-!
# Array readings, NEAR part: assembly of the near jets

* `arrN_close3` — `close3` in a core chart with the domain clause on `B(0, 1)`: the scaled difference
  `G = s'⁻³ Φ^*(coreMap^*φ_app − φ_prod)` is smooth with jets `≤ 3` on `B(0, 1)` bounded by `|K(A)||err|`.
* `arrR_near_jets` — at a point `p` of an array chart ball with `rmin < 2r_c`, the jets of order `≤ 2` of
  `s⁻³Ψ_v^*φ_app − φ₀` are `≤ Kn · arrErr3`: with the factorisation of `arrN_local`,
  `s⁻³Ψ_v^*φ_app − φ₀ = (s⁻³(Φ∘T)^*φ_prod − φ₀) + (s'/s)³ (DT)^*G(T)` near `p`; the first term is the closeness clause of
  `arrN_local`, the second is `≤ Kt (s/s')^{3+j} (s'/s)³ |K(A)||err| ≤ Kt Cn² Rm² |K(A)||C| E ≤ 36 Kt Cn² |K(A)||C| hiErr`
  (`arrN_transfer`, `hiC_num`: `Rm³(m̃s + E Rm) ≤ 36 hiErr`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Phi1RR2 AtlasCpt16

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The scaled difference `s'⁻³ Φ^*(coreMap^*φ_app − φ_prod)` in a core chart. -/
noncomputable def arrNG (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (s' : ℝ) (q : E7) : Alt 3 :=
  s'⁻¹ ^ 3 • (chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ) q -
    chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q)

/-- **`close3` in a core chart** (copy of `CoreReadingA4.coRA_G_close` with the `close3` domain clause on the
unit ball only). -/
theorem arrN_close3 (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) {s' A : ℝ} (hs' : 0 < s')
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hreg : ∀ q ∈ ball (0 : E7) 1, (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ q).1.2 ≤
        2 * Scales.rc (Is (k + Sf.N₀)).P ∧
      s' ≤ max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ q).1.2))
    (hA : RefPhi (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) Φ s' A) :
    ContDiff ℝ ∞ (arrNG Sf k F Φ s') ∧
      ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (arrNG Sf k F Φ s') q‖ ≤ |Sf.K A| * |(Sf.S k).err| := by
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (Is (k + Sf.N₀)) F) := coreMap_smooth _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ) :=
    (Sf.S k).smooth.mpullback hf0
  have hcd : ContDiff ℝ ∞ (arrNG Sf k F Φ s') := by
    have h1 := reading_cd_top Φ hΦ _ hωsm
    have h2 := reading_cd_top Φ hΦ _ (phiProd_smooth (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    exact (h1.sub h2).const_smul _
  refine ⟨hcd, ?_⟩
  have hcl := (Sf.S k).close3 F Φ s' A hs' hΦ hreg hA.2.1 (fun p hp v => (hA.2.2 p hp).2 v)
    (fun p hp => (hA.2.2 p hp).1)
  have hcl' : holderENormOn 3 0 (ball 0 1) (arrNG Sf k F Φ s') ≤
      ENNReal.ofReal (|Sf.K A| * |(Sf.S k).err|) := by
    refine hcl.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← abs_mul]; exact le_abs_self _
  intro q hq j hj
  exact jets_of_holder (by positivity) hcl' j hj q hq

/-- Readings only see the germ of the chart. -/
theorem arrR_reading_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) {Ψ₁ Ψ₂ : E7 → M} {q : E7} (h : Ψ₁ =ᶠ[𝓝 q] Ψ₂) :
    chartReading Ψ₁ u q = chartReading Ψ₂ u q := by
  unfold chartReading
  rw [h.eq_of_nhds, h.mfderiv_eq]
  rfl

theorem arrR_pullAlt_sub {k : ℕ} (L : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt L (a - b) = pullAlt L a - pullAlt L b := by
  ext v; simp [pullAlt_apply]

/-- `E = ε log(1/ε) ≥ 0` (`0 < ε = g_s/L_T < 1`). -/
theorem arrR_E_nonneg (hI : FamilyScales Is) (N : ℕ) :
    0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
  have hg := (Is N).P.gs_pos
  have hL := (Is N).P.LT_pos
  have hlt := fam_gs_lt hI N
  have he0 : 0 < Scales.ε (Is N).P := by unfold Scales.ε; positivity
  have he1 : Scales.ε (Is N).P < 1 := by unfold Scales.ε; rw [div_lt_one hL]; exact hlt
  have : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  positivity

set_option maxHeartbeats 1000000 in
/-- **Near jets of the array reading** (from `arrN_local`, `arrN_close3`, `arrN_transfer`, `hiC_num`,
`arr_smooth'`). -/
theorem arrR_near_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kn : ℝ), 0 ≤ Kn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (arrReadF hI Sf k p₀ fr Rm v) p‖ ≤ Kn * arrErr3 hI Sf k p₀ Rm := by
  obtain ⟨N₁a, A, Cn, hA0, hCn, hloc⟩ := arrN_local hI hF Yc hY C K Kt Cp
  obtain ⟨Kt', hKt0, htr⟩ := arrN_transfer Cn
  obtain ⟨N₁b, hnum⟩ := hiC_num hI 0 le_rfl
  obtain ⟨N₁c, hsm⟩ := arr_smooth' hI hF Yc hY C K Kt Cp
  refine ⟨max (max N₁a N₁b) N₁c, Cn + Kt' * Cn ^ 2 * (|K A| * |C|) * 36, by positivity,
    fun Sf hT k p₀ fr Rm hA v hv p hp hnear j hj => ?_⟩
  have hNa : N₁a ≤ Sf.N₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT.2.2.2
  have hNb : N₁b ≤ Sf.N₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT.2.2.2
  have hNc : N₁c ≤ Sf.N₀ := le_trans (le_max_right _ _) hT.2.2.2
  have hTa : TailHyp C K Kt Cp N₁a Sf := ⟨hT.1, hT.2.1, hT.2.2.1, hNa⟩
  have hTc : TailHyp C K Kt Cp N₁c Sf := ⟨hT.1, hT.2.1, hT.2.2.1, hNc⟩
  obtain ⟨s', Fm, Φ, T, U, hfac, hs's, hsle, hTj, hprod⟩ := hloc Sf hTa k p₀ fr Rm hA v hv p hp hnear
  obtain ⟨hs'0, hΦ, hreg, hRef, hUo, hpU, hTsm, hTU, hfacq⟩ := hfac
  set s := hiS hI Sf k p₀ with hsdef
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have hR2 : 2 ≤ Rm := hA.2.1
  set lam := s / s' with hlamdef
  have hlam1 : 1 ≤ lam := (one_le_div hs'0).2 hs's
  have hlamR : lam ≤ Cn * Rm := by rw [hlamdef, div_le_iff₀ hs'0]; linarith
  obtain ⟨hGc, hGj⟩ := arrN_close3 Sf k Fm Φ hs'0 hΦ hreg hRef
  set G := arrNG Sf k Fm Φ s' with hGdef
  set e := |Sf.K A| * |(Sf.S k).err| with hedef
  have hH := htr G e (by positivity) ((hGc.of_le (by simp)).contDiffOn) (fun q hq i hi => hGj q hq i (by omega))
    T U lam hUo hTsm hTU (by positivity) hTj p hpU j hj
  set H : E7 → Alt 3 := fun q ↦ pullAlt (fderiv ℝ T q) (G (T q)) with hHdef
  set c : ℝ := s⁻¹ ^ 3 * s' ^ 3 with hcdef
  set P : E7 → Alt 3 := fun q ↦ s⁻¹ ^ 3 •
    chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q - stdPhi with hPdef
  set Fr := arrReadF hI Sf k p₀ fr Rm v with hFr
  -- the identity `P = F − c H` near `p`
  have hid : P =ᶠ[𝓝 p] fun q => Fr q - c • H q := by
    filter_upwards [hUo.mem_nhds hpU] with q hq
    have hTd : DifferentiableAt ℝ T q := (hTsm.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by simp)
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (T q) := (hΦ (T q)).mdifferentiableAt (by simp)
    have hΦTd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun q' ↦ Φ (T q')) q :=
      hΦd.comp q hTd.mdifferentiableAt
    have hcm : MDifferentiableAt 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Φ (T q)) :=
      (coreMap_smooth (Is (k + Sf.N₀)) Fm (Φ (T q))).mdifferentiableAt (by simp)
    have hgerm : (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) =ᶠ[𝓝 q]
        (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) := by
      filter_upwards [hUo.mem_nhds hq] with q' hq'
      exact hfacq q' hq'
    have e1 : chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ q =
        pullAlt (fderiv ℝ T q) (chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) Fm) (Sf.S k).φ) (T q)) := by
      rw [arrR_reading_congr _ hgerm]
      show chartReading (coreMap (Is (k + Sf.N₀)) Fm ∘ fun q' ↦ Φ (T q')) (Sf.S k).φ q = _
      rw [SBLTAux2.reading_comp_at (Φ := fun q' ↦ Φ (T q')) (p := q) hcm hΦTd]
      exact AtlasCpt23.reading_comp_at Φ _ T q hTd hΦd
    have e2 : chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q =
        pullAlt (fderiv ℝ T q) (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T q)) :=
      AtlasCpt23.reading_comp_at Φ _ T q hTd hΦd
    have hss : s'⁻¹ ^ 3 * s' ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs'0.ne', one_pow]
    show s⁻¹ ^ 3 • chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q - stdPhi =
      (s⁻¹ ^ 3 • chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ q - stdPhi) -
        (s⁻¹ ^ 3 * s' ^ 3) • pullAlt (fderiv ℝ T q) (G (T q))
    rw [e1, e2, hGdef]
    unfold arrNG
    rw [arrN_pullAlt_smul_right, arrR_pullAlt_sub, smul_smul, mul_assoc, mul_comm (s' ^ 3), hss, mul_one,
      smul_sub]
    abel
  -- smoothness of the pieces at `p`
  have hFrc : ContDiff ℝ ∞ Fr := by
    have hΨ := hsm Sf hTc k p₀ fr Rm hA v
    have h1 := reading_cd_top _ hΨ _ (Sf.S k).smooth
    exact (h1.const_smul _).sub contDiff_const
  have hHc : ContDiffAt ℝ 2 H p := by
    have hTa' : ContDiffAt ℝ ∞ T p := hTsm.contDiffAt (hUo.mem_nhds hpU)
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ T) p := hTa'.fderiv_right (m := 2) (by simp)
    have hGT : ContDiffAt ℝ 2 (fun q => G (T q)) p :=
      ((hGc.of_le (by simp)).contDiffAt).comp p (hTa'.of_le (by simp))
    have hpj := (ShellReduceAux7.contDiff_pull_joint 3).contDiffAt (x := (fderiv ℝ T p, G (T p)))
    exact (hpj.of_le (by simp)).comp p (hfd.prodMk hGT)
  have hcH : ContDiffAt ℝ j (fun q => c • H q) p := (hHc.const_smul c).of_le (by exact_mod_cast hj)
  have hD : iteratedFDeriv ℝ j P p = iteratedFDeriv ℝ j Fr p - c • iteratedFDeriv ℝ j H p := by
    rw [(hid.iteratedFDeriv ℝ j).eq_of_nhds, show (fun q => Fr q - c • H q) = Fr - (fun q => c • H q) from rfl,
      iteratedFDeriv_sub_apply (hFrc.contDiffAt.of_le (by simp)) hcH,
      iteratedFDeriv_const_smul_apply' (hHc.of_le (by exact_mod_cast hj))]
  have hFrP : iteratedFDeriv ℝ j Fr p = iteratedFDeriv ℝ j P p + c • iteratedFDeriv ℝ j H p := by
    rw [hD]; abel
  rw [hFrP]
  have hP := hprod j hj
  -- the transferred `close3` term
  have hc0 : 0 ≤ c := by positivity
  have hclam : c * lam ^ (3 + j) = lam ^ j := by
    rw [hcdef, hlamdef, pow_add, div_pow, ← mul_assoc, mul_div_assoc', inv_pow, inv_mul_eq_div]
    field_simp
  have hlamj : lam ^ j ≤ (Cn * Rm) ^ 2 :=
    (pow_le_pow_right₀ hlam1 hj).trans (pow_le_pow_left₀ (by positivity) hlamR 2)
  have hE0 := arrR_E_nonneg hI (k + Sf.N₀)
  set E := Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) with hEdef
  have herr : |(Sf.S k).err| = |C| * E := by
    rw [Sf.err_eq k, hT.1, mul_assoc, abs_mul, abs_of_nonneg hE0]
  have hKA : Sf.K = K := hT.2.1
  obtain ⟨hms, hB, -⟩ := hnum Sf hNb k s Rm hs0 (whn_s_le_Lb hI Sf k p₀) (by linarith)
    (by have := hA.2.2.1; linarith)
  have hmt0 : 0 ≤ Scales.mt (Is (k + Sf.N₀)).P * s := by
    have : 0 ≤ Scales.mt (Is (k + Sf.N₀)).P := by unfold Scales.mt; have := (Is (k + Sf.N₀)).P.L2_pos; have := (Is (k + Sf.N₀)).P.L3_pos; have := (Is (k + Sf.N₀)).P.LT_pos; positivity
    positivity
  have hRE : Rm ^ 2 * E ≤ 36 * hiErr Sf k := by
    have h1 : Rm ^ 2 * E ≤ Rm ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * s + E * Rm) := by
      have : Rm ^ 2 * E ≤ Rm ^ 4 * E := by
        apply mul_le_mul_of_nonneg_right _ hE0
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [pow_pos (show (0:ℝ) < Rm by linarith) 3]
    exact h1.trans hB
  have hhi0 : 0 ≤ hiErr Sf k := hiErr_nonneg Sf k
  have hhiE : hiErr Sf k ≤ arrErr3 hI Sf k p₀ Rm := by
    unfold arrErr3
    have : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / hiS hI Sf k p₀ := by
      have := (Is (k + Sf.N₀)).P.gs_pos; positivity
    linarith
  have hT2 : ‖c • iteratedFDeriv ℝ j H p‖ ≤ Kt' * Cn ^ 2 * (|K A| * |C|) * 36 * arrErr3 hI Sf k p₀ Rm := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc c * ‖iteratedFDeriv ℝ j H p‖ ≤ c * (Kt' * lam ^ (3 + j) * e) := mul_le_mul_of_nonneg_left hH hc0
      _ = Kt' * lam ^ j * e := by rw [← hclam]; ring
      _ ≤ Kt' * (Cn * Rm) ^ 2 * e := by gcongr
      _ = Kt' * Cn ^ 2 * |K A| * |C| * (Rm ^ 2 * E) := by rw [hedef, herr, hKA]; ring
      _ ≤ Kt' * Cn ^ 2 * |K A| * |C| * (36 * hiErr Sf k) := by gcongr
      _ = (Kt' * Cn ^ 2 * (|K A| * |C|) * 36) * hiErr Sf k := by ring
      _ ≤ (Kt' * Cn ^ 2 * (|K A| * |C|) * 36) * arrErr3 hI Sf k p₀ Rm :=
        mul_le_mul_of_nonneg_left hhiE (by positivity)
  calc ‖iteratedFDeriv ℝ j P p + c • iteratedFDeriv ℝ j H p‖
      ≤ ‖iteratedFDeriv ℝ j P p‖ + ‖c • iteratedFDeriv ℝ j H p‖ := norm_add_le _ _
    _ ≤ Cn * arrErr3 hI Sf k p₀ Rm + Kt' * Cn ^ 2 * (|K A| * |C|) * 36 * arrErr3 hI Sf k p₀ Rm := add_le_add hP hT2
    _ = (Cn + Kt' * Cn ^ 2 * (|K A| * |C|) * 36) * arrErr3 hI Sf k p₀ Rm := by ring

end Approx
end EinsteinSmallDiameter
