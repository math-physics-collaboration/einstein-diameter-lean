import EinsteinSmallDiameter.Approx.AtlasModelsArrNear2
import EinsteinSmallDiameter.Approx.AtlasCptAux23
import EinsteinSmallDiameter.Approx.AtlasCptAux16
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.AtlasEndRawAux16

/-!
# Array near-plane analysis, file 3: assembly of `arrN_local`

`arrN_local'` has the statement of `arrN_local` (`AtlasModelsArrReadingAux3`) with the predicate `ArrCoreFac` unfolded
(this file cannot import `…Aux3`, which imports it). Proof (step (N-g)): from the frame (`arrN_frame`), the end chart
bounds (`arrN_chartRef`), the jets of `T` (`arrN_Tjets`), on `U' ∋ p`
`s⁻³(Φ∘T)^*φ_prod − φ₀ = [s⁻³ arrUp^*φ₀^b − φ₀] + (s'/s)³ (DT)^*G_E(T)`
(chain rule `AtlasCpt23.reading_comp_at`, deck invariance `phiStd0_pihat_inv` through `SBLTAux2.reading_comp_at`); the first
term is `arrN_phiStd0`, the second is `≤ Kt λʲ Ce(1/|x₀| + m̃L_T + ε)` (`arrN_transfer3`, `arrN_GE`) and
`λʲ ≤ (Cg Rm)²`, `1/|x₀| ≤ Cg Rm g_s/s`, `Rm²(m̃L_T + ε) ≤ Kq hiErr` (`arrN_num`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models AHEndModel EndDefs Phi1RR2 AtlasCpt16

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Readings only see the germ of the chart (copy of `arrR_reading_congr`). -/
theorem reading_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) {Ψ₁ Ψ₂ : E7 → M} {q : E7} (h : Ψ₁ =ᶠ[𝓝 q] Ψ₂) :
    chartReading Ψ₁ u q = chartReading Ψ₂ u q := by
  unfold chartReading
  rw [h.eq_of_nhds, h.mfderiv_eq]
  rfl

/-- `ContDiffAt` of `q ↦ pullAlt (DT q) (G (T q))` from `G ∈ C^m` near `T p` and `T` smooth near `p`. -/
theorem pull_contDiffAt {k : ℕ} {m : ℕ} {T : E7 → E7} {G : E7 → Alt k} {p : E7} (hT : ContDiffAt ℝ ∞ T p)
    (hG : ContDiffAt ℝ (m + 1) G (T p)) : ContDiffAt ℝ m (fun q => pullAlt (fderiv ℝ T q) (G (T q))) p := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ T) p := hT.fderiv_right (m := m) (by simp)
  have hGT : ContDiffAt ℝ m (fun q => G (T q)) p :=
    (hG.of_le (by exact_mod_cast Nat.le_succ m)).comp p (hT.of_le (by simp))
  have hpj := (ShellReduceAux7.contDiff_pull_joint k).contDiffAt (x := (fderiv ℝ T p, G (T p)))
  exact (hpj.of_le (by simp)).comp p (hfd.prodMk hGT)

set_option maxHeartbeats 1600000 in
/-- **`arrN_local` (step (N-g))**, from the lemmas of `AtlasModelsArrNear2`. Same statement as `arrN_local` with
`ArrCoreFac` unfolded. -/
theorem arrN_local' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (A Cn : ℝ), 0 < A ∧ 1 ≤ Cn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∃ (s' : ℝ) (Fm : Fam) (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T : E7 → E7) (U : Set E7),
          (0 < s' ∧ ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧
            (∀ q ∈ ball (0 : E7) 1, (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ q).1.2 ≤
                2 * Scales.rc (Is (k + Sf.N₀)).P ∧
              s' ≤ max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ q).1.2)) ∧
            RefPhi (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) Φ s' A ∧
            IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
            ∀ q ∈ U, ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) q = coreMap (Is (k + Sf.N₀)) Fm (Φ (T q))) ∧
          s' ≤ hiS hI Sf k p₀ ∧ hiS hI Sf k p₀ ≤ Cn * Rm * s' ∧
          (∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ Cn * (hiS hI Sf k p₀ / s') ^ j) ∧
          ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun q ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 •
              chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q - stdPhi) p‖ ≤
            Cn * arrErr3 hI Sf k p₀ Rm := by
  obtain ⟨A₀, hA0, hchart⟩ := arrN_chartRef hI Yc hY
  obtain ⟨N₁f, Cg, hCg, hfr⟩ := arrN_frame hI hF Yc hY C K Kt Cp
  obtain ⟨N₁t, Cn₀, hCn₀, htj⟩ := arrN_Tjets hI hF Yc hY C K Kt Cp Cg
  obtain ⟨Ce, N₀e, hCe, hGE⟩ := arrN_GE hI hF Yc hY
  obtain ⟨N₁p, Kp, hKp, hphi⟩ := arrN_phiStd0 hI hF Yc hY C K Kt Cp
  obtain ⟨N₁q, Kq, hKq, hnum⟩ := arrN_num hI C K Kt Cp
  obtain ⟨Kt', hKt', htr⟩ := arrN_transfer3 Cn₀
  set Cn : ℝ := Cn₀ + Cg + Kp + Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) with hCndef
  have hCn1 : 1 ≤ Cn := by
    have : 0 ≤ Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) := by positivity
    linarith
  refine ⟨max (max (max N₁f N₁t) (max N₁p N₁q)) N₀e, A₀, Cn, hA0, hCn1,
    fun Sf hT k p₀ fr Rm hA v hv p hp hnear => ?_⟩
  have hN : max (max (max N₁f N₁t) (max N₁p N₁q)) N₀e ≤ Sf.N₀ := hT.2.2.2
  have hTf : TailHyp C K Kt Cp N₁f Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTt : TailHyp C K Kt Cp N₁t Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTp : TailHyp C K Kt Cp N₁p Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hTq : TailHyp C K Kt Cp N₁q Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (by omega) hN⟩
  have hNe : N₀e ≤ k + Sf.N₀ := le_trans (le_trans (le_max_right _ _) hN) (Nat.le_add_left _ _)
  obtain ⟨Fm, n₀, north, x₀, ψ₀, s', Φ, Λ, h, T, U, hfrm, hs's, hsrad, hs'rad, hsRm, hsx⟩ :=
    hfr Sf hTf k p₀ fr Rm hA v hv p hp hnear
  obtain ⟨U', hU'U, hU'o, hpU', hTj, -⟩ :=
    htj Sf hTt k p₀ fr Rm hA v hv p hp Fm n₀ north x₀ ψ₀ s' Φ Λ h T U hfrm hs's hs'rad
  obtain ⟨hΦ, hΦe, hGH, h2s, hΛ, hΛl, hcb, hUo, hpU, hTsm, hTU, hfac⟩ := hfrm
  obtain ⟨hreg, hRef⟩ := hchart (k + Sf.N₀) Φ n₀ north x₀ ψ₀ s' hΦ hGH h2s hΦe
  obtain ⟨hGc, hGj⟩ := hGE (k + Sf.N₀) hNe Fm n₀ north x₀ ψ₀ s' Φ Λ hΦ hGH h2s hΦe hΛ hΛl
  set s := hiS hI Sf k p₀ with hsdef
  have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
  have hs'0 : 0 < s' := hGH.1
  have hR2 : 2 ≤ Rm := hA.2.1
  have hTsm' : ContDiffOn ℝ ∞ T U' := hTsm.mono hU'U
  have hTU' : ∀ q ∈ U', T q ∈ ball (0 : E7) 1 := fun q hq => hTU q (hU'U hq)
  refine ⟨s', Fm, Φ, T, U', ⟨hs'0, hΦ, hreg, hRef, hU'o, hpU', hTsm', hTU', fun q hq => ?_⟩, hs's, ?_, ?_, ?_⟩
  · -- the factorisation
    have hq := hU'U hq
    show arrPsi (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) Rm v q = _
    rw [arrPsi_eq_up (Is (k + Sf.N₀)) p₀ fr s _ Rm hv q, hfac q hq, bulkMap_invariant, hcb (T q) (hTU q hq)]
  · calc s ≤ Cg * Rm * s' := hsRm
      _ ≤ Cn * Rm * s' := by
        have : Cg ≤ Cn := by
          have : 0 ≤ Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) := by positivity
          linarith
        gcongr
  · intro q hq j hj1 hj4
    refine (hTj q hq j hj1 hj4).trans ?_
    have : Cn₀ ≤ Cn := by
      have : 0 ≤ Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) := by positivity
      linarith
    gcongr
  · intro j hj
    set lam := s / s' with hlamdef
    have hlam1 : 1 ≤ lam := (one_le_div hs'0).2 hs's
    have hlam0 : 0 < lam := by linarith
    have hlamR : lam ≤ Cg * Rm := by rw [hlamdef, div_le_iff₀ hs'0]; linarith
    set G : E7 → Alt 3 := fun w => s'⁻¹ ^ 3 • (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) w -
      chartReading Λ (phiStd0 (Is (k + Sf.N₀))) w) with hGdef
    set e := Ce * (1 / ‖x₀‖ + Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT + Scales.ε (Is (k + Sf.N₀)).P) with hedef
    have hx0 : 0 < ‖x₀‖ := by have := hGH.2.1; have := (Is (k + Sf.N₀)).AH.two_lt_R₁; linarith
    have hmt0 : 0 ≤ Scales.mt (Is (k + Sf.N₀)).P := by
      unfold Scales.mt; have := (Is (k + Sf.N₀)).P.L2_pos; have := (Is (k + Sf.N₀)).P.L3_pos; have := (Is (k + Sf.N₀)).P.LT_pos; positivity
    have hε0 : 0 ≤ Scales.ε (Is (k + Sf.N₀)).P := by unfold Scales.ε; have := (Is (k + Sf.N₀)).P.gs_pos; have := (Is (k + Sf.N₀)).P.LT_pos; positivity
    have hLT0 := (Is (k + Sf.N₀)).P.LT_pos
    have he0 : 0 ≤ e := by positivity
    have hH := htr G e he0 (hGc.of_le (by norm_num)) (fun w hw i hi => hGj w hw i hi) T U' lam hU'o hTsm' hTU'
      hlam0 (fun q hq i h1 h4 => hTj q hq i h1 h4) p hpU' j (by omega)
    set H : E7 → Alt 3 := fun q ↦ pullAlt (fderiv ℝ T q) (G (T q)) with hHdef
    set c : ℝ := s⁻¹ ^ 3 * s' ^ 3 with hcdef
    set Pf : E7 → Alt 3 := fun q ↦ s⁻¹ ^ 3 •
      chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q - stdPhi with hPfdef
    set Qf : E7 → Alt 3 := fun q ↦ s⁻¹ ^ 3 •
      chartReading (arrUp (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) v) (phiStd0 (Is (k + Sf.N₀))) q - stdPhi with hQfdef
    -- smoothness of `chartReading Φ φ_prod`
    have hRΦ : ContDiff ℝ ∞ (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)) :=
      reading_cd_top Φ hΦ _ (phiProd_smooth (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    -- pointwise identities on `U'`
    have hTd : ∀ q ∈ U', DifferentiableAt ℝ T q := fun q hq =>
      (hTsm'.contDiffAt (hU'o.mem_nhds hq)).differentiableAt (by simp)
    have hΦd : ∀ q, MDifferentiableAt 𝓘₇ 𝓘₇ Φ q := fun q => (hΦ q).mdifferentiableAt (by simp)
    have hΛd : ∀ w ∈ ball (0 : E7) 1, MDifferentiableAt 𝓘₇ 𝓘₇ Λ w := fun w hw =>
      ((hΛ w hw).contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have hgd : ∀ x : BulkCover (Is (k + Sf.N₀)).D, MDifferentiableAt 𝓘₇ 𝓘₇ (fun y : BulkCover (Is (k + Sf.N₀)).D => h • y) x := fun x =>
      (((bulk_contMDiffConstSMul (Is (k + Sf.N₀)).D).contMDiff_const_smul h) x).mdifferentiableAt (by simp)
    have eP : ∀ q ∈ U', Pf q = s⁻¹ ^ 3 • pullAlt (fderiv ℝ T q) (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T q)) -
        stdPhi := fun q hq => by
      simp only [hPfdef]
      rw [AtlasCpt23.reading_comp_at Φ _ T q (hTd q hq) (hΦd _)]
    have eQ : ∀ q ∈ U', Qf q = s⁻¹ ^ 3 • pullAlt (fderiv ℝ T q) (chartReading Λ (phiStd0 (Is (k + Sf.N₀))) (T q)) -
        stdPhi := fun q hq => by
      simp only [hQfdef]
      have hgerm : arrUp (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) v =ᶠ[𝓝 q]
          ((fun y : BulkCover (Is (k + Sf.N₀)).D => h • y) ∘ fun q' ↦ Λ (T q')) := by
        filter_upwards [hU'o.mem_nhds hq] with q' hq'
        exact hfac q' (hU'U hq')
      have hΛT : MDifferentiableAt 𝓘₇ 𝓘₇ (fun q' ↦ Λ (T q')) q :=
        (hΛd (T q) (hTU' q hq)).comp q (hTd q hq).mdifferentiableAt
      rw [reading_congr _ hgerm, SBLTAux2.reading_comp_at (hgd _) hΛT, phiStd0_pihat_inv,
        AtlasCpt23.reading_comp_at Λ _ T q (hTd q hq) (hΛd (T q) (hTU' q hq))]
    have hss : s'⁻¹ ^ 3 * s' ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs'0.ne', one_pow]
    have hid : Pf =ᶠ[𝓝 p] fun q => Qf q + c • H q := by
      filter_upwards [hU'o.mem_nhds hpU'] with q hq
      rw [eP q hq, eQ q hq]
      simp only [hHdef, hGdef]
      rw [pullAlt_smul_right, pullAlt_sub_right, smul_smul, hcdef, mul_assoc, mul_comm (s' ^ 3), hss, mul_one,
        smul_sub]
      abel
    -- smoothness at `p`
    have hTa : ContDiffAt ℝ ∞ T p := hTsm'.contDiffAt (hU'o.mem_nhds hpU')
    have hPc : ContDiffAt ℝ 2 Pf p := by
      have h1 : ContDiffAt ℝ 2 (fun q => pullAlt (fderiv ℝ T q) (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T q))) p :=
        pull_contDiffAt (m := 2) hTa (hRΦ.contDiffAt.of_le (by simp))
      have h2 : ContDiffAt ℝ 2 (fun q => s⁻¹ ^ 3 •
          pullAlt (fderiv ℝ T q) (chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T q)) - stdPhi) p :=
        (h1.const_smul _).sub contDiffAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hU'o.mem_nhds hpU'] with q hq using eP q hq
    have hHc : ContDiffAt ℝ 2 H p := by
      have hGa : ContDiffAt ℝ 3 G (T p) := hGc.contDiffAt (isOpen_ball.mem_nhds (hTU' p hpU'))
      exact pull_contDiffAt (m := 2) hTa hGa
    have hQ' : Qf =ᶠ[𝓝 p] fun q => Pf q - c • H q := by
      filter_upwards [hid] with q hq
      rw [hq]; abel
    have hcH : ContDiffAt ℝ j (fun q => c • H q) p := (hHc.const_smul c).of_le (by exact_mod_cast hj)
    have hDQ : iteratedFDeriv ℝ j Qf p = iteratedFDeriv ℝ j Pf p - c • iteratedFDeriv ℝ j H p := by
      rw [(hQ'.iteratedFDeriv ℝ j).eq_of_nhds, show (fun q => Pf q - c • H q) = Pf - (fun q => c • H q) from rfl,
        iteratedFDeriv_sub_apply (hPc.of_le (by exact_mod_cast hj)) hcH,
        iteratedFDeriv_const_smul_apply' (hHc.of_le (by exact_mod_cast hj))]
    have hDP : iteratedFDeriv ℝ j Pf p = iteratedFDeriv ℝ j Qf p + c • iteratedFDeriv ℝ j H p := by
      rw [hDQ]; abel
    show ‖iteratedFDeriv ℝ j Pf p‖ ≤ Cn * arrErr3 hI Sf k p₀ Rm
    rw [hDP]
    have hQb := hphi Sf hTp k p₀ fr Rm hA v hv p hp j hj
    -- the transported end term
    have hc0 : 0 ≤ c := by positivity
    have hclam : c * lam ^ (3 + j) = lam ^ j := by
      rw [hcdef, hlamdef, pow_add, div_pow, ← mul_assoc, mul_div_assoc', inv_pow, inv_mul_eq_div]
      field_simp
    have hCgR : 1 ≤ Cg * Rm := by nlinarith
    have hlamj : lam ^ j ≤ (Cg * Rm) ^ 2 :=
      (pow_le_pow_right₀ hlam1 hj).trans (pow_le_pow_left₀ (by positivity) hlamR 2)
    have hgs := (Is (k + Sf.N₀)).P.gs_pos
    have hxinv : 1 / ‖x₀‖ ≤ Cg * Rm * (Is (k + Sf.N₀)).P.gs / s := by
      rw [div_le_div_iff₀ hx0 hs0]
      nlinarith
    have hnumb := hnum Sf hTq k p₀ fr Rm hA
    have hhi0 : 0 ≤ hiErr Sf k := hiErr_nonneg Sf k
    have hE3 : arrErr3 hI Sf k p₀ Rm = hiErr Sf k + (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / s := rfl
    have hgR : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / s := by positivity
    have hT2 : ‖c • iteratedFDeriv ℝ j H p‖ ≤ Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) * arrErr3 hI Sf k p₀ Rm := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      have hM0 : 0 ≤ Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT + Scales.ε (Is (k + Sf.N₀)).P := by positivity
      calc c * ‖iteratedFDeriv ℝ j H p‖ ≤ c * (Kt' * lam ^ (3 + j) * e) := mul_le_mul_of_nonneg_left hH hc0
        _ = Kt' * lam ^ j * e := by rw [← hclam]; ring
        _ ≤ Kt' * (Cg * Rm) ^ 2 * e := by gcongr
        _ = Kt' * Ce * ((Cg * Rm) ^ 2 * (1 / ‖x₀‖) +
              (Cg ^ 2 * (Rm ^ 2 * (Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT + Scales.ε (Is (k + Sf.N₀)).P)))) := by rw [hedef]; ring
        _ ≤ Kt' * Ce * ((Cg * Rm) ^ 2 * (Cg * Rm * (Is (k + Sf.N₀)).P.gs / s) + Cg ^ 2 * (Kq * hiErr Sf k)) := by
          gcongr
        _ = Kt' * Ce * (Cg ^ 3 * ((Is (k + Sf.N₀)).P.gs * Rm ^ 3 / s) + Cg ^ 2 * Kq * hiErr Sf k) := by ring
        _ ≤ Kt' * Ce * (Cg ^ 3 * arrErr3 hI Sf k p₀ Rm + Cg ^ 2 * Kq * arrErr3 hI Sf k p₀ Rm) := by
          rw [hE3]; gcongr <;> linarith
        _ = Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) * arrErr3 hI Sf k p₀ Rm := by ring
    have hE0 : 0 ≤ arrErr3 hI Sf k p₀ Rm := by rw [hE3]; positivity
    calc ‖iteratedFDeriv ℝ j Qf p + c • iteratedFDeriv ℝ j H p‖
        ≤ ‖iteratedFDeriv ℝ j Qf p‖ + ‖c • iteratedFDeriv ℝ j H p‖ := norm_add_le _ _
      _ ≤ Kp * arrErr3 hI Sf k p₀ Rm + Kt' * Ce * (Cg ^ 3 + Cg ^ 2 * Kq) * arrErr3 hI Sf k p₀ Rm :=
          add_le_add hQb hT2
      _ ≤ Cn * arrErr3 hI Sf k p₀ Rm := by
          rw [hCndef]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Cn₀ + Cg) hE0]

end ArrNear
end Approx
end EinsteinSmallDiameter
