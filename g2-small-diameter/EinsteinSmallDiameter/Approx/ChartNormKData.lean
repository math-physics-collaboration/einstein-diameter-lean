import EinsteinSmallDiameter.Approx.ChartNormAT
import EinsteinSmallDiameter.Approx.ChartNormMetric
import EinsteinSmallDiameter.Approx.ChartNormJets
import EinsteinSmallDiameter.Approx.ChartNormFC
import EinsteinSmallDiameter.Approx.ChartNormBil
import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Approx.BulkTorsionTheta
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2

/-!
# `ChartNormKData`: bounds of the scaled chart coframe `Λ` (abstract layer of `bt_chart_norm`)

All geometric input is packaged in hypotheses on functions on `ℝ⁷` and `ℝ⁶`; the output are the bounds
`‖Λ‖ ≤ M`, `‖DΛ‖ ≤ K₁`, `‖D²Λ(e,a,b)‖ ≤ K₂‖e‖‖a‖‖b‖` with constants depending on
`(δ, A₀, Dc, DF, Dd)` only.
-/

open scoped ContDiff Manifold InnerProductSpace
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

theorem cn_norm_e0 : ‖E7.e 0‖ = 1 := by
  have h : ‖E7.e 0‖ ^ 2 = 1 := by
    rw [E7.norm_sq_eq]
    simp [E7.coord_e, Finset.sum_ite_eq]
  have h0 : 0 ≤ ‖E7.e 0‖ := norm_nonneg _
  nlinarith [h, h0, sq_nonneg (‖E7.e 0‖ - 1)]

/-- the quadratic form of `Sm w` -/
noncomputable def cn_gform (w : Alt 3) (x : E7) : ℝ := ⟪x, Sm w x⟫_ℝ

/-- `Sm` is bounded below on a compact set of positive forms. -/
theorem cn_Sm_lower {K : Set (Alt 3)} (hK : IsCompact K) (hpos : ∀ w ∈ K, IsPositive w) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ w ∈ K, ∀ x : E7, lam * ‖x‖ ^ 2 ≤ ⟪x, Sm w x⟫_ℝ := by
  by_cases hne : K.Nonempty
  swap
  · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ hne⟩
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : E7) 1) := hK.prod (isCompact_sphere 0 1)
  have hSne : (K ×ˢ Metric.sphere (0 : E7) 1).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨(w, E7.e 0), hw, by simpa using cn_norm_e0⟩
  have hSm : ContinuousOn Sm K := contDiffOn_Sm.continuousOn.mono (fun w hw => hpos w hw)
  have hcont : ContinuousOn (fun p : Alt 3 × E7 => cn_gform p.1 p.2) (K ×ˢ Metric.sphere (0 : E7) 1) := by
    have h1 : ContinuousOn (fun p : Alt 3 × E7 => Sm p.1) (K ×ˢ Metric.sphere (0 : E7) 1) :=
      hSm.comp continuousOn_fst (fun p hp => hp.1)
    exact continuousOn_snd.inner (h1.clm_apply continuousOn_snd)
  obtain ⟨p0, hp0, hmin⟩ := hS.exists_isMinOn hSne hcont
  refine ⟨cn_gform p0.1 p0.2, ?_, fun w hw x => ?_⟩
  · have hx0 : ‖p0.2‖ = 1 := by simpa using hp0.2
    have hne0 : p0.2 ≠ 0 := by
      intro h; rw [h, norm_zero] at hx0; exact zero_ne_one hx0
    unfold cn_gform
    rw [Sm_inner, real_inner_self_eq_norm_sq]
    have : (frame p0.1 : E7 →L[ℝ] E7) p0.2 ≠ 0 := by
      intro h
      exact hne0 ((frame p0.1).injective (by simpa using h))
    positivity
  · by_cases hx : x = 0
    · subst hx; simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E7 := ‖x‖⁻¹ • x with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have hmem : (w, u) ∈ K ×ˢ Metric.sphere (0 : E7) 1 := ⟨hw, by simpa using hun⟩
    have hle : cn_gform p0.1 p0.2 ≤ cn_gform w u := isMinOn_iff.1 hmin (w, u) hmem
    have hx_eq : x = ‖x‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have : ⟪x, Sm w x⟫_ℝ = ‖x‖ ^ 2 * cn_gform w u := by
      unfold cn_gform
      conv_lhs => rw [hx_eq]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    rw [this]
    nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)]

/-- The structure 2-forms in the chart (`ρ ·` the frame components of `dθ`, `de^i`). -/
noncomputable def Zf (ρ : ℝ) (FF : E6 → Alt 2) (dd : Fin 6 → Alt 2) (Y : E7 → E6) (q : E7) : Fin 7 → Alt 2 :=
  Fin.cases (motive := fun _ => Alt 2) (ρ • FF (Y q)) (fun i => ρ • dd i)

theorem cn_pos_pull {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) :
    IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := by
  obtain ⟨A, rfl⟩ := hw
  refine ⟨B.trans A, ?_⟩
  rw [← pullAlt_comp]
  rfl

theorem cn_opNorm_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (T : A →L[ℝ] B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖T x‖ ≤ c * ‖x‖) : ‖T‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem cn_lam_bounds {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c))
    (A₀ Dc DF Dd : ℝ) (hA₀ : 0 < A₀) (hDc : 0 ≤ Dc) (hDF : 0 ≤ DF) (hDd : 0 ≤ Dd) :
    ∃ M K1' K2' : ℝ, 0 < M ∧ 0 ≤ K1' ∧ 0 ≤ K2' ∧
      ∀ {P : Params} {ρ : ℝ}, 0 < ρ → ∀ {U : Set E7}, IsOpen U →
      ∀ {Λ : E7 → E7 →L[ℝ] E7}, ContDiff ℝ ∞ Λ → ∀ {Y : E7 → E6}, ContDiff ℝ ∞ Y →
      FrameRel P ρ Λ Y U → (∀ q ∈ U, ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = Λ q) →
      ∀ {c6 : E6 → Fin 4 → ℝ}, (∀ q ∈ U, ContDiffAt ℝ ∞ c6 (Y q)) →
      (∀ q ∈ U, c6 (Y q) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ) →
      (∀ q ∈ U, ∀ i, ‖DIter P [i] c6 (Y q)‖ ≤ Dc / ρ) →
      (∀ q ∈ U, ∀ i j, ‖DIter P [j] (DIter P [i] c6) (Y q)‖ ≤ Dc / ρ ^ 2) →
      ∀ {FF : E6 → Alt 2}, (∀ q ∈ U, ContDiffAt ℝ ∞ FF (Y q)) →
      (∀ q ∈ U, ‖FF (Y q)‖ ≤ DF / ρ) → (∀ q ∈ U, ∀ i, ‖DIter P [i] FF (Y q)‖ ≤ DF / ρ ^ 2) →
      ∀ {dd : Fin 6 → Alt 2}, (∀ i, ρ * ‖dd i‖ ≤ Dd) →
      (∀ q ∈ U, ∀ u v, fderiv ℝ Λ q u v - fderiv ℝ Λ q v u = Bil (Zf ρ FF dd Y q) (Λ q u) (Λ q v)) →
      (∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun p => pullAlt (Λ p) (stdForm (c6 (Y p)))) q‖ ≤ A₀) →
      (∀ q ∈ U, ∀ v, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (pullAlt (Λ q) (stdForm (c6 (Y q)))) v‖ ^ 2) →
      ∀ q ∈ U, ‖Λ q‖ ≤ M ∧ ‖fderiv ℝ Λ q‖ ≤ K1' ∧
        ∀ e a b, ‖fderiv ℝ (fderiv ℝ Λ) q e a b‖ ≤ K2' * ‖e‖ * ‖a‖ * ‖b‖ := by
  -- compact sets and constants
  have hstd : ContDiff ℝ ∞ (stdForm : (Fin 4 → ℝ) → Alt 3) := contDiff_stdForm
  have hKGc : IsCompact (Metric.closedBall (1 : Fin 4 → ℝ) δ) := isCompact_closedBall _ _
  have hPGo : IsOpen {c : Fin 4 → ℝ | IsPositive (stdForm c)} :=
    isOpen_setOf_isPositive.preimage hstd.continuous
  have hΘG : ContDiffOn ℝ 3 (fun c : Fin 4 → ℝ => Sm (stdForm c)) {c : Fin 4 → ℝ | IsPositive (stdForm c)} :=
    (contDiffOn_Sm.of_le (by norm_cast)).comp (hstd.contDiffOn.of_le (by norm_cast)) (fun c hc => hc)
  obtain ⟨M0G, M1G, M2G, hM0G, hM1G, hM2G, hjG⟩ := cn_comp_jets (E := E7) hPGo hΘG hKGc hpos
  obtain ⟨lamG, hlamG, hlowG⟩ := cn_Sm_lower (hKGc.image hstd.continuous)
    (by rintro _ ⟨c, hc, rfl⟩; exact hpos c hc)
  set Csup : ℝ := max A₀ (A₀ ^ 4) with hCsup
  have hKS : IsCompact (AtlasPartsAux5.apa5Adm Csup) := isCompact_admissible Csup
  obtain ⟨M0S, M1S, M2S, hM0S, hM1S, hM2S, hjS⟩ := cn_comp_jets (E := E7) (isOpen_setOf_isPositive)
    (contDiffOn_Sm.of_le (by norm_cast)) hKS (fun w hw => hw.1)
  set nB : ℝ := ‖Bil‖ with hnB
  have hnB0 : 0 ≤ nB := norm_nonneg _
  have hCsup0 : 0 < Csup := lt_of_lt_of_le hA₀ (le_max_left _ _)
  set MΛ : ℝ := Real.sqrt (Csup / lamG) with hMΛ
  have hMΛ0 : 0 ≤ MΛ := Real.sqrt_nonneg _
  set T1 : ℝ := 6 * Dc * MΛ with hT1
  set T2 : ℝ := 6 * Dc with hT2
  set T3 : ℝ := 36 * Dc * MΛ ^ 2 with hT3
  set M : ℝ := 1 + MΛ + M0G + M1G * T1 + M1S * A₀ + M2S * A₀ ^ 2 + nB * (DF + Dd) + nB * (6 * DF * MΛ) +
    M1G * T2 + M1G * T3 + M2G * T1 ^ 2 with hM
  have hT10 : 0 ≤ T1 := by positivity
  have hT20 : 0 ≤ T2 := by positivity
  have hT30 : 0 ≤ T3 := by positivity
  have hMpos : 0 < M := by positivity
  have hμ : 0 < A₀⁻¹ := inv_pos.mpr hA₀
  refine ⟨M, K1 M A₀⁻¹, 3 * (S2 M (K1 M A₀⁻¹) + Q2 M (K1 M A₀⁻¹)) / (2 * (A₀⁻¹ / M)), hMpos, ?_, ?_, ?_⟩
  · unfold K1; positivity
  · have hk1 : 0 ≤ K1 M A₀⁻¹ := by unfold K1; positivity
    unfold S2 Q2; positivity
  intro P ρ hρ U hU Λ hΛ Y hY hrel hinv c6 hc6 hc6δ hDc1 hDc2 FF hFFs hF0 hF1 dd hdd hstr hψj hψlow
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set ct : E7 → Fin 4 → ℝ := fun p => c6 (Y p) with hct
  set ψ : E7 → Alt 3 := fun p => pullAlt (Λ p) (stdForm (ct p)) with hψ
  have hctU : ContDiffOn ℝ ∞ ct U := fun q hq => ((hc6 q hq).comp q hY.contDiffAt).contDiffWithinAt
  have hψU : ContDiffOn ℝ ∞ ψ U :=
    (csn_contDiff_pullAlt_joint 3).comp_contDiffOn (hΛ.contDiffOn.prodMk
      (hstd.contDiffOn.comp hctU (fun _ _ => Set.mem_univ _)))
  have hposψ : ∀ q ∈ U, IsPositive (ψ q) := fun q hq => by
    obtain ⟨B, hB⟩ := hinv q hq
    show IsPositive (pullAlt (Λ q) (stdForm (c6 (Y q))))
    rw [← hB]; exact cn_pos_pull (hpos _ (hc6δ q hq)) B
  have hψ0 : ∀ q ∈ U, ‖ψ q‖ ≤ A₀ := fun q hq => by
    have := hψj q hq 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have hmemS : ∀ q ∈ U, ψ q ∈ AtlasPartsAux5.apa5Adm Csup := fun q hq =>
    AtlasPartsAux5.apa5_adm_of_lower (hposψ q hq) hA₀ (hψ0 q hq) (hψlow q hq)
  have hmemG : ∀ q ∈ U, ct q ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := hc6δ
  -- Sm along the chart
  have hSmU : ContDiffOn ℝ 2 (fun q => Sm (ψ q)) U :=
    (contDiffOn_Sm.of_le (by norm_cast)).comp (hψU.of_le (by norm_cast)) (fun q hq => hposψ q hq)
  have hGU : ContDiffOn ℝ 2 (fun q => Sm (stdForm (ct q))) U :=
    (contDiffOn_Sm.of_le (by norm_cast)).comp ((hstd.contDiffOn.comp hctU (fun _ _ => Set.mem_univ _)).of_le
      (by norm_cast)) (fun q hq => hpos _ (hmemG q hq))
  have hSdef : ∀ q ∈ U, ∀ u v, ⟪u, Sm (ψ q) v⟫_ℝ = ⟪Λ q u, Sm (stdForm (ct q)) (Λ q v)⟫_ℝ := by
    intro q hq u v
    obtain ⟨B, hB⟩ := hinv q hq
    have e : Λ q = (B : E7 →L[ℝ] E7) := hB.symm
    show ⟪u, Sm (pullAlt (Λ q) (stdForm (c6 (Y q)))) v⟫_ℝ = _
    rw [e]
    exact Sm_cov (hpos _ (hmemG q hq)) B u v
  -- bound of Λ
  have hΛb : ∀ q ∈ U, ‖Λ q‖ ≤ MΛ := by
    intro q hq
    refine cn_opNorm_le _ hMΛ0 fun x => ?_
    have h1 := hlowG (stdForm (ct q)) ⟨ct q, hmemG q hq, rfl⟩ (Λ q x)
    rw [← hSdef q hq x x, Sm_inner, real_inner_self_eq_norm_sq] at h1
    have h1' : lamG * ‖Λ q x‖ ^ 2 ≤ ‖frame (ψ q) x‖ ^ 2 := h1
    have h2 := ((hmemS q hq).2 x).2
    have h3 : ‖Λ q x‖ ^ 2 ≤ (Csup / lamG) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlamG]
      nlinarith [h1', h2]
    calc ‖Λ q x‖ = Real.sqrt (‖Λ q x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Csup / lamG) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = MΛ * ‖x‖ := by
        rw [Real.sqrt_mul (div_nonneg hCsup0.le hlamG.le), Real.sqrt_sq (norm_nonneg _)]
  have hρabs : |ρ| = ρ := abs_of_pos hρ
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  -- jets of c̃
  have hct1 : ∀ q ∈ U, ∀ v, ‖fderiv ℝ ct q v‖ ≤ T1 * ‖v‖ := by
    intro q hq v
    have h := fc1_bound hrel hYd (g := c6) hq ((hc6 q hq).differentiableAt (by simp))
      (b1 := Dc / ρ) (hDc1 q hq) v
    refine h.trans ?_
    have e : 6 * (|ρ| * ‖Λ q‖ * ‖v‖) * (Dc / ρ) = 6 * Dc * ‖Λ q‖ * ‖v‖ := by
      rw [hρabs]; field_simp
    rw [e]
    calc 6 * Dc * ‖Λ q‖ * ‖v‖ ≤ 6 * Dc * MΛ * ‖v‖ := by
          have := hΛb q hq
          gcongr
      _ = T1 * ‖v‖ := rfl
  have hct1op : ∀ q ∈ U, ‖fderiv ℝ ct q‖ ≤ T1 := fun q hq => cn_opNorm_le _ hT10 (hct1 q hq)
  have hct2 : ∀ q ∈ U, ∀ w v, ‖fderiv ℝ (fderiv ℝ ct) q w v‖ ≤
      (T2 * ‖fderiv ℝ Λ q‖ + T3) * ‖w‖ * ‖v‖ := by
    intro q hq w v
    have h := fc2_bound hrel hU hY hΛ (g := c6) hc6 hq (b1 := Dc / ρ) (b2 := Dc / ρ ^ 2)
      (hDc1 q hq) (hDc2 q hq) w v
    refine h.trans ?_
    have e1 : 6 * (|ρ| * ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖) * (Dc / ρ) = 6 * Dc * ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖ := by
      rw [hρabs]; field_simp
    have e2 : 36 * (|ρ| * ‖Λ q‖ * ‖v‖) * (|ρ| * ‖Λ q‖ * ‖w‖) * (Dc / ρ ^ 2) =
        36 * Dc * ‖Λ q‖ ^ 2 * ‖w‖ * ‖v‖ := by
      rw [hρabs]; field_simp
    rw [e1, e2]
    have hΛq := hΛb q hq
    have h0 : ‖Λ q‖ ^ 2 ≤ MΛ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΛq 2
    have : 36 * Dc * ‖Λ q‖ ^ 2 * ‖w‖ * ‖v‖ ≤ 36 * Dc * MΛ ^ 2 * ‖w‖ * ‖v‖ := by gcongr
    nlinarith [this, mul_nonneg (mul_nonneg hDc (norm_nonneg (fderiv ℝ Λ q))) (mul_nonneg (norm_nonneg w) (norm_nonneg v))]
  -- jets of ψ
  have hψ1 : ∀ q ∈ U, ‖fderiv ℝ ψ q‖ ≤ A₀ := fun q hq => by
    have := hψj q hq 1 (by norm_num)
    rwa [AtlasPartsAux4.apa4_it1] at this
  have hψ2 : ∀ q ∈ U, ∀ e a, ‖fderiv ℝ (fderiv ℝ ψ) q e a‖ ≤ A₀ * ‖e‖ * ‖a‖ := by
    intro q hq e a
    have h := hψj q hq 2 (by norm_num)
    have h2 := (iteratedFDeriv ℝ 2 ψ q).le_opNorm ![e, a]
    rw [iteratedFDeriv_two_apply] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two] at h2
    refine h2.trans ?_
    have : ‖e‖ * ‖a‖ = ‖e‖ * ‖a‖ := rfl
    calc ‖iteratedFDeriv ℝ 2 ψ q‖ * (‖e‖ * ‖a‖) ≤ A₀ * (‖e‖ * ‖a‖) := by gcongr
      _ = A₀ * ‖e‖ * ‖a‖ := by ring
  -- jets of Sm ∘ ψ and Sm ∘ stdForm ∘ c̃
  have hJG := fun q (hq : q ∈ U) => hjG hU (hctU.of_le (by norm_cast)) hmemG q hq
  have hJS := fun q (hq : q ∈ U) => hjS hU (hψU.of_le (by norm_cast)) hmemS q hq
  -- structure forms: Zf
  have hFY : ContDiffOn ℝ ∞ (fun p => FF (Y p)) U := fun q hq => ((hFFs q hq).comp q hY.contDiffAt).contDiffWithinAt
  have hZc : ∀ a : Fin 7, ContDiffOn ℝ 1 (fun p => Zf ρ FF dd Y p a) U := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · show ContDiffOn ℝ 1 (fun p => ρ • FF (Y p)) U
      exact (hFY.const_smul ρ).of_le (by norm_cast)
    · show ContDiffOn ℝ 1 (fun p => ρ • dd i) U
      exact contDiffOn_const
  have hZ : ContDiffOn ℝ 1 (Zf ρ FF dd Y) U := contDiffOn_pi.2 hZc
  have hCU : ContDiffOn ℝ 1 (fun q => Bil (Zf ρ FF dd Y q)) U := Bil.contDiff.comp_contDiffOn hZ
  have hZnorm : ∀ q ∈ U, ‖Zf ρ FF dd Y q‖ ≤ DF + Dd := by
    intro q hq
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · show ‖ρ • FF (Y q)‖ ≤ DF + Dd
      rw [norm_smul, Real.norm_eq_abs, hρabs]
      have := hF0 q hq
      calc ρ * ‖FF (Y q)‖ ≤ ρ * (DF / ρ) := by gcongr
        _ = DF := by field_simp
        _ ≤ DF + Dd := by linarith
    · show ‖ρ • dd i‖ ≤ DF + Dd
      rw [norm_smul, Real.norm_eq_abs, hρabs]
      linarith [hdd i]
  have hZd : ∀ q ∈ U, DifferentiableAt ℝ (Zf ρ FF dd Y) q := fun q hq =>
    (hZ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hZder : ∀ q ∈ U, ∀ e, ‖fderiv ℝ (Zf ρ FF dd Y) q e‖ ≤ (6 * DF * MΛ) * ‖e‖ := by
    intro q hq e
    have hda : ∀ a : Fin 7, DifferentiableAt ℝ (fun p => Zf ρ FF dd Y p a) q := fun a =>
      (differentiableAt_pi.1 (hZd q hq)) a
    have hap : ∀ a : Fin 7, (fderiv ℝ (Zf ρ FF dd Y) q e) a = fderiv ℝ (fun p => Zf ρ FF dd Y p a) q e := by
      intro a
      have := congrArg (fun L => L e a) (fderiv_pi (𝕜 := ℝ) hda)
      exact this
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [hap a]
    refine Fin.cases ?_ (fun i => ?_) a
    · show ‖fderiv ℝ (fun p => ρ • FF (Y p)) q e‖ ≤ _
      have hFd : DifferentiableAt ℝ (fun p => FF (Y p)) q :=
        (hFY.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
      have hd : HasFDerivAt (fun p => ρ • FF (Y p)) (ρ • fderiv ℝ (fun p => FF (Y p)) q) q :=
        hFd.hasFDerivAt.const_smul ρ
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hρabs]
      have h := fc1_bound hrel hYd (g := FF) hq ((hFFs q hq).differentiableAt (by simp))
        (b1 := DF / ρ ^ 2) (hF1 q hq) e
      calc ρ * ‖fderiv ℝ (fun p => FF (Y p)) q e‖ ≤ ρ * (6 * (|ρ| * ‖Λ q‖ * ‖e‖) * (DF / ρ ^ 2)) := by
            gcongr
        _ = 6 * DF * ‖Λ q‖ * ‖e‖ := by rw [hρabs]; field_simp
        _ ≤ (6 * DF * MΛ) * ‖e‖ := by
            have := hΛb q hq
            gcongr
    · show ‖fderiv ℝ (fun p => ρ • dd i) q e‖ ≤ _
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
      positivity
  have hCder : ∀ q ∈ U, ∀ e a b, ‖fderiv ℝ (fun p => Bil (Zf ρ FF dd Y p)) q e a b‖ ≤
      (nB * (6 * DF * MΛ)) * ‖e‖ * ‖a‖ * ‖b‖ := by
    intro q hq e a b
    have hc : fderiv ℝ (fun p => Bil (Zf ρ FF dd Y p)) q e = Bil (fderiv ℝ (Zf ρ FF dd Y) q e) :=
      congrArg (fun L => L e) (Bil.hasFDerivAt.comp q (hZd q hq).hasFDerivAt).fderiv
    rw [hc]
    refine (cn_nrm2 (Bil (fderiv ℝ (Zf ρ FF dd Y) q e)) a b).trans ?_
    have h1 : ‖Bil (fderiv ℝ (Zf ρ FF dd Y) q e)‖ ≤ nB * ((6 * DF * MΛ) * ‖e‖) :=
      (Bil.le_opNorm _).trans (by gcongr; exact hZder q hq e)
    calc ‖Bil (fderiv ℝ (Zf ρ FF dd Y) q e)‖ * ‖a‖ * ‖b‖ ≤ (nB * ((6 * DF * MΛ) * ‖e‖)) * ‖a‖ * ‖b‖ := by
          gcongr
      _ = (nB * (6 * DF * MΛ)) * ‖e‖ * ‖a‖ * ‖b‖ := by ring
  -- assemble the data
  have n9 : 0 ≤ M0G := hM0G
  have n1 : 0 ≤ M1G * T1 := by positivity
  have n2 : 0 ≤ M1S * A₀ := by positivity
  have n3 : 0 ≤ M2S * A₀ ^ 2 := by positivity
  have n4 : 0 ≤ nB * (DF + Dd) := by positivity
  have n5 : 0 ≤ nB * (6 * DF * MΛ) := by positivity
  have n6 : 0 ≤ M1G * T2 := by positivity
  have n7 : 0 ≤ M1G * T3 := by positivity
  have n8 : 0 ≤ M2G * T1 ^ 2 := by positivity
  have hMdef : M = 1 + MΛ + M0G + M1G * T1 + M1S * A₀ + M2S * A₀ ^ 2 + nB * (DF + Dd) +
    nB * (6 * DF * MΛ) + M1G * T2 + M1G * T3 + M2G * T1 ^ 2 := rfl
  have hMΛM : MΛ ≤ M := by linarith
  have hM0GM : M0G ≤ M := by linarith
  have hM1GM : M1G * T1 ≤ M := by linarith
  have hM1SM : M1S * A₀ ≤ M := by linarith
  have hM2SM : M1S * A₀ + M2S * A₀ ^ 2 ≤ M := by linarith
  have hBM : nB * (DF + Dd) ≤ M := by linarith
  have hDCM : nB * (6 * DF * MΛ) ≤ M := by linarith
  have hD2GM1 : M1G * T2 ≤ M := by linarith
  have hD2GM2 : M1G * T3 + M2G * T1 ^ 2 ≤ M := by linarith
  have K : KData U Λ (fun q => Sm (stdForm (ct q))) (fun q => Sm (ψ q))
      (fun q => Bil (Zf ρ FF dd Y q)) M A₀⁻¹ := by
    refine ⟨hU, hMpos, hμ, hΛ.contDiffOn.of_le (by norm_cast), hGU, hSmU, hCU, hSdef, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq u v; exact Sm_selfAdjoint _ u v
    · intro q hq u
      rw [Sm_inner, real_inner_self_eq_norm_sq]
      exact hψlow q hq u
    · intro q hq u v; exact (hstr q hq u v)
    · intro q hq; exact (hΛb q hq).trans hMΛM
    · intro q hq; exact (hJG q hq).1.trans hM0GM
    · intro q hq
      refine (hJG q hq).2.1.trans ?_
      exact (mul_le_mul_of_nonneg_left (hct1op q hq) hM1G).trans hM1GM
    · intro q hq
      refine (hJS q hq).2.1.trans ?_
      exact (mul_le_mul_of_nonneg_left (hψ1 q hq) hM1S).trans hM1SM
    · intro q hq e a c
      have h1 := (hJS q hq).2.2 e a
      have h2 : ‖fderiv ℝ ψ q e‖ ≤ A₀ * ‖e‖ := ((fderiv ℝ ψ q).le_opNorm e).trans (by
        have := hψ1 q hq; gcongr)
      have h3 : ‖fderiv ℝ ψ q a‖ ≤ A₀ * ‖a‖ := ((fderiv ℝ ψ q).le_opNorm a).trans (by
        have := hψ1 q hq; gcongr)
      have h4 := hψ2 q hq e a
      have hnn : 0 ≤ ‖e‖ * ‖a‖ * ‖c‖ := by positivity
      calc ‖fderiv ℝ (fderiv ℝ (fun q => Sm (ψ q))) q e a c‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fun q => Sm (ψ q))) q e a‖ * ‖c‖ := (fderiv ℝ (fderiv ℝ (fun q => Sm (ψ q))) q e a).le_opNorm c
        _ ≤ (M1S * (A₀ * ‖e‖ * ‖a‖) + M2S * ((A₀ * ‖e‖) * (A₀ * ‖a‖))) * ‖c‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
            refine h1.trans (add_le_add ?_ ?_)
            · exact mul_le_mul_of_nonneg_left h4 hM1S
            · exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) hM2S
        _ = (M1S * A₀ + M2S * A₀ ^ 2) * (‖e‖ * ‖a‖ * ‖c‖) := by ring
        _ ≤ M * (‖e‖ * ‖a‖ * ‖c‖) := mul_le_mul_of_nonneg_right hM2SM hnn
        _ = M * ‖e‖ * ‖a‖ * ‖c‖ := by ring
    · intro q hq
      exact ((Bil.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hZnorm q hq) (norm_nonneg Bil))).trans hBM
    · intro q hq e a b
      refine (hCder q hq e a b).trans ?_
      have hnn : 0 ≤ ‖e‖ * ‖a‖ * ‖b‖ := by positivity
      calc (nB * (6 * DF * MΛ)) * ‖e‖ * ‖a‖ * ‖b‖ = (nB * (6 * DF * MΛ)) * (‖e‖ * ‖a‖ * ‖b‖) := by ring
        _ ≤ M * (‖e‖ * ‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_right hDCM hnn
        _ = M * ‖e‖ * ‖a‖ * ‖b‖ := by ring
    · intro q hq e a x
      have h1 := (hJG q hq).2.2 e a
      have h2 : ‖fderiv ℝ ct q e‖ ≤ T1 * ‖e‖ := hct1 q hq e
      have h3 : ‖fderiv ℝ ct q a‖ ≤ T1 * ‖a‖ := hct1 q hq a
      have h4 := hct2 q hq e a
      have hDΛ0 := norm_nonneg (fderiv ℝ Λ q)
      have hnn : 0 ≤ ‖e‖ * ‖a‖ * ‖x‖ := by positivity
      calc ‖fderiv ℝ (fderiv ℝ (fun q => Sm (stdForm (ct q)))) q e a x‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fun q => Sm (stdForm (ct q)))) q e a‖ * ‖x‖ :=
            (fderiv ℝ (fderiv ℝ (fun q => Sm (stdForm (ct q)))) q e a).le_opNorm x
        _ ≤ (M1G * ((T2 * ‖fderiv ℝ Λ q‖ + T3) * ‖e‖ * ‖a‖) + M2G * ((T1 * ‖e‖) * (T1 * ‖a‖))) * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
            refine h1.trans (add_le_add ?_ ?_)
            · exact mul_le_mul_of_nonneg_left h4 hM1G
            · exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) hM2G
        _ = (M1G * T2) * ‖fderiv ℝ Λ q‖ * (‖e‖ * ‖a‖ * ‖x‖) + (M1G * T3 + M2G * T1 ^ 2) * (‖e‖ * ‖a‖ * ‖x‖) := by ring
        _ ≤ M * ‖fderiv ℝ Λ q‖ * (‖e‖ * ‖a‖ * ‖x‖) + M * (‖e‖ * ‖a‖ * ‖x‖) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right hD2GM2 hnn)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2GM1 hDΛ0) hnn
        _ = M * (1 + ‖fderiv ℝ Λ q‖) * ‖e‖ * ‖a‖ * ‖x‖ := by ring
  have hK10 : 0 ≤ K1 M A₀⁻¹ := by unfold K1; positivity
  refine fun q hq => ⟨(hΛb q hq).trans hMΛM, cn_opNorm_le _ hK10 fun a => ?_, fun e a b => K.stage2 hq e a b⟩
  refine cn_opNorm_le _ (by positivity) fun b => ?_
  exact le_of_le_of_eq (K.stage1 hq a b) (by ring)

end ChartNorm
end Approx
end EinsteinSmallDiameter
