import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3c
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux3
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux1
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux2

/-!
# Near-plane coframe, file h: pieces of the end coframe bound (E) (`n3_end` itself: `AtlasModelsArrNearAuxN3m.lean`)

`n3_end : N3End Is` (statement in `AtlasModelsArrNearAuxN3c.lean`): for a near-plane end chart `Φ` with lift `Λ` (hypotheses of `arrN_GE`),
`M₂(w) = s'⁻¹ (θ̃, e)(Λ w) ∘ DΛ(w)` is `C³` on the unit ball with jets `≤ B` and `‖M₂(w) v‖ ≥ ‖v‖/B`.

Plan (what exists, what is missing).
* Rows. `aek_reading_theta`/`aek_reading_coframe` (`AtlasEndKernelAux3`) read `θ̃`, `eⁱ` through `Λ` as `aekThetaFo`/`aekCoFo` of the `W`-chart
  `ghChartW`; they assume a GLOBAL `w : E7 → E3 × C2` with values in the tube and a globally smooth `Φ`: redo POINTWISE for `v ∈ B(0,1)`
  (`mfderiv_comp` at `v`, germ of `Λ` is `lift ∘ ghChartW`). Tube membership `0 < |z|²`, `g_s|z|² < r₁` of `ghF(wProj v)` follows from
  `Φ v ∈ CoreCover` (`r(endMap z) = |z|²` for `|z|² > R₁`, `|z|² ≥ (7/8)|x₀| > (7/4)R₁`).
* Jets. `aek_readU_endE` and `aek_readU_gsTheta` (`AtlasEndKernelAux2`) are stated for `GHPtG … hi` (any `hi`) and give `EndReadU … 3` for the six
  `e`-rows and for `g_s θ_model`; only the connection part `basicPull A_F` (`aek_basicPull_read` inside `aek_readU_theta`) uses the
  region `{‖p.2 − g_s x₀‖ ≤ s/8} ⊆ {|X| < r₁}`, which needs `g_s|x₀| + s'/8 < r₁` (true only for the chart POINTS `p(v)`, `v ∈ B(0,1)`, by
  `Φ v ∈ CoreCover`; not for the closed `s/8`-ball): copy `aek_basicPull_read` with the hypotheses on `p(v)` for `v ∈ ball` only.
* Lower bound. `bridge` (`ShellBoundsDiamAux4Plus2`) writes `coframeSq(dΛ u)` in end coordinates; `pcb_end_band'` (`ShellBoundsDiamAux4Plus`)
  compares it with `‖dpaLam a‖² + g_s² g_Y(d)` but ONLY for `|z|² > 2R₁`: the chart reaches `|z|² ≥ (7/8)|x₀| > (7/4)R₁`, so copy it with
  threshold `(7/4)R₁` (its inputs: `pcb_gY_comp'` via `pullMetric_lower_compact AH (35R₁/32)`, `V = 1 − 2/|z|² ≥ 3/7`, `gauge8_bound_weak`);
  then `end_metric_lowerG` (`AtlasEndRawAux4`, `GHPtG`) for `g_Y` along `ghF` and the explicit `T³` part (`chartT`) give `Q₂ ≥ c s'²‖v‖²`.
  Alternatively through `RefPhi` of `Φ` (`arrN_chartRef`) and `pcb_final`, but its band hypothesis `min(2R, L_T/16) ≤ g_s r_Y` is not available.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs PcbPlus ExtX4 Phi1RR2 ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-! ### (E-a) the readings of `θ̃` and `eⁱ` through `Λ`, pointwise -/

/-- POINTWISE version of `aek_mfderiv_Phi`: only the germ of `Λ` at `v` is used. -/
theorem n3_mfderiv_lift_local (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) {v : E7}
    (hw : ContDiffAt ℝ ∞ w v) (ht : w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D)
    (hΦs : ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ v) (hΦv : ∀ᶠ u in nhds v, (Φ u).1 = I.N.lift Fm (w u)) (ξ : E7) :
    mfderiv 𝓘₇ 𝓘₇ Φ v ξ = mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v) (fderiv ℝ w v ξ) := by
  have hval : (Subtype.val : BulkCover I.D → I.D.P) ∘ Φ =ᶠ[nhds v] (I.N.lift Fm) ∘ w := hΦv
  have hlift : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v) :=
    ((I.N.lift_smooth Fm).contMDiffAt ((isOpen_tubeDom I.P).mem_nhds ht)).mdifferentiableAt (by simp)
  have hwd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3 × C2) w v := hw.contMDiffAt.mdifferentiableAt (by simp)
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ v := hΦs.mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v) :=
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)) _
  have h1 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) v hvd hΦd
  have h2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘₇) v hlift hwd
  have e : mfderiv 𝓘₇ 𝓘₇ ((Subtype.val : BulkCover I.D → I.D.P) ∘ Φ) v =
      mfderiv 𝓘₇ 𝓘₇ ((I.N.lift Fm) ∘ w) v := hval.mfderiv_eq
  have h3 : ((mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v)).comp (mfderiv 𝓘₇ 𝓘₇ Φ v)) ξ =
      ((mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v)).comp (mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) w v)) ξ := by
    rw [← h1, ← h2, e]; rfl
  have h3' : (mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Φ v)) ((mfderiv 𝓘₇ 𝓘₇ Φ v) ξ) =
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (w v)) ((mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) w v) ξ) := h3
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (U := bulkCoverOpens I.D) (Φ v) (mfderiv 𝓘₇ 𝓘₇ Φ v ξ)
  rw [h4] at h3'
  rw [h3', mfderiv_eq_fderiv]; rfl

theorem n3_reading_theta_local (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) {v : E7}
    (hw : ContDiffAt ℝ ∞ w v) (ht : w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D)
    (hΦs : ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ v) (hΦv : ∀ᶠ u in nhds v, (Φ u).1 = I.N.lift Fm (w u)) :
    chartReading Φ (thetaCover I.D).val v = (aekThetaFo I Fm (w v)).compContinuousLinearMap (fderiv ℝ w v) := by
  refine aek_alt1_ext _ _ fun ξ => ?_
  have h1 : chartReading Φ (thetaCover I.D).val v ![ξ] =
      Existence.atPoint (thetaCover I.D).val (Φ v) ![mfderiv 𝓘₇ 𝓘₇ Φ v ξ] := by
    show ((thetaCover I.D).val (Φ v)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ v) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  rw [h1, n3_mfderiv_lift_local I Fm w hw ht Φ hΦs hΦv ξ,
    (bridge_vec I Fm (w v) ht (Φ v) hΦv.self_of_nhds (fderiv ℝ w v ξ)).1]
  have h2 : (aekThetaFo I Fm (w v)).compContinuousLinearMap (fderiv ℝ w v) ![ξ] =
      aekThetaFo I Fm (w v) ![fderiv ℝ w v ξ] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, aek_comp_vec1]
  rw [h2, aek_thetaFo_apply]

theorem n3_reading_coframe_local (I : ConstructionInput) (Fm : Fam) (w : E7 → E3 × C2) {v : E7}
    (hw : ContDiffAt ℝ ∞ w v) (ht : w v ∈ tubeDom I.P) (Φ : E7 → BulkCover I.D)
    (hΦs : ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ v) (hΦv : ∀ᶠ u in nhds v, (Φ u).1 = I.N.lift Fm (w u)) (i : Fin 6) :
    chartReading Φ (coframeCover I.D i) v = (aekCoFo I Fm i (w v)).compContinuousLinearMap (fderiv ℝ w v) := by
  refine aek_alt1_ext _ _ fun ξ => ?_
  have h1 : chartReading Φ (coframeCover I.D i) v ![ξ] = eC i (Φ v) ![mfderiv 𝓘₇ 𝓘₇ Φ v ξ] := by
    show (coframeCover I.D i (Φ v)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ v) ![ξ] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  rw [h1, n3_mfderiv_lift_local I Fm w hw ht Φ hΦs hΦv ξ,
    (bridge_vec I Fm (w v) ht (Φ v) hΦv.self_of_nhds (fderiv ℝ w v ξ)).2 i, eLin_eq_hv]
  have h2 : (aekCoFo I Fm i (w v)).compContinuousLinearMap (fderiv ℝ w v) ![ξ] =
      aekCoFo I Fm i (w v) ![fderiv ℝ w v ξ] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, aek_comp_vec1]
  rw [h2, aek_coFo_apply]

/-! ### (E-c) chart points lie in the tube; smoothness of `ghChartW` -/

/-- Chart points of a near-plane end chart lie in the tube (from `Φ v ∈ CoreCover`). -/
theorem n3_tube (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s' hi : ℝ) (n₀ : E3)
    (hG : GHPtG P AH north x₀ s' hi) (Φ : E7 → CoreCover P AH)
    (hΦe : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU P AH n₀ north x₀ ψ₀ s' w) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghChartW P n₀ north x₀ ψ₀ s' v ∈ tubeDom P := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have hw : ‖wProj v‖ ≤ 1 := ((prc_wProj_norm_le v).trans hv1.le)
  obtain ⟨hb1, -⟩ := ghF_sqNorm_boundsG P AH north x₀ ψ₀ s' hi hG hw
  have hR := AH.two_lt_R₁
  have hx0 := hG.2.1
  have hz1 : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s' (wProj v)) := by
    have := hG.2.1; nlinarith [norm_nonneg x₀]
  show 0 < sqNorm (ghF P north x₀ ψ₀ s' (wProj v)) ∧ P.gs * sqNorm (ghF P north x₀ ψ₀ s' (wProj v)) < P.r1
  refine ⟨by linarith, ?_⟩
  have h2 := (Φ v).2
  have h3 : (Φ v).1 = endChartU P AH n₀ north x₀ ψ₀ s' v := hΦe v hv
  have h4 : P.gs * AH.r (Φ v).1.2 < P.r1 := h2
  rw [h3] at h4
  have h5 : (endChartU P AH n₀ north x₀ ψ₀ s' v).2 = AH.endMap (ghF P north x₀ ψ₀ s' (wProj v)) := rfl
  rw [h5, AH.r_endMap _ hz1] at h4
  exact h4

/-- `ghChartW` is smooth at the points of the unit ball. -/
theorem n3_ghChartW_contDiffAt (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' hi : ℝ)
    (hG : GHPtG P AH north x₀ s' hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ContDiffAt ℝ ∞ (ghChartW P n₀ north x₀ ψ₀ s') v := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have h1 := (aek_ghF_contDiffAt P AH north x₀ ψ₀ s' hi hG hw)
  have h2 : ContDiff ℝ ∞ (fun v : E7 => n₀ + chartT P n₀ s' v) := contDiff_const.add (chartT P n₀ s').contDiff
  exact h2.contDiffAt.prodMk (h1.comp v wProj.contDiff.contDiffAt)

/-! ### (E-e) the `e`-rows -/

/-- `aek_readU_coframe` for `GHPtG` with `hi = 2 r_c` (the proof of `aek_readU_coframe` with the hypotheses unfolded). -/
theorem n3_readU_coframe : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput) (Fm : Fam) (i : Fin 6) (n₀ : E3) (north : Bool)
    (x₀ : E3) (ψ₀ s : ℝ), GHPtG I.P I.AH north x₀ s (2 * Scales.rc I.P) →
    EndReadU I.P n₀ north x₀ ψ₀ s (k := 1) (aekCoFo I Fm i) 3 C := by
  obtain ⟨C, hC0, hC⟩ := aek_readU_endE
  refine ⟨C, hC0, fun I Fm i n₀ north x₀ ψ₀ s hG => ?_⟩
  have hm : Scales.mt I.P * (I.P.gs * ‖x₀‖) ≤ 1 := by
    have h1 := aek_mt_LT_le I.P
    have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
    have h2 : I.P.gs * ‖x₀‖ ≤ I.P.LT / 4 := by have := hG.2.2.2.1; rw [hrc] at this; linarith
    have hmt0 : 0 ≤ Scales.mt I.P := by unfold Scales.mt; have := I.P.L2_pos; have := I.P.L3_pos; have := I.P.LT_pos; positivity
    calc Scales.mt I.P * (I.P.gs * ‖x₀‖) ≤ Scales.mt I.P * (I.P.LT / 4) := by gcongr
      _ = 1 / 4 * (Scales.mt I.P * I.P.LT) := by ring
      _ ≤ 1 := by nlinarith
  have h := hC I.P I.AH n₀ north x₀ ψ₀ s _ hG hm (BulkTorsion.psiPerm Fm i)
  rcases aek_psiSign_cases Fm i with h1 | h1
  · have e : aekCoFo I Fm i = fun w ↦ endE I.P (BulkTorsion.psiPerm Fm i) w.1 w.2 := by
      funext q; simp [aekCoFo, h1]
    rw [e]; exact h
  · have e : aekCoFo I Fm i = fun w ↦ -(endE I.P (BulkTorsion.psiPerm Fm i) w.1 w.2) := by
      funext q; simp only [aekCoFo, h1]; exact neg_one_smul ℝ (endE I.P (BulkTorsion.psiPerm Fm i) q.1 q.2)
    rw [e]; exact X6.endReadU_neg_X6 _ _ _ _ _ _ _ _ _ h

/-- **(E-e) the six `e`-rows of `Λ`** have jets `≤ C` on the unit ball (from `n3_readU_coframe`). -/
theorem n3_end_erow (I : ConstructionInput) (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
    (Φ : E7 → CoreCover I.P I.AH) (Λ : E7 → BulkCover I.D)
    (hG : GHPtG I.P I.AH north x₀ s' (2 * Scales.rc I.P))
    (hΦe : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s' w)
    (hΛ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1))
    (hΛl : ∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s' w))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i : Fin 6, EndReadU I.P n₀ north x₀ ψ₀ s' (k := 1) (aekCoFo I Fm i) 3 C) (i : Fin 6) :
    JB 3 (ball (0 : E7) 1) (fun w => s'⁻¹ • chartReading Λ (coframeCover I.D i) w) C := by
  have h1 := ShellReduceAux7.jb_of_holder_gen hC0 (hC i).1 (hC i).2
  refine h1.congr isOpen_ball (fun v hv => ?_)
  have hr := n3_reading_coframe_local I Fm (ghChartW I.P n₀ north x₀ ψ₀ s') (v := v)
    (n3_ghChartW_contDiffAt I.P I.AH n₀ north x₀ ψ₀ s' _ hG hv)
    (n3_tube I.P I.AH north x₀ ψ₀ s' _ n₀ hG Φ hΦe hv) Λ
    ((hΛ v hv).contMDiffAt (isOpen_ball.mem_nhds hv))
    (by filter_upwards [isOpen_ball.mem_nhds hv] with u hu using hΛl u hu) i
  unfold ghReadW
  rw [hr, pow_one]

/- `n3_end : N3End Is` is proved in `AtlasModelsArrNearAuxN3m.lean` (it needs files i, j, k, l, which import this file). -/

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
