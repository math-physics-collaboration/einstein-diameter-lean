import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux4
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux5
import EinsteinSmallDiameter.Approx.ShellBoundsAux

/-!
# Bulk kernel clause, auxiliary 6: the `θ̃` clause

`‖ρ⁻¹ Φ^*θ̃‖_{C²(B(0,c₀))} ≤ A` for the squashed bulk chart, uniformly for `N ≥ N₀`, `c₀ ≤ 1/75`, pieces and parameters:
`Φ^*θ̃ = ρ dv⁰ + β` (`abt_chart_theta`), `β` the radial integral of `Φ^*dθ̃ = Λ^* FF` (`abk_G_identity`), jets of `β` from
`abt_beta_jets` and of `Λ^*FF` from `abk_G_jets`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

theorem abk_iter_const_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (f : E7 → V) {x : E7} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (hj : j ≠ 0) :
    iteratedFDeriv ℝ j (fun y => c + f y) x = iteratedFDeriv ℝ j f x := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (f := fun _ : E7 => c) (g := f) (x := x)
    contDiffAt_const hf
  have e : (fun y => c + f y) = (fun _ : E7 => c) + f := rfl
  rw [e, h, iteratedFDeriv_const_of_ne hj]
  simp

theorem abk_coord0_norm : ‖(E7.coord 0 : E7 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, Real.norm_eq_abs]; exact cn_abs_coord_le 0 p

theorem abk_theta_clause (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (A N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ (c₀ : ℝ) (B : BulkPiece (Is N)), BulkPieceOK (Is N) c₀ B → c₀ ≤ 1 / 75 →
      ∀ q ∈ bulkKp (Is N) c₀ B,
        holderENormOn 2 0 (ball 0 c₀) (fun p => (q 7)⁻¹ • chartReading
          (fun p => bulkChartUp (Is N) (bulkCentre (Is N) B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p))
          (thetaCover (Is N).D).val p) ≤ ENNReal.ofReal A := by
  obtain ⟨K, N₀, hK0, hJ⟩ := abk_G_jets hI hF
  refine ⟨5 * (1 + 3 * K), N₀, fun N hN c₀ B hB hc q hq => ?_⟩
  have hc0 := hB.1
  obtain ⟨hsq, hs7⟩ := abx_kp_scale (Is N) c₀ B hB hq
  have hρp : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  set ρ := q 7 with hρ
  set c := bulkCentre (Is N) B q with hcdef
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 c₀ with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ c₀ := fun p hp => (mem_ball_zero_iff.1 hp).le
  have hv16 : ∀ p ∈ U, ‖v16 p‖ ≤ 2 * c₀ := fun p hp =>
    (abx_v16_norm p).trans (by linarith [hn2 p hp])
  set Φr : E7 → BulkCover (Is N).D := fun p => bulkChartUp (Is N) c ρ p with hΦr
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φr p := fun p hp =>
    abx_chart_smoothAt (Is N) c ρ (w := fun v => v) contDiff_id
      (abx_hdom_raw (Is N) c₀ B hB q ρ hs7 p (by linarith [hn2 p hp]))
  have hG : ∀ p ∈ U, toE6 (bulkProj (Is N).D (Φr p)) = abxBase (Is N).P ρ u p := fun p hp =>
    abx_chartUp_base_raw (Is N) c₀ B hB q ρ hs7 p (by linarith [hn2 p hp])
  have hdomτ : ∀ y ∈ ball (0 : E7) c₀, ∀ τ : ℝ, |τ| < 3 → (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y)) :=
    fun y hy τ hτ => abx_hdom_tau (Is N) c₀ B hB hc (abx_mt_s2_le (Is N) c₀ B hB hq) q ρ hs7 y (hv16 y hy) τ hτ
  have hΦM : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp (Is N) c ρ) (ball 0 c₀) := fun p hp =>
    (hΦsm p hp).contMDiffWithinAt
  -- the reading of θ̃ in the squashed chart equals the one in the raw chart on the ball
  have hsqr : ∀ x ∈ U, chartReading (fun p => bulkChartUp (Is N) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p))
      (thetaCover (Is N).D).val x = chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val x := by
    intro x hx
    have hev : (fun p => bulkChartUp (Is N) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p)) =ᶠ[nhds x] bulkChartUp (Is N) c ρ := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp
      rw [hsq, acpt_sqBall_eq hc0 (hn2 p hp)]
    have key := hev.eq_of_nhds
    have hh : ∀ (a b : BulkCover (Is N).D) (h : a = b) (L : E7 →L[ℝ] E7),
        ((thetaCover (Is N).D).val a : Alt 1).compContinuousLinearMap L =
          ((thetaCover (Is N).D).val b : Alt 1).compContinuousLinearMap L := fun a b h L => by subst h; rfl
    unfold chartReading
    rw [hev.mfderiv_eq]
    refine (hh _ _ key _).trans ?_
    congr 1
  -- the reading of dθ̃
  set G : E7 → Alt 2 := chartReading (bulkChartUp (Is N) c ρ) (TauCeti.mextDeriv (thetaCover (Is N).D).val) with hGdef
  have hGid : ∀ x ∈ U, G x = pullAlt (abxLam (Is N).P ρ x) (FF (Is N) (abxBase (Is N).P ρ u x)) := fun x hx =>
    abk_G_identity (Is N) Φr isOpen_ball hΦsm ρ u hG hx
  -- hypotheses of the jets
  have hgs : (Is N).P.gs ≤ Scales.rc (Is N).P := abx_gs_le_rc (Is N) (hI.gs_eq N)
  have hrcc := abk_rmin_centre_ge (Is N) c₀ B hB q
  have hrm : ∀ q' ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q')) := by
    intro p hp
    rw [← hG p hp, Equiv.symm_apply_apply]
    have := abx_rmin_chart (Is N) c₀ B hB q ρ hs7 p (hv16 p hp)
    have h8 : Scales.rc (Is N).P = (Is N).P.LT / 8 := rfl
    have := hB.2.1
    have := (Is N).P.LT_pos
    show _ ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p))
    linarith
  have hρle : ρ ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D c) := by
    have h := abx_rhoI_bulk_le (Is N) hgs c (by linarith [hB.2.1])
    have e : ρ = rhoI (Is N) (bulkMap (Is N) c) := by
      rw [hρ, hq.2.2.2, abx_bulkPsi_zero]
    rw [e]; exact h
  have hρLb : ρ ≤ Scales.Lb (Is N).P := by
    rw [hρ, hq.2.2.2]; exact min_le_right _ _
  have hvr : ∀ q' ∈ U, ρ / 2 ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q')) := by
    intro p hp
    rw [← hG p hp, Equiv.symm_apply_apply]
    refine le_min ?_ (by linarith)
    have h := abk_rmin_chart_centre (Is N) c₀ B hB q ρ hs7 p (hv16 p hp)
    have h2 : |ρ| * ‖v16 p‖ ≤ ρ * (1 / 75) := by
      rw [abs_of_pos hρp]
      exact mul_le_mul_of_nonneg_left ((abx_v16_norm p).trans (hn2 p hp |>.trans hc)) hρp.le
    show _ ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p))
    nlinarith
  have hmρ : Scales.mt (Is N).P * ρ ≤ 1 / 2 := abx_mt_q7_le (Is N) c₀ B hq
  have hq1 : ∀ q' ∈ U, ‖q'‖ ≤ 1 := fun p hp => (hn2 p hp).trans (by linarith)
  have hJ' := hJ N hN ρ hρp hmρ u isOpen_ball hq1 hrm hvr
  have hGb : ∀ x ∈ U, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i G x‖ ≤ K * ρ := by
    intro x hx i hi
    have hev : G =ᶠ[nhds x] fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGid p hp
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    exact hJ' x hx i hi
  have hGsm : ContDiffOn ℝ 2 G U := by
    intro x hx
    have hpos : abxBase (Is N).P ρ u x ∈ posSet (Is N).P := by
      show 0 < rmin _ _ _ (toE6.symm (abxBase (Is N).P ρ u x))
      exact lt_of_lt_of_le (by have := (Is N).P.LT_pos; positivity) (hrm x hx)
    have hg : ContDiffAt ℝ ∞ (FF (Is N)) (abxBase (Is N).P ρ u x) := FF_smooth (Is N) (hF N) (hI.L2_eq_L3 N) _ hpos
    have hpair : ContDiffAt ℝ ∞ (fun p => (abxLam (Is N).P ρ p, FF (Is N) (abxBase (Is N).P ρ u p))) x :=
      (abxLam_contDiff (Is N).P ρ).contDiffAt.prodMk (hg.comp x (abx_base_contDiff (Is N).P ρ u).contDiffAt)
    have hcd : ContDiffAt ℝ ∞ (fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p))) x :=
      ContDiffAt.comp (g := fun z : (E7 →L[ℝ] E7) × Alt 2 => pullAlt z.1 z.2) x
        ((csn_contDiff_pullAlt_joint 2).contDiffAt (x := (abxLam (Is N).P ρ x, FF (Is N) (abxBase (Is N).P ρ u x)))) hpair
    have hev : G =ᶠ[nhds x] fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGid p hp
    exact ((hcd.of_le (by norm_cast)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U := by
    intro x hx t ht
    rw [hUdef, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mem_ball_zero_iff.1 hx
    nlinarith [ht.2, norm_nonneg x]
  obtain ⟨hβc, hβj⟩ := abt_beta_jets (E := E7) abtIota abtIota_bound isOpen_ball hstar hn2 hGsm
    (g := fun _ => K * ρ) hGb
  set β := abtBeta (E := E7) abtIota G with hβ
  set c'' : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hc''
  -- the scaled reading
  have hread : ∀ x ∈ U, ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val x = c'' + ρ⁻¹ • β x := by
    intro x hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, abt_chart_theta (Is N) c ρ hdomτ hΦM hx (v 0)]
    simp only [hc'', ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, abxJ_apply,
      smul_eq_mul]
    field_simp
    rfl
  have hcongr : holderENormOn 2 0 U (fun p => ρ⁻¹ • chartReading
        (fun p => bulkChartUp (Is N) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p)) (thetaCover (Is N).D).val p) =
      holderENormOn 2 0 U (fun x => c'' + ρ⁻¹ • β x) :=
    holderENormOn_congr_open 2 0 isOpen_ball (fun x hx => by
      show ρ⁻¹ • chartReading (fun p => bulkChartUp (Is N) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p))
        (thetaCover (Is N).D).val x = _
      rw [hsqr x hx, hread x hx])
  show holderENormOn 2 0 U (fun p => ρ⁻¹ • chartReading
        (fun p => bulkChartUp (Is N) c (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p)) (thetaCover (Is N).D).val p) ≤ _
  rw [hcongr]
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hbd : ∀ j ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => ρ⁻¹ • β y) x‖ ≤ 3 * K := by
    intro j hj x hx
    have hcdβ : ContDiffAt ℝ 2 β x := hβc.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [iteratedFDeriv_const_smul_apply' (hcdβ.of_le (by exact_mod_cast hj)), norm_smul, Real.norm_eq_abs,
      abs_of_pos hρi]
    have h := hβj j hj x hx
    have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have h3 : c₀ * (K * ρ) + j * (K * ρ) ≤ 3 * (K * ρ) := by
      have : 0 ≤ K * ρ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show c₀ ≤ 1 by linarith) this,
        mul_le_mul_of_nonneg_right hjr this]
    calc ρ⁻¹ * ‖iteratedFDeriv ℝ j β x‖ ≤ ρ⁻¹ * (3 * (K * ρ)) := by gcongr; exact h.trans h3
      _ = 3 * K := by field_simp
  have hbound : ∀ j ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => c'' + ρ⁻¹ • β y) x‖ₑ ≤
      ENNReal.ofReal (1 + 3 * K) := by
    intro j hj x hx
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [norm_iteratedFDeriv_zero]
      have h0 := hbd 0 (by norm_num) x hx
      rw [norm_iteratedFDeriv_zero] at h0
      have hn : ‖c''‖ ≤ 1 := by
        rw [hc'', abxJ_norm]; exact abk_coord0_norm
      calc ‖c'' + ρ⁻¹ • β x‖ ≤ ‖c''‖ + ‖ρ⁻¹ • β x‖ := norm_add_le _ _
        _ ≤ 1 + 3 * K := by linarith
    · have hcdβ : ContDiffAt ℝ j (fun y => ρ⁻¹ • β y) x :=
        ((hβc.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul ρ⁻¹).of_le (by exact_mod_cast hj)
      rw [abk_iter_const_add c'' _ hcdβ hj0]
      linarith [hbd j hj x hx]
  have := ShellBoundsAux.sba_holder2_of_enorm (s := U) (fun x => c'' + ρ⁻¹ • β x) hbound
  refine this.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]

end Approx
end EinsteinSmallDiameter
