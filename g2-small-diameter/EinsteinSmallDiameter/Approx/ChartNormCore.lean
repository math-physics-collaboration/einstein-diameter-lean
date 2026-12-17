import EinsteinSmallDiameter.Approx.ChartNormStr
import EinsteinSmallDiameter.Approx.ChartNormKData
import EinsteinSmallDiameter.Approx.ChartNormR
import EinsteinSmallDiameter.Approx.ChartNormBounds
import EinsteinSmallDiameter.Approx.ChartNormPhi

/-!
# `ChartNormCore`: the chart bound for the reading of the torsion, from `E6`-level bounds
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

theorem cn_Lam_equiv (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : 0 < ρ) (q : E7)
    (hinv : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q).IsInvertible) :
    ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = Lam I Φ ρ q := by
  obtain ⟨e1, he1⟩ : (dPhi Φ q).IsInvertible := hinv
  obtain ⟨e2, he2⟩ := bt_cofr_iso_aux I (Φ q)
  refine ⟨(e1.trans e2).trans (ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (inv_ne_zero hρ.ne'))), ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : (e1 : E7 →L[ℝ] E7) x = dPhi Φ q x := congrArg (fun L => L x) he1
  have h2 : (e2 : E7 →L[ℝ] E7) = cofr I (Φ q) := he2
  simp only [Lam, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  show ρ⁻¹ • (e2 (e1 x)) = ρ⁻¹ • cofr I (Φ q) (dPhi Φ q x)
  rw [← h2]
  exact congrArg (fun w => ρ⁻¹ • (e2 : E7 →L[ℝ] E7) w) h1

/-- the scalar reading of `φ_add` is `Λ^*φ(c̃)` (at every point) -/
theorem cn_psi_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : 0 < ρ) (p : E7) :
    pullAlt (Lam I Φ ρ p) (stdForm (c6 I.P (toE6 (bulkProj I.D (Φ p))))) =
      ρ⁻¹ ^ 3 • chartReading Φ (phiAdd I) p := by
  have h1 := cnp_bt_phiAdd_std I (Φ p)
  rw [cn_chartReading_eq, h1]
  have : (pullAlt (cofr I (Φ p)) (stdForm (cvec I.P (bulkProj I.D (Φ p))))).compContinuousLinearMap (dPhi Φ p) =
      pullAlt ((cofr I (Φ p)).comp (dPhi Φ p)) (stdForm (cvec I.P (bulkProj I.D (Φ p)))) := by
    ext v; rfl
  rw [this, ← cn_pullAlt_scalar]
  simp only [c6, Equiv.symm_apply_apply, Lam]

/-- the reading of the torsion in the chart -/
theorem cn_R_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : 0 < ρ) (t : H → Alt 4) (q : E7)
    (hf : IsFrameForm I t (Φ q)) :
    ρ⁻¹ ^ 4 • chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) q =
      pullAlt (Lam I Φ ρ q) ((t ∘ toE6.symm) (toE6 (bulkProj I.D (Φ q)))) := by
  have ecr : chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) q =
      (atPoint (torsionOf (Scales.τ₀ I.P) (phiAdd I)) (Φ q)).compContinuousLinearMap (dPhi Φ q) := rfl
  rw [ecr]
  have hf' : atPoint (torsionOf (Scales.τ₀ I.P) (phiAdd I)) (Φ q) =
      pullAlt (cofr I (Φ q)) (t (bulkProj I.D (Φ q))) := hf
  rw [hf']
  have : (pullAlt (cofr I (Φ q)) (t (bulkProj I.D (Φ q)))).compContinuousLinearMap (dPhi Φ q) =
      pullAlt ((cofr I (Φ q)).comp (dPhi Φ q)) (t (bulkProj I.D (Φ q))) := by
    ext v; rfl
  rw [this, ← cn_pullAlt_scalar]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Lam]

theorem cn_dstd_norm : ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (m : ℝ) (i : Fin 6), ‖dstd m i‖ ≤ Cd * |m| := by
  refine ⟨∑ i : Fin 6, ‖dstd 1 i‖, by positivity, fun m i => ?_⟩
  have : dstd m i = m • dstd 1 i := by
    unfold dstd
    fin_cases i <;> simp [dstd] <;> (try module)
  rw [this, norm_smul, Real.norm_eq_abs, mul_comm]
  gcongr
  exact Finset.single_le_sum (f := fun i : Fin 6 => ‖dstd 1 i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

set_option maxHeartbeats 800000 in
theorem cn_core {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c))
    (A₀ Dc DF Dd Dt : ℝ) (hA₀ : 0 < A₀) (hDc : 0 ≤ Dc) (hDF : 0 ≤ DF) (hDd : 0 ≤ Dd) (hDt : 0 ≤ Dt) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I : ConstructionInput}, HasPaperCurvature I → I.P.L2 = I.P.L3 →
      ∀ {Φ : E7 → BulkCover I.D}, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → ∀ {ρ : ℝ}, 0 < ρ →
      ∀ {U : Set E7}, IsOpen U → (∀ q ∈ U, (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ q).IsInvertible) →
      (∀ q ∈ U, 0 < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ q))) →
      (∀ q ∈ U, cvec I.P (bulkProj I.D (Φ q)) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ) →
      (∀ q ∈ U, ∀ i : Fin 6, ‖DIter I.P [i] (c6 I.P) (toE6 (bulkProj I.D (Φ q)))‖ ≤ Dc / ρ) →
      (∀ q ∈ U, ∀ i j : Fin 6, ‖DIter I.P [j] (DIter I.P [i] (c6 I.P)) (toE6 (bulkProj I.D (Φ q)))‖ ≤ Dc / ρ ^ 2) →
      (∀ q ∈ U, ‖FF I (toE6 (bulkProj I.D (Φ q)))‖ ≤ DF / ρ) →
      (∀ q ∈ U, ∀ i : Fin 6, ‖DIter I.P [i] (FF I) (toE6 (bulkProj I.D (Φ q)))‖ ≤ DF / ρ ^ 2) →
      (∀ i : Fin 6, ρ * ‖dstd (Scales.mt I.P) i‖ ≤ Dd) →
      (∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) q‖ ≤ A₀) →
      (∀ q ∈ U, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ⁻¹ ^ 3 • chartReading Φ (phiAdd I) q) v‖ ^ 2) →
      ∀ (t : H → Alt 4) {B : ℝ}, 0 ≤ B →
      (∀ q ∈ U, ContDiffAt ℝ ∞ (t ∘ toE6.symm) (toE6 (bulkProj I.D (Φ q)))) →
      (∀ q ∈ U, ‖t (bulkProj I.D (Φ q))‖ ≤ B) →
      (∀ q ∈ U, ∀ i : Fin 6, ‖DIter I.P [i] (t ∘ toE6.symm) (toE6 (bulkProj I.D (Φ q)))‖ ≤ Dt * B / ρ) →
      (∀ q ∈ U, ∀ i j : Fin 6, ‖DIter I.P [j] (DIter I.P [i] (t ∘ toE6.symm)) (toE6 (bulkProj I.D (Φ q)))‖ ≤
        Dt * B / ρ ^ 2) →
      (∀ q ∈ U, IsFrameForm I t (Φ q)) →
      ∀ q ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun p => ρ⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) p) q‖ ≤ K * B := by
  obtain ⟨M, K1', K2', hM, hK1, hK2, hlam⟩ := cn_lam_bounds hδ hpos A₀ Dc DF Dd hA₀ hDc hDF hDd
  obtain ⟨K, hK0, hR⟩ := cn_R_bounds M K1' K2' Dt hM hK1 hK2 hDt
  refine ⟨K, hK0, ?_⟩
  intro I hF h23 Φ hΦ ρ hρ U hU hinv hrmin hcδ hDc1 hDc2 hF0 hF1 hdd hψj hψlow t B hB ht htB0 htB1 htB2 hframe
  have hΛ := Lam_smooth I Φ hΦ ρ
  have hY : ContDiff ℝ ∞ (fun p => toE6 (bulkProj I.D (Φ p))) := by
    have h1 : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (fun p => toE6 (bulkProj I.D (Φ p))) :=
      contMDiff_toE6.comp ((bt_bulkProj_smooth I.D).comp hΦ)
    exact h1.contDiff
  have hrel : FrameRel I.P ρ (Lam I Φ ρ) (fun p => toE6 (bulkProj I.D (Φ p))) U := by
    intro q hq v
    rw [frame_rel I Φ hΦ q v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← cn_cofr_dPhi I Φ hρ.ne' q v]
    rfl
  have hinvΛ : ∀ q ∈ U, ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = Lam I Φ ρ q :=
    fun q hq => cn_Lam_equiv I Φ hρ q (hinv q hq)
  have hψeq : (fun p => pullAlt (Lam I Φ ρ p) (stdForm (c6 I.P (toE6 (bulkProj I.D (Φ p)))))) =
      fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiAdd I) p := funext (cn_psi_eq I Φ hρ)
  have hΛb := hlam hρ hU hΛ hY hrel hinvΛ
    (fun q hq => c6_smooth I.P h23 _ (by
      show 0 < rmin _ _ _ (toE6.symm (toE6 (bulkProj I.D (Φ q))))
      rw [Equiv.symm_apply_apply]; exact hrmin q hq))
    (fun q hq => hcδ q hq) hDc1 hDc2
    (fun q hq => FF_smooth I hF h23 _ (by
      show 0 < rmin _ _ _ (toE6.symm (toE6 (bulkProj I.D (Φ q))))
      rw [Equiv.symm_apply_apply]; exact hrmin q hq))
    hF0 hF1 hdd
    (fun q hq u v => hstr_chart I Φ hΦ hρ q u v)
    (fun q hq j hj => by have := hψj q hq j hj; rwa [← hψeq] at this)
    (fun q hq v => by have := hψlow q hq v; rwa [← cn_psi_eq I Φ hρ q] at this)
  have hRb := hR hρ hU hΛ hY hrel hΛb hB ht
    (fun q hq => by simpa [Function.comp] using htB0 q hq) htB1 htB2
  intro q hq j hj
  have hev : (fun p => ρ⁻¹ ^ 4 • chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiAdd I)) p) =ᶠ[nhds q]
      (fun p => pullAlt (Lam I Φ ρ p) ((t ∘ toE6.symm) (toE6 (bulkProj I.D (Φ p))))) := by
    filter_upwards [hU.mem_nhds hq] with p hp using cn_R_eq I Φ hρ t p (hframe p hp)
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
  exact hRb q hq j hj

end ChartNorm
end Approx
end EinsteinSmallDiameter
