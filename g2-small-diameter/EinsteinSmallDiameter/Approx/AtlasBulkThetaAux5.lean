import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux3
import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux4

/-!
# Bulk atlas, fibre part: the reading of `θ̃` in the bulk chart `Φ = bulkChartUp`

`Φ^*θ̃ = s dv⁰ + ∫₀¹ t ι_x (Φ^* dθ̃)_{tx} dt` on `B(0, r)`, where `Φ^*dθ̃` is the reading of `dθ̃`
(explicit by `bt_dtheta` and the base-flow files). Hypotheses: the flow of `hVec (s v_H)` through `p₀` exists for
`|τ| < 3` for all `v ∈ B(0, r)`, and `Φ` is smooth on the ball.
-/

open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory intervalIntegral Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Ray structure of `bulkChartUp`. -/
theorem abt_chartUp_ray (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (y : E7)
    (hdom : ∀ τ : ℝ, |τ| < 3 → (τ, p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 y))) :
    ∀ t : ℝ, |t| < 3 / 2 → bulkChartUp I p₀ s (t • y) =
      rotB I (t * (s * E7.coord 0 y / I.P.gs)) (TauCeti.flowOf (hVec I (s • v16 y)) t p₀) := by
  intro t ht
  unfold bulkChartUp
  have h16 : v16 (t • y) = t • v16 y := by
    ext i; simp [v16]
  have hc : E7.coord 0 (t • y) = t * E7.coord 0 y := by simp
  rw [h16, smul_comm s t, hc, abx_hFlow_scale I (s • v16 y) p₀ (ε := 3) hdom (by
    have := abs_nonneg t; linarith)]
  congr 2
  ring


/-- **The reading of `θ̃` in the bulk chart.** `ℓ(ξ) = s ξ⁰`. -/
theorem abt_chart_theta (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) {r : ℝ}
    (hdom : ∀ y ∈ ball (0 : E7) r, ∀ τ : ℝ, |τ| < 3 → (τ, p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 y)))
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I p₀ s) (ball 0 r)) {x : E7} (hx : x ∈ ball (0 : E7) r) (ξ : E7) :
    chartReading (bulkChartUp I p₀ s) (thetaCover I.D).val x ![ξ] = s * E7.coord 0 ξ +
      (abtBeta abtIota (chartReading (bulkChartUp I p₀ s) (TauCeti.mextDeriv (thetaCover I.D).val)) x) ![ξ] := by
  have hgs := I.P.gs_pos
  have hu : TauCeti.IsSmoothForm 𝓘₇ ∞ (thetaCover I.D).val := (TauCeti.isSmoothForm_def ∞ _).2 (thetaCover I.D).contMDiff
  have := abt_reading_decomp (bulkChartUp I p₀ s) hΦ (thetaCover I.D).val hu (s • E7.coord 0) ?_ hx ξ
  · simpa using this
  intro y hy
  have hray := abt_chartUp_ray I p₀ s y (hdom y hy)
  set Φ := bulkChartUp I p₀ s with hΦdef
  set γ : ℝ → BulkCover I.D := fun t' =>
    rotB I (t' * (s * E7.coord 0 y / I.P.gs)) (TauCeti.flowOf (hVec I (s • v16 y)) t' p₀) with hγ
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y :=
    ((hΦ y hy).contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : HasDerivAt (fun t' : ℝ => t' • y) y 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
  have hLm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 :=
    (hL.differentiableAt).mdifferentiableAt
  have hLv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 1 = y := by
    rw [mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv]
    change (1 : ℝ) • y = y
    exact one_smul _ _
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => Φ (t' • y)) 1 1 = mfderiv 𝓘₇ 𝓘₇ Φ y y := by
    have hΦd' : MDifferentiableAt 𝓘₇ 𝓘₇ Φ ((fun t' : ℝ => t' • y) 1) := by simpa using hΦd
    have := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘₇) (I'' := 𝓘₇) (1 : ℝ) hΦd' hLm)
    refine this.trans ?_
    show mfderiv 𝓘₇ 𝓘₇ Φ ((fun t' : ℝ => t' • y) 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 1) = _
    rw [hLv]
    have key2 : ∀ z : E7, z = y → (mfderiv 𝓘₇ 𝓘₇ Φ z y : E7) = mfderiv 𝓘₇ 𝓘₇ Φ y y := by
      rintro z rfl; rfl
    exact key2 _ (one_smul ℝ y)
  have hev : (fun t' : ℝ => Φ (t' • y)) =ᶠ[nhds 1] γ := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t' ht'
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    have : |t'| < 3 / 2 := by
      have := abs_lt.1 ht'
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]
    exact hray t' this
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => Φ (t' • y)) 1 := (hev.mfderiv_eq).symm
  have hdm := hdom y hy 1 (by norm_num)
  have key := abt_ray_theta I (s • v16 y) p₀ (s * E7.coord 0 y / I.P.gs) hdm
  have hΦy : Φ y = γ 1 := by
    have := hray 1 (by norm_num)
    simpa [hγ] using this
  have e : mfderiv 𝓘₇ 𝓘₇ Φ y y = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 1 := (h1.symm).trans (congrArg (fun L => L (1 : ℝ)) h2.symm)
  rw [e, hΦy]
  have hk : (thetaCover I.D).val (γ 1) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 1] = I.P.gs * (s * E7.coord 0 y / I.P.gs) := by
    exact key
  rw [hk]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

end Approx
end EinsteinSmallDiameter
