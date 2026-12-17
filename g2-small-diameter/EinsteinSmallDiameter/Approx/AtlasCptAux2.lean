import EinsteinSmallDiameter.Approx.AtlasFamilyDefs

/-!
# Core compact chart family: distance in `Y` along a chart

`acpt_dist_le`: for a valid core compact piece the chart `cptChartY` is `√2`-Lipschitz from the Euclidean ball to `Y`
(Riemannian distance of `Y`, AH1: `IsRiemannianManifold`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_dist_le (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    {z₀ z : E4} (h₀ : ‖z₀‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs) (h₁ : ‖z‖ ≤ 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs) :
    dist (cptChartY I B z₀) (cptChartY I B z) ≤ Real.sqrt 2 * ‖z - z₀‖ := by
  obtain ⟨-, -, -, -, -, -, hz⟩ := hB
  set ϱ := 2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs with hϱ
  let aff : ℝ → E4 := fun t => z₀ + t • (z - z₀)
  let γ : ℝ → I.AH.Y := fun t => cptChartY I B (aff t)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖aff t‖ ≤ ϱ := by
    intro t ht
    have : aff t = (1 - t) • z₀ + t • z := by simp only [aff]; module
    rw [this]
    calc _ ≤ ‖(1 - t) • z₀‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖z₀‖ + t * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
            abs_of_nonneg ht.1]
      _ ≤ (1 - t) * ϱ + t * ϱ := by gcongr <;> linarith [ht.1, ht.2]
      _ = ϱ := by ring
  have hT : ∀ t, B.zc + B.A (aff t) ∈ (extChartAt 𝓘₄ B.yc).target → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ ∞ γ t := by
    intro t ht
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ ∞ (fun t : ℝ => B.zc + B.A (aff t)) t :=
      (contDiff_const.add (B.A.contDiff.comp ((contDiff_const.add (contDiff_id.smul contDiff_const))))).contMDiff.contMDiffAt
    exact ((contMDiffOn_extChartAt_symm B.yc).contMDiffAt ((isOpen_extChartAt_target B.yc).mem_nhds ht)).comp t h1
  have hmt : ∀ t ∈ Icc (0 : ℝ) 1, B.zc + B.A (aff t) ∈ (extChartAt 𝓘₄ B.yc).target := fun t ht =>
    (hz _ (mem_closedBall_zero_iff.2 (hmem t ht))).1
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1‖ₑ ≤ ENNReal.ofReal (Real.sqrt 2 * ‖z - z₀‖) := by
    intro t ht
    have hc := hT t (hmt t ht)
    have hg : MDifferentiableAt 𝓘₄ 𝓘₄ (cptChartY I B) (aff t) := by
      have : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (cptChartY I B) (aff t) := by
        have h1 : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun z : E4 => B.zc + B.A z) (aff t) :=
          (contDiff_const.add B.A.contDiff).contMDiff.contMDiffAt
        have hgc : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ B.yc).symm (B.zc + B.A (aff t)) :=
          (contMDiffOn_extChartAt_symm B.yc).contMDiffAt ((isOpen_extChartAt_target B.yc).mem_nhds (hmt t ht))
        exact ContMDiffAt.comp (aff t) hgc h1
      exact this.mdifferentiableAt (by simp)
    have hfc : ContMDiff 𝓘(ℝ, ℝ) 𝓘₄ ∞ aff := (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₄ aff t := (hfc t).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1 = mfderiv 𝓘₄ 𝓘₄ (cptChartY I B) (aff t) (z - z₀) := by
      have := mfderiv_comp t hg hf
      show mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (cptChartY I B ∘ aff) t 1 = _
      rw [this]
      simp only [ContinuousLinearMap.comp_apply]
      have hd : HasDerivAt aff (z - z₀) t := by
        have := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        simpa [aff] using this
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘₄ aff t 1 = z - z₀ := by
        have := hd.hasFDerivAt.hasMFDerivAt.mfderiv
        rw [this]
        show (ContinuousLinearMap.toSpanSingleton ℝ (z - z₀)) 1 = z - z₀
        simp
      rw [h2]
    rw [h1]
    have hb := (((hz _ (mem_closedBall_zero_iff.2 (hmem t ht))).2.2.1) (z - z₀)).2
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hb
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 1) := fun t ht =>
    ((hT t (hmt t ht)).of_le (by exact_mod_cast le_top)).contMDiffWithinAt
  have key := Manifold.riemannianEDist_le_pathELength (I := 𝓘₄) hγ (x := γ 0) (y := γ 1) rfl rfl zero_le_one
  have hlen : Manifold.pathELength 𝓘₄ γ 0 1 ≤ ENNReal.ofReal (Real.sqrt 2 * ‖z - z₀‖) := by
    unfold Manifold.pathELength
    calc _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt 2 * ‖z - z₀‖) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Icc hder
      _ = _ := by simp
  have e0 : γ 0 = cptChartY I B z₀ := by simp [γ, aff]
  have e1 : γ 1 = cptChartY I B z := by simp [γ, aff]
  rw [e0, e1] at key
  have hedist : edist (cptChartY I B z₀) (cptChartY I B z) ≤ ENNReal.ofReal (Real.sqrt 2 * ‖z - z₀‖) := by
    rw [IsRiemannianManifold.out (I := 𝓘₄)]
    exact key.trans hlen
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hedist

end Approx
end EinsteinSmallDiameter
