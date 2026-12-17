import EinsteinSmallDiameter.G2Export.Scale
import EinsteinSmallDiameter.Assembly.Reduction
import EinsteinSmallDiameter.MainStatementG2

/-!
# L8: one member of the sequence, with its nearly parallel G₂-structure

`Assembly.exists_closedEinstein_of_correction` rescales the *metric* `g_{φ'}` by `τ₀²/16` and forgets
`φ'`. Here the 3-form is rescaled instead: `φ'' = (τ₀/4)³ φ'` has `dφ'' = 4 Θ(φ'')`
(`nearlyParallel_rescale_four`, either sign of `τ₀`) and metric `g_{φ''} = (τ₀/4)² g_{φ'}`
(`formInner_smul_cube`). `Assembly.exists_nearlyParallelG2` applied to `φ''` gives the nearly
parallel structure with `τ₀ = 4` for the metric `g_{φ''}`, which is the metric installed by
`Assembly.closedEinsteinOfMetric` (instance transport: definitional).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Bundle Manifold Filter

namespace EinsteinSmallDiameter
namespace G2Export

open Existence Assembly

/-- **Instance transport.** A nearly parallel structure with `τ₀ = 4` for the metric `g` (installed
with `letI`, as in `Assembly.exists_nearlyParallelG2`) is one for the instances of
`closedEinsteinOfMetric S g hRic`. Definitional after `unfold closedEinsteinOfMetric` (stating the
structure field directly with `P` times out in `whnf`). -/
theorem exists_g2_closedEinsteinOfMetric (S : SevenManifold) (g : Metric7 S.M) (hRic)
    (h : letI : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) := ⟨g.toRiemannianMetric⟩
      ∃ P : NearlyParallel.NearlyParallelG2 S.M, P.τ₀ = 4) :
    ∃ P : NearlyParallel.NearlyParallelG2 (closedEinsteinOfMetric S g hRic).M, P.τ₀ = 4 := by
  unfold closedEinsteinOfMetric
  exact h

/-- **Installing the nearly parallel structure.** A smooth positive 3-form `φ` on a closed
connected 7-manifold with `dφ = 4 Θ(φ)` gives a `ClosedNearlyParallelG2Manifold` (metric `g_φ`,
the 3-form `φ`, `τ₀ = 4`); its diameter is at most any bound `B ≥ 0` on the Riemannian distances
of `g_φ`. -/
theorem exists_closedNearlyParallelG2_of_form (S : SevenManifold)
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) S.M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ)
    (hpos : ∀ x, IsPositive (φ x))
    (heq : ∀ x, atPoint (k := 4) (TauCeti.mextDeriv φ) x = (4 : ℝ) • Theta (φ x))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : S.M, riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (formMetricOf φ hφ hpos) x)
        (TauCeti.WithMetric.toWithMetric (formMetricOf φ hφ hpos) y) ≤ ENNReal.ofReal B) :
    ∃ X : ClosedNearlyParallelG2Manifold, Metric.diam (Set.univ : Set X.M) ≤ B := by
  have hRic : ∀ x : S.M, (letI : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
        ⟨(formMetricOf φ hφ hpos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) S.M).ricciTensor x =
        (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x)) := fun x ↦ by
    have h1 := ricci_formMetricOf φ hφ hpos (τ₀ := 4) four_ne_zero heq x
    have h6 : (3 / 8 : ℝ) * 4 ^ 2 = 6 := by norm_num
    rw [h6] at h1
    exact h1
  obtain ⟨P, hPτ⟩ := exists_g2_closedEinsteinOfMetric S (formMetricOf φ hφ hpos) hRic
    ((exists_nearlyParallelG2 φ hφ hpos 4 heq).imp fun _ hP ↦ hP.2)
  exact ⟨⟨closedEinsteinOfMetric S (formMetricOf φ hφ hpos) hRic, P, hPτ⟩,
    diam_closedEinsteinOfMetric_le S _ hRic hB h⟩

/-- **One member of the sequence, with the G₂-structure.** Same hypotheses as
`Assembly.exists_closedEinstein_of_correction`, same diameter bound, stronger conclusion: a
`ClosedNearlyParallelG2Manifold`.

Proof: `φ' = φ + η`, `c = τ₀/4`, `φ'' = c³ φ'`: `dφ'' = 4Θ(φ'')` (`nearlyParallel_rescale_four`),
`g_{φ''} = c² g_{φ'} ≤ 4c² g_φ` (`formInner_smul_cube`, `hcomp`), so
`d_{g_{φ''}} ≤ 2|c| d_{g_φ} ≤ (|τ₀|/4) · 2 |C| L_b`; then `exists_closedNearlyParallelG2_of_form`. -/
theorem exists_closedNearlyParallelG2_of_correction (D : G2Datum) {C e δ : ℝ}
    (hcomp : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, formInner (w + η) v v ≤ 2 ^ 2 * formInner w v v)
    (he : e ≤ δ) (hcorr : ∃ η, IsNearlyParallelCorrection D e η)
    (hdiam : ∀ x y : D.M,
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (formMetric D) x)
        (TauCeti.WithMetric.toWithMetric (formMetric D) y) ≤ ENNReal.ofReal (C * D.Lb)) :
    ∃ X : ClosedNearlyParallelG2Manifold,
      Metric.diam (Set.univ : Set X.M) ≤ |D.τ₀| / 4 * (2 * (|C| * D.Lb)) := by
  obtain ⟨η, hηs, hpos', heq', hsmall⟩ := hcorr
  have hLb := G2Datum.Lb_pos D
  have hτ := D.τ₀_ne
  have hc : D.τ₀ / 4 ≠ 0 := div_ne_zero hτ four_ne_zero
  have hφ' : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun y ↦ D.φ y + η y) :=
    isSmoothForm_add D.smooth hηs
  obtain ⟨hpos'', heq''⟩ := nearlyParallel_rescale_four (fun y ↦ D.φ y + η y) hpos' hτ heq'
  have hφ'' : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ ((D.τ₀ / 4) ^ 3 • fun y ↦ D.φ y + η y) :=
    hφ'.smul _
  refine exists_closedNearlyParallelG2_of_form D.toSevenManifold _ hφ'' hpos'' heq''
    (by positivity) fun x y ↦ ?_
  obtain ⟨K, hKr⟩ : ∃ K : ℝ≥0, (K : ℝ) = 2 * |D.τ₀ / 4| :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by positivity)⟩
  have hKpos : 0 < 2 * |D.τ₀ / 4| := by positivity
  have hK : K ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hKr
    linarith
  have hcmp : ∀ z (v : TangentSpace 𝓘(ℝ, E7) z),
      (formMetricOf _ hφ'' hpos'').inner z v v ≤ (K : ℝ) ^ 2 * (formMetric D).inner z v v := by
    intro z v
    have h1 := (hcomp (D.φ z) (η z) (D.positive z) ((hsmall z).trans he)).2 v
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (D.τ₀ / 4))
    have h3 : (formMetricOf _ hφ'' hpos'').inner z v v =
        (D.τ₀ / 4) ^ 2 * formInner (D.φ z + η z) v v :=
      formInner_smul_cube (hpos' z) hc v v
    have h4 : (formMetric D).inner z v v = formInner (D.φ z) v v := rfl
    rw [h3, h4, hKr, mul_pow, sq_abs, mul_assoc, mul_left_comm]
    exact h2
  have hτabs : |D.τ₀ / 4| = |D.τ₀| / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hKe : (K : ℝ≥0∞) = ENNReal.ofReal (2 * |D.τ₀ / 4|) := by
    rw [← hKr, ENNReal.ofReal_coe_nnreal]
  calc _ ≤ (K : ℝ≥0∞) * riemannianEDist 𝓘(ℝ, E7)
            (TauCeti.WithMetric.toWithMetric (formMetric D) x)
            (TauCeti.WithMetric.toWithMetric (formMetric D) y) :=
        riemannianEDist_withMetric_le (formMetric D) _ hK hcmp x y
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (|C| * D.Lb) := by
        gcongr
        exact (hdiam x y).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self C) hLb.le))
    _ = ENNReal.ofReal (|D.τ₀| / 4 * (2 * (|C| * D.Lb))) := by
        rw [hKe, ← ENNReal.ofReal_mul hKpos.le, hτabs]
        congr 1
        ring

end G2Export
end EinsteinSmallDiameter
