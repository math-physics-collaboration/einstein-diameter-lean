import EinsteinSmallDiameter.Assembly.Einstein
import EinsteinSmallDiameter.Assembly.Closed

/-!
# The top-level reduction: what L2, L3, L4 deliver ⇒ `Target`


This file states and proves the last link of the proof: the outputs of the three parts (L2: the
existence theorem; L3: the manifolds; L4: the approximate solutions), packaged as two structures,
imply `Target`. The theorem that combines this link with the three parts is
`Approx.target_of_namedHypotheses` (`Approx/Final.lean`).

* `ApproxFamily` — delivered by L3 (the manifolds `M_N`) and L4 (the approximate solutions `φ_app`,
  the scale relation `|τ₀| L_b → 0` = third clause of `Existence.HScales`, and the diameter bound
  `d_{g_app} ≤ C L_b`).
* `ExistenceOutput` — delivered by L2's existence theorem applied to `ApproxFamily.D` (with the
  bounded-geometry, torsion, models, approximate-kernel and reduced-operator assumptions verified
  by L4; the solvability hypothesis is replaced by smooth solvability, `Existence/SolvInterface.lean`).

`target_of_parts` is proved from the lemmas of `FormMetric.lean` (`formInner_contMDiff`,
`exists_formInner_add_le`) and `Einstein.lean` (`exists_nearlyParallelG2`); the rescaling and the
closed-manifold construction are proved (`MetricRescale.lean`, `Closed.lean`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Bundle Manifold Filter

namespace EinsteinSmallDiameter
namespace Assembly

open Existence

/-- **What L3 + L4 deliver.** A sequence of `G₂`-data (`M_N`, `φ_app,N`, `τ₀`, scales, `r`) with
`|τ₀| L_b → 0` and with Riemannian diameter of `g_{φ_app}` at most `C · L_b`. -/
structure ApproxFamily where
  /-- The data `(M_N, φ_app, τ₀, g_s, L_T, L_b, r)`. -/
  D : ℕ → G2Datum
  /-- `|τ₀| L_b → 0` (the third clause of `HScales`; by the scale relations it is `(2πε/5)^{1/2}`). -/
  τ₀_Lb : Tendsto (fun N ↦ |(D N).τ₀| * (D N).Lb) atTop (𝓝 0)
  /-- The diameter bound `d_{g_app}(x,y) ≤ C L_b`. -/
  diam : ∃ C : ℝ, ∀ N (x y : (D N).M),
    riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (formMetric (D N)) x)
        (TauCeti.WithMetric.toWithMetric (formMetric (D N)) y) ≤ ENNReal.ofReal (C * (D N).Lb)

/-- **What L2 delivers** (its conclusion): smooth corrections `η` with `φ_app + η`
positive and nearly parallel with the same `τ₀`, and `|η|_{g_app} ≤ e N → 0`. -/
structure ExistenceOutput (A : ApproxFamily) where
  /-- The size bound of the corrections. -/
  e : ℕ → ℝ
  e_tendsto : Tendsto e atTop (𝓝 0)
  /-- For large `N`, the correction exists. -/
  correction : ∀ᶠ N in atTop, ∃ η, IsNearlyParallelCorrection (A.D N) (e N) η

/-- `L_b > 0` for a datum. -/
theorem G2Datum.Lb_pos (D : G2Datum) : 0 < D.Lb :=
  D.gs_pos.trans (D.gs_lt.trans D.LT_lt)

/-- **One member of the sequence.** If `D` admits a nearly parallel correction `η` with
`|η|_{g_φ} ≤ e ≤ δ` (`δ` as in `exists_formInner_add_le`) and `d_{g_φ} ≤ C L_b`, then there is a
closed Einstein 7-manifold (`Ric = 6g`) of diameter `≤ (|τ₀|/4) · 2 |C| L_b`.

Proof: `φ' = φ + η`, `g' = g_{φ'}`; L1 gives `Ric(g') = (3/8) τ₀² g'` (`ricci_formMetricOf`);
`ĝ = (τ₀²/16) g'` has `Ric = 6 ĝ` (`ricci_rescale_eq_six`); `d_ĝ ≤ (|τ₀|/4) d_{g'}`
(`riemannianEDist_rescale_le`) `≤ (|τ₀|/4) · 2 d_{g_φ}` (`riemannianEDist_withMetric_le`,
`g' ≤ 4 g_φ`) `≤ (|τ₀|/4) · 2 |C| L_b`. -/
theorem exists_closedEinstein_of_correction (D : G2Datum) {C e δ : ℝ}
    (hcomp : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, formInner (w + η) v v ≤ 2 ^ 2 * formInner w v v)
    (he : e ≤ δ) (hcorr : ∃ η, IsNearlyParallelCorrection D e η)
    (hdiam : ∀ x y : D.M,
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (formMetric D) x)
        (TauCeti.WithMetric.toWithMetric (formMetric D) y) ≤ ENNReal.ofReal (C * D.Lb)) :
    ∃ X : ClosedEinsteinSevenManifold,
      Metric.diam (Set.univ : Set X.M) ≤ |D.τ₀| / 4 * (2 * (|C| * D.Lb)) := by
  obtain ⟨η, hηs, hpos', heq', hsmall⟩ := hcorr
  have hLb := G2Datum.Lb_pos D
  have hτ := D.τ₀_ne
  have hφ' : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun y ↦ D.φ y + η y) :=
    isSmoothForm_add D.smooth hηs
  have hRic' := ricci_formMetricOf _ hφ' hpos' hτ heq'
  have hc : 0 < D.τ₀ ^ 2 / 16 :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hτ))) (by norm_num)
  have hRic := ricci_rescale_eq_six _ hc (k := (3 / 8) * D.τ₀ ^ 2) (by ring) hRic'
  refine ⟨closedEinsteinOfMetric D.toSevenManifold (constRescale _ _ hc) hRic, ?_⟩
  have hsqrt : Real.sqrt (D.τ₀ ^ 2 / 16) = |D.τ₀| / 4 := by
    have : D.τ₀ ^ 2 / 16 = (|D.τ₀| / 4) ^ 2 := by rw [div_pow, sq_abs]; norm_num
    rw [this, Real.sqrt_sq (by positivity)]
  rw [← hsqrt]
  refine diam_closedEinsteinOfMetric_le _ _ _ (by positivity) fun x y ↦ ?_
  have hcmp : ∀ z (v : TangentSpace 𝓘(ℝ, E7) z),
      (formMetricOf _ hφ' hpos').inner z v v ≤ ((2 : ℝ≥0) : ℝ) ^ 2 * (formMetric D).inner z v v :=
    fun z v ↦ by
      have := (hcomp (D.φ z) (η z) (D.positive z) ((hsmall z).trans he)).2 v
      show formInner (D.φ z + η z) v v ≤ ((2 : ℝ≥0) : ℝ) ^ 2 * formInner (D.φ z) v v
      push_cast
      exact this
  calc _ ≤ ENNReal.ofReal (Real.sqrt (D.τ₀ ^ 2 / 16)) * riemannianEDist 𝓘(ℝ, E7)
            (TauCeti.WithMetric.toWithMetric (formMetricOf _ hφ' hpos') x)
            (TauCeti.WithMetric.toWithMetric (formMetricOf _ hφ' hpos') y) :=
        riemannianEDist_rescale_le _ hc x y
    _ ≤ ENNReal.ofReal (Real.sqrt (D.τ₀ ^ 2 / 16)) * ((2 : ℝ≥0) * riemannianEDist 𝓘(ℝ, E7)
            (TauCeti.WithMetric.toWithMetric (formMetric D) x)
            (TauCeti.WithMetric.toWithMetric (formMetric D) y)) := by
        gcongr
        exact riemannianEDist_withMetric_le (formMetric D) _ two_ne_zero hcmp x y
    _ ≤ ENNReal.ofReal (Real.sqrt (D.τ₀ ^ 2 / 16)) *
          ((2 : ℝ≥0) * ENNReal.ofReal (|C| * D.Lb)) := by
        gcongr
        exact (hdiam x y).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self C) hLb.le))
    _ = ENNReal.ofReal (Real.sqrt (D.τ₀ ^ 2 / 16) * (2 * (|C| * D.Lb))) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (p := 2) (by norm_num)]
        congr 2

/-- **Node A9: the top-level reduction (last link).** The outputs of the three parts imply the
target statement of `MainStatement.lean`.

Proof: for `ε > 0` pick `N` with `e N ≤ δ` (the constant of `exists_formInner_add_le`),
`|τ₀| L_b (|C| + 1) < ε` and a correction; apply `exists_closedEinstein_of_correction`. -/
theorem target_of_parts (A : ApproxFamily) (E : ExistenceOutput A) : Target := by
  intro ε hε
  obtain ⟨δ, hδ, hcomp⟩ := exists_formInner_add_le
  obtain ⟨C, hC⟩ := A.diam
  have h1 : ∀ᶠ N in atTop, E.e N ≤ δ := E.e_tendsto.eventually (Iic_mem_nhds hδ)
  have h2 : ∀ᶠ N in atTop, |(A.D N).τ₀| * (A.D N).Lb * (|C| + 1) < ε := by
    have h := A.τ₀_Lb.mul_const (|C| + 1)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN1, hN2, hcorr⟩ := (h1.and (h2.and E.correction)).exists
  obtain ⟨X, hX⟩ := exists_closedEinstein_of_correction (A.D N) hcomp hN1 hcorr (hC N)
  refine ⟨X, hX.trans_lt (lt_of_le_of_lt ?_ hN2)⟩
  have hτL : 0 ≤ |(A.D N).τ₀| * (A.D N).Lb :=
    mul_nonneg (abs_nonneg _) (G2Datum.Lb_pos _).le
  have hC0 : 0 ≤ |C| := abs_nonneg C
  nlinarith

end Assembly
end EinsteinSmallDiameter
