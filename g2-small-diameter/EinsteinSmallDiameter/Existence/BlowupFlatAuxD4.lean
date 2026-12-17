import EinsteinSmallDiameter.Existence.BlowupReadingsK
import EinsteinSmallDiameter.Existence.BlowupKernelAsm
import EinsteinSmallDiameter.Existence.BlowupEg
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD3

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-!
# Mean value of the functions of the contradiction pairs (helpers of `pair_mean_value`)
-/

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Uniform convergence of `w(x_n)⁻¹ u_n` to `u₀` on `{ρ ≥ σ L_b}` (capped; as `flat_kernel_uniform`). -/
theorem pair_mean_uniform (H : L2Hyps D α δ) {i : ℕ → ℕ}
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} {uf : E7 → Alt 0}
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (hcap : ∀ n, (S.m n).cap.isSome) (u₀ : ℝ) (hu : ∀ p ∉ L, (uf p) ![] = u₀) :
    ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ z : TauCeti.WithMetric (formMetric (D (i (φs n)))),
        σ * (D (i (φs n))).Lb ≤ (D (i (φs n))).ρ z.ofWithMetric →
        |((D (i (φs n))).w δ (x (φs n)))⁻¹ * P.u (φs n) z.ofWithMetric - u₀| ≤ ε := by
  intro σ hσ ε hε
  have hσ0 : 0 < σ := hσ.1
  set Kσ : ℝ := |H.K σ| * max S.Dm 1 with hKσ
  set Kc : Set E7 := closedBall 0 (Kσ + 1) ∩ {p | σ / 4 ≤ infDist p L} with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_infDist_pt L))
  have hKcL : Kc ⊆ Lᶜ := fun p hp hpL => by
    have := hp.2
    rw [mem_setOf_eq, infDist_zero_of_mem hpL] at this
    linarith
  have hRtend := S.hR.comp hφs.tendsto_atTop
  have e1 : ∀ᶠ n in atTop, max Kσ 1 ≤ S.R (φs n) := hRtend.eventually (eventually_ge_atTop _)
  have e2 : ∀ᶠ n in atTop, S.e (φs n) < σ / 2 :=
    (S.he.comp hφs.tendsto_atTop).eventually (gt_mem_nhds (half_pos hσ0))
  have hdist' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1
    (tendstoLocallyUniformlyOn_univ.2 hdist) (closedBall 0 (Kσ + 1)) (subset_univ _)
    (isCompact_closedBall _ _)
  have e3 : ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : E7) (Kσ + 1),
      dist (infDist p L) (infDist p (S.m (φs n)).L) < σ / 4 :=
    Metric.tendstoUniformlyOn_iff.1 hdist' (σ / 4) (by positivity)
  have e4 := hU Kc hKcc hKcL ε hε
  filter_upwards [e1, e2, e3, e4] with n hR he hdn hread
  intro z hz
  obtain ⟨hsm, hB1, h0, hB3, hB4, hK⟩ := S.charts (φs n)
  obtain ⟨hκk, hcov⟩ := hK (hcap (φs n))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
  have hdm : d ∈ (S.m (φs n)).cap := Option.mem_def.2 hd
  have hd1 : 1 ≤ d := (S.m (φs n)).cap_ge d hdm
  have hdD : d ≤ S.Dm := ((S.good (φs n)).2.1 d hdm).1
  have hKd : H.K σ * d ≤ Kσ :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hdD.trans (le_max_left _ _)) (abs_nonneg _))
  have hRK : H.K σ * d ≤ S.R (φs n) := hKd.trans ((le_max_left _ _).trans hR)
  obtain ⟨v, hv, hvK0, hzv⟩ := hcov d hdm σ hσ hRK z.ofWithMetric hz
  have hvK : ‖v‖ ≤ Kσ := hvK0.trans hKd
  obtain ⟨p, hp, hpz⟩ := hzv
  have hrad0 : 0 ≤ (S.m (φs n)).rad v := by
    unfold FlatModel.rad
    exact le_min zero_le_one (by have := infDist_nonneg (x := v) (s := (S.m (φs n)).L); linarith)
  have hrad1 : (S.m (φs n)).rad v ≤ 1 := min_le_left _ _
  have hp' : p ∈ ball v ((S.m (φs n)).rad v) := ball_subset_ball (half_le_self hrad0) hp
  have hLb : 0 < (D (i (φs n))).Lb :=
    (D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)
  obtain ⟨hb1, hb2⟩ := hB1 v hv
  have hρx := csAux_rho_pos (D (i (φs n))) (x (φs n))
  have hdI : σ / 2 ≤ (S.m (φs n)).dInf p := by
    have h1 := hb2 p hp'
    rw [hpz] at h1
    have h2 : σ ≤ (D (i (φs n))).ρ z.ofWithMetric / (D (i (φs n))).ρ (x (φs n)) := by
      rw [le_div_iff₀ hρx]
      have := (D (i (φs n))).ρ_le_Lb (x (φs n))
      nlinarith
    have h3 := abs_le.1 h1
    linarith
  have hpK : p ∈ closedBall (0 : E7) (Kσ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖p - v‖ ≤ 1 / 2 := by
      have := mem_ball_iff_norm.1 hp
      linarith
    have h2 : ‖v‖ ≤ Kσ := hvK
    calc ‖p‖ = ‖v + (p - v)‖ := by simp
      _ ≤ ‖v‖ + ‖p - v‖ := norm_add_le _ _
      _ ≤ Kσ + 1 := by linarith
  have hpKc : p ∈ Kc := by
    refine ⟨hpK, ?_⟩
    have h1 := hdn p hpK
    rw [Real.dist_eq] at h1
    have h2 := (bk_dInf_le (S.m (φs n)) p)
    have h3 := (abs_lt.1 h1).1
    show σ / 4 ≤ infDist p L
    linarith
  obtain ⟨hr1, -⟩ := hread v hv p ⟨hp, hpKc⟩
  have hval : (rescReadK (D (i (φs n))) δ (x (φs n)) 0 (S.Ψ (φs n) v)
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) p) ![] =
      ((D (i (φs n))).w δ (x (φs n)))⁻¹ * P.u (φs n) z.ofWithMetric := by
    rw [← hpz]
    simp [rescReadK, chartReading, TauCeti.RoughForm.ofFunction]
    left
    rfl
  have h1 := (rescReadK (D (i (φs n))) δ (x (φs n)) 0 (S.Ψ (φs n) v)
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) p - uf p).le_opNorm ![]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    ContinuousAlternatingMap.sub_apply] at h1
  rw [hval, hu p (hKcL hpKc), Real.norm_eq_abs] at h1
  exact h1.trans hr1

/-- `formNorm` of a function viewed as a `0`-form is its absolute value. -/
theorem bfD_formNorm_ofFunction {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] (w : Alt 3)
    (u : M → ℝ) (x : M) : formNorm w (TauCeti.RoughForm.ofFunction 𝓘₇ u x) = |u x| := by
  unfold formNorm
  have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (TauCeti.RoughForm.ofFunction 𝓘₇ u x) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0) (u x) := by
    ext v
    rfl
  rw [this, ContinuousAlternatingMap.norm_constOfIsEmpty, Real.norm_eq_abs]

/-- Domination and integrability for the mean value of `u_n` (as `flat_kernel_dominated`). -/
theorem pair_mean_dominated (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (P : ContraPairs H i x) (n : ℕ) :
    (∀ z : TauCeti.WithMetric (formMetric (D (i n))),
      |((D (i n)).w δ (x n))⁻¹ * P.u n z.ofWithMetric| ≤ 1 * (D (i n)).w δ z.ofWithMetric) ∧
    Integrable (fun z : TauCeti.WithMetric (formMetric (D (i n))) =>
      ((D (i n)).w δ (x n))⁻¹ * P.u n z.ofWithMetric) (normVol (D (i n))) ∧
    Integrable (fun z : TauCeti.WithMetric (formMetric (D (i n))) =>
      (D (i n)).w δ z.ofWithMetric) (normVol (D (i n))) := by
  have hLb : 0 < (D (i n)).Lb := (D (i n)).gs_pos.trans ((D (i n)).gs_lt.trans (D (i n)).LT_lt)
  have hb : (H.G.atlas (i n)).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) ≤ 1 :=
    le_trans le_add_self (P.bound n)
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have h1 := bfD_sup_bound_K (H.G.atlas (i n)) H.G.c₀_pos δ
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) hb z.ofWithMetric
    erw [bfD_formNorm_ofFunction] at h1
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] at h1
    have hinv0 : 0 ≤ ((D (i n)).w δ (x n))⁻¹ :=
      inv_nonneg.2 (Real.rpow_nonneg (div_nonneg ((D (i n)).ρ_pos _).le hLb.le) _)
    have hinv1 : ((D (i n)).w δ (x n))⁻¹ ≤ 1 := w_inv_le_one (D (i n)) H.hδ0.le (x n)
    rw [abs_mul, abs_of_nonneg hinv0]
    exact mul_le_mul hinv1 h1 (abs_nonneg _) zero_le_one
  · have hc : Continuous (fun y : (D (i n)).M => ((D (i n)).w δ (x n))⁻¹ * P.u n y) :=
      continuous_const.mul (P.smoothu n).continuous
    have hc' := hc.comp (TauCeti.WithMetric.homeomorph (formMetric (D (i n)))).continuous
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hc : Continuous (fun y : (D (i n)).M => (D (i n)).w δ y) := by
      unfold G2Datum.w
      refine Continuous.rpow_const ?_ (fun y => Or.inl (div_pos ((D (i n)).ρ_pos y) hLb).ne')
      unfold G2Datum.ρ
      exact (((D (i n)).r_cont.max continuous_const).min continuous_const).div_const _
    have hc' := hc.comp (TauCeti.WithMetric.homeomorph (formMetric (D (i n)))).continuous
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Mean value of `u_n`** (assembly, as `flat_kernel_projection'`). -/
theorem pair_mean_assembly (H : L2Hyps D α δ) {i : ℕ → ℕ}
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} {uf : E7 → Alt 0}
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (hcap : ∀ n, (S.m n).cap.isSome) (u₀ : ℝ) (hu : ∀ p ∉ L, (uf p) ![] = u₀) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (D (i (φs n))).intU (P.u (φs n)))
      atTop (𝓝 u₀) := by
  obtain ⟨Cs, hs⟩ := flat_kernel_small H
  have hw0 : ∀ n (z : TauCeti.WithMetric (formMetric (D (i (φs n))))),
      0 ≤ (D (i (φs n))).w δ z.ofWithMetric := fun n z =>
    Real.rpow_nonneg (div_nonneg ((D (i (φs n))).ρ_pos _).le
      ((D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)).le) _
  have key := integral_tendsto_of_split
    (X := fun n => TauCeti.WithMetric (formMetric (D (i (φs n)))))
    (fun n => normVol (D (i (φs n)))) (fun n => normVol_isProbability _)
    (fun n z => (D (i (φs n))).ρ z.ofWithMetric) (fun n z => (D (i (φs n))).w δ z.ofWithMetric)
    (fun n z => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * P.u (φs n) z.ofWithMetric)
    (fun n => (D (i (φs n))).Lb) u₀ (max 1 Cs) (2 + δ)
    (by linarith [H.hδ]) (fun n => rho_measurable _) hw0
    (fun n => (pair_mean_dominated H P (φs n)).2.2)
    (fun n => (pair_mean_dominated H P (φs n)).2.1)
    (fun σ hσ ε hε => pair_mean_uniform H S P hφs hU hdist hcap u₀ hu σ hσ ε hε)
    (fun n z => ((pair_mean_dominated H P (φs n)).1 z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 n z)))
    (fun σ hσ n => by
      obtain ⟨h1, h2⟩ := hs σ hσ (i (φs n))
      have hp : 0 ≤ σ ^ (2 + δ) := Real.rpow_nonneg hσ.1.le _
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp),
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩)
  refine key.congr (fun n => ?_)
  rw [integral_const_mul]
  rfl

end Existence
end EinsteinSmallDiameter
