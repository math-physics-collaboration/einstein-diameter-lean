import EinsteinSmallDiameter.Existence.SpacesLeavesAux3
import EinsteinSmallDiameter.Existence.SpacesWeak
import EinsteinSmallDiameter.Existence.SpacesWeighted

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem slv_tendsto_zero_alt {k : ℕ} (g : ℕ → Alt k) (e : ℕ → ℝ≥0∞)
    (he0 : Tendsto e atTop (𝓝 0)) (hg : ∀ n, ‖g n‖ₑ ≤ e n) : Tendsto g atTop (𝓝 0) := by
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun n => bot_le) hg

theorem slv_tendsto_zero_clm {k : ℕ} (g : ℕ → (E7 →L[ℝ] Alt k)) (e : ℕ → ℝ≥0∞)
    (he0 : Tendsto e atTop (𝓝 0)) (hg : ∀ n, ‖g n‖ₑ ≤ e n) : Tendsto g atTop (𝓝 0) := by
  have h : Tendsto (fun n => ‖g n‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun n => bot_le) hg
  exact (tendsto_zero_iff_eNorm_tendsto_zero (E := E7 →L[ℝ] Alt k)).2 h

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- Convergence in `C^{1,α}_δ` gives convergence of the 1-jet at `0` of the chart readings. -/
theorem slv_jet_tendsto (hc₀ : 0 < c₀) {k : ℕ} (δ m : ℝ)
    (w : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (w n))
    (ht : Tendsto (fun n => A.weightedNorm 1 δ m (w n)) atTop (𝓝 0)) (x : D.M) :
    Tendsto (fun n => (chartReading (A.chart x) (w n) 0,
      fderiv ℝ (chartReading (A.chart x) (w n)) 0)) atTop (𝓝 (0, 0)) := by
  have hρk : 0 < D.ρ x ^ k := pow_pos (D.ρ_pos x) k
  have h0 := weight_pos δ m x
  have htop := weight_ne_top δ m x
  set e : ℕ → ℝ≥0∞ := fun n => holderENormOn 1 α (ball 0 c₀) (A.scaledReading (w n) x) with he
  have hle : ∀ n, e n ≤ (weight D δ m x)⁻¹ * A.weightedNorm 1 δ m (w n) := by
    intro n
    have h : weight D δ m x * e n ≤ A.weightedNorm 1 δ m (w n) := by
      rw [weightedNorm_eq]
      exact le_iSup (fun x => weight D δ m x *
        holderENormOn 1 α (ball 0 c₀) (A.scaledReading (w n) x)) x
    calc e n = (weight D δ m x)⁻¹ * (weight D δ m x * e n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0.ne' htop, one_mul]
      _ ≤ _ := by gcongr
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (weight D δ m x)⁻¹ * A.weightedNorm 1 δ m (w n)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.inv_ne_top.2 h0.ne'))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le) hle
  have hf0 : ∀ n, ‖A.scaledReading (w n) x 0‖ₑ ≤ e n := fun n =>
    A.enorm_scaledReading_zero_le hc₀ 1 (w n) x 0 (mem_ball_self hc₀)
  have hf1 : ∀ n, ‖fderiv ℝ (A.scaledReading (w n) x) 0‖ₑ ≤ e n := by
    intro n
    have h1 : ‖iteratedFDeriv ℝ 1 (A.scaledReading (w n) x) 0‖ₑ ≤ e n := by
      simp only [he]
      unfold holderENormOn
      refine le_trans ?_ le_self_add
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ⨆ q ∈ ball (0 : E7) c₀,
        ‖iteratedFDeriv ℝ i (A.scaledReading (w n) x) q‖ₑ) (fun _ _ => bot_le)
        (Finset.mem_range.2 (by norm_num : 1 < 1 + 1)))
      exact le_iSup₂ (f := fun q (_ : q ∈ ball (0 : E7) c₀) =>
        ‖iteratedFDeriv ℝ 1 (A.scaledReading (w n) x) q‖ₑ) 0 (mem_ball_self hc₀)
    have h2 : ‖fderiv ℝ (A.scaledReading (w n) x) 0‖ₑ =
        ‖iteratedFDeriv ℝ 1 (A.scaledReading (w n) x) 0‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
    rw [h2]; exact h1
  have r0 : ∀ n, chartReading (A.chart x) (w n) 0 = D.ρ x ^ k • A.scaledReading (w n) x 0 := by
    intro n; rw [A.chartReading_eq_smul, Pi.smul_apply]
  have r1 : ∀ n, fderiv ℝ (chartReading (A.chart x) (w n)) 0 =
      D.ρ x ^ k • fderiv ℝ (A.scaledReading (w n) x) 0 := by
    intro n
    rw [A.chartReading_eq_smul]
    exact fderiv_const_smul
      (((A.contDiff_scaledReading (w n) (hw n) x).differentiable one_ne_zero) 0) _
  have t0 : Tendsto (fun n => A.scaledReading (w n) x 0) atTop (𝓝 0) :=
    slv_tendsto_zero_alt _ e he0 hf0
  have t1 : Tendsto (fun n => fderiv ℝ (A.scaledReading (w n) x) 0) atTop (𝓝 0) :=
    slv_tendsto_zero_clm _ e he0 hf1
  have h0' : Tendsto (fun n => D.ρ x ^ k • A.scaledReading (w n) x 0) atTop (𝓝 0) := by
    have := t0.const_smul (D.ρ x ^ k)
    rwa [smul_zero] at this
  have h1' : Tendsto (fun n => D.ρ x ^ k • fderiv ℝ (A.scaledReading (w n) x) 0) atTop
      (𝓝 0) := by
    have := t1.const_smul (D.ρ x ^ k)
    convert this using 2
    ext v; simp
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact h0'.congr (fun n => (r0 n).symm)
  · exact h1'.congr (fun n => (r1 n).symm)


theorem slv_gaugeAlg_continuous (w : Alt 3) (Z : E7) (d : Alt 4) :
    Continuous fun p : Alt 5 × Alt 3 => slvGaugeAlg w Z p.1 d p.2 :=
  LinearMap.continuous_of_finiteDimensional
    (⟨⟨fun p : Alt 5 × Alt 3 => slvGaugeAlg w Z p.1 d p.2,
      fun a b => slvGaugeAlg_add w Z a.1 b.1 d a.2 b.2⟩,
      fun t a => slvGaugeAlg_smul w Z t a.1 d a.2⟩ : (Alt 5 × Alt 3) →ₗ[ℝ] ℝ)

theorem slv_cod1_continuous (w : Alt 3) : Continuous fun c : Alt 7 => slvCod1 w c :=
  LinearMap.continuous_of_finiteDimensional
    (⟨⟨fun c : Alt 7 => slvCod1 w c, fun a b => slvCod1_add w a b⟩,
      fun t a => slvCod1_smul w t a⟩ : Alt 7 →ₗ[ℝ] ℝ)

theorem slv_reading_zero (hc₀ : 0 < c₀) (x : D.M) :
    ∃ B : E7 ≃L[ℝ] E7, ∀ {k : ℕ} (β : TauCeti.RoughForm 𝓘₇ D.M ℝ k), atPoint (k := k) β x =
      pullAlt (B.symm : E7 →L[ℝ] E7) (chartReading (A.chart x) β 0) := by
  obtain ⟨B', hB⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
  let B : E7 ≃L[ℝ] E7 := B'
  refine ⟨B, fun {k} β => ?_⟩
  have e : chartReading (A.chart x) β 0 = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := k) β x) := by
    unfold chartReading
    rw [A.chart_zero x, ← hB]; rfl
  rw [e, pullAlt_symm_pullAlt]

theorem slv_gauge_jet (hc₀ : 0 < c₀) (x : D.M) (Z : E7) :
    ∃ Ξ : Alt 3 × (E7 →L[ℝ] Alt 3) → ℝ, Continuous Ξ ∧
      ∀ β : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 β →
        gaugeFun D.φ (fun y => opTφ (D.φ y) (β y)) x Z =
          Ξ (chartReading (A.chart x) β 0, fderiv ℝ (chartReading (A.chart x) β) 0) := by
  obtain ⟨Λ, hΛc, hΛ⟩ : ∃ Λ : Alt 3 × (E7 →L[ℝ] Alt 3) → Alt 5, Continuous Λ ∧
      ∀ β : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 β →
        atPoint (k := 5) (TauCeti.mextDeriv
          (ofPt fun y => starφ (atPoint (k := 3) D.φ y) three_add_four
            (opTφ (atPoint (k := 3) D.φ y) (atPoint (k := 3) β y)))) x =
        Λ (chartReading (A.chart x) β 0, fderiv ℝ (chartReading (A.chart x) β) 0) :=
    slv_jet D (fun w β => starφ w three_add_four (opTφ w β))
      slv_contDiffOn_starOpT slv_nat_starOpT (A.chart x) (A.smooth x) hc₀
      (A.isInvertible x) x (A.chart_zero x)
  obtain ⟨B, hB⟩ := A.slv_reading_zero hc₀ x
  refine ⟨fun J => slvGaugeAlg (atPoint (k := 3) D.φ x) Z (Λ J)
    (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
    (pullAlt (B.symm : E7 →L[ℝ] E7) J.1), ?_, ?_⟩
  · have hp : Continuous fun J : Alt 3 × (E7 →L[ℝ] Alt 3) =>
        pullAlt (B.symm : E7 →L[ℝ] E7) J.1 :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (B.symm : E7 →L[ℝ] E7)).continuous.comp continuous_fst
    have hg : Continuous fun J : Alt 3 × (E7 →L[ℝ] Alt 3) =>
        ((Λ J, pullAlt (B.symm : E7 →L[ℝ] E7) J.1) : Alt 5 × Alt 3) := hΛc.prodMk hp
    have hf := slv_gaugeAlg_continuous (atPoint (k := 3) D.φ x) Z
      (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
    have hc := hf.comp hg
    exact hc
  · intro β hβ
    have h1 := hΛ β hβ
    rw [slv_gaugeFun_eq]
    show slvGaugeAlg (atPoint (k := 3) D.φ x) Z
      (atPoint (k := 4 + 1) (TauCeti.mextDeriv
        (ofPt fun y => starφ (atPoint (k := 3) D.φ y) three_add_four
          (opTφ (atPoint (k := 3) D.φ y) (atPoint (k := 3) β y)))) x)
      (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (atPoint (k := 3) β x) = _
    rw [h1, hB β]

theorem slv_cod_jet (hc₀ : 0 < c₀) (x : D.M) :
    ∃ Ξ : Alt 1 × (E7 →L[ℝ] Alt 1) → ℝ, Continuous Ξ ∧
      ∀ β : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, TauCeti.IsSmoothForm 𝓘₇ 1 β →
        codiff1 D.φ β x =
          Ξ (chartReading (A.chart x) β 0, fderiv ℝ (chartReading (A.chart x) β) 0) := by
  obtain ⟨Λ, hΛc, hΛ⟩ : ∃ Λ : Alt 1 × (E7 →L[ℝ] Alt 1) → Alt 7, Continuous Λ ∧
      ∀ β : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, TauCeti.IsSmoothForm 𝓘₇ 1 β →
        atPoint (k := 7) (TauCeti.mextDeriv
          (ofPt fun y => starφ (atPoint (k := 3) D.φ y) one_add_six (atPoint (k := 1) β y))) x =
        Λ (chartReading (A.chart x) β 0, fderiv ℝ (chartReading (A.chart x) β) 0) :=
    slv_jet D (fun w β => starφ w one_add_six β)
      (slv_contDiffOn_starφ one_add_six) (slv_nat_starφ one_add_six) (A.chart x) (A.smooth x) hc₀
      (A.isInvertible x) x (A.chart_zero x)
  refine ⟨fun J => slvCod1 (atPoint (k := 3) D.φ x) (Λ J),
    (slv_cod1_continuous _).comp hΛc, ?_⟩
  intro β hβ
  have h1 := hΛ β hβ
  show slvCod1 (atPoint (k := 3) D.φ x)
      (atPoint (k := 6 + 1) (TauCeti.mextDeriv (slvStar1 D.φ β)) x) = _
  exact congrArg (slvCod1 (atPoint (k := 3) D.φ x)) h1

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
