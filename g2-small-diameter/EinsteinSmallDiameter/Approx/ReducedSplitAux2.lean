import EinsteinSmallDiameter.Approx.ReducedSplitAux
import EinsteinSmallDiameter.Approx.KernelPartsAux
import EinsteinSmallDiameter.Approx.AtlasParts

/-!
# Proofs for `ReducedSplit.lean` lemmas; no import of `ReducedSplit` (cycle)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil
variable {Is : ℕ → ConstructionInput}

theorem kd_core_aux (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∀ k a (x : (Sf.datum hI k).M), (Sf.datum hI k).r x < 2 * (Is (k + Sf.N₀)).P.R →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤ 0 := by
  intro k a x hx
  have hz : ∀ᶠ y in 𝓝 x, κ k a y = (0 : TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) y := by
    filter_upwards [(Sf.datum hI k).r_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact kappa_vanish hI Sf κ hκ k a y hy.le
  have h := TauCeti.mextDeriv_congr_of_eventuallyEq hz
  rw [TauCeti.mextDeriv_zero] at h
  have h2 : atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x = 0 := by
    unfold atPoint; rw [h]; rfl
  rw [h2]
  unfold formNorm pullAlt
  have : ((0 : Alt 4).compContinuousLinearMap
      (((frame ((Sf.datum hI k).φ x)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) = 0 := by
    ext v; simp
  rw [this]; simp

theorem reduced_integral_of_vol_aux (hI : FamilyScales Is) (Sf : SolFamily Is)
    (hvol : ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∃ ε₃ : ℕ → ℝ, Tendsto ε₃ atTop (𝓝 0) ∧ ∀ k,
      ∫⁻ z, ENNReal.ofReal ((redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric +
            |(Sf.datum hI k).τ₀| * (if (Sf.datum hI k).ρ z.ofWithMetric ≤ (Sf.datum hI k).LT / 4 then 1 else 0)) *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (ε₃ k * |(Sf.datum hI k).τ₀|) := by
  obtain ⟨ε₁, hε₁, hint₁⟩ := reduced_integral_of_vol' hI Sf hvol
  obtain ⟨C₁, hC₁⟩ := hvol
  obtain ⟨N₁, hrel⟩ := famV_rel hI
  have ht0 : Tendsto (fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2) atTop (𝓝 0) :=
    famV_tendsto hI Sf.N₀
  set t : ℕ → ℝ := fun k => (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 with ht
  have hC0 : 0 ≤ C₁ := by
    have h := hC₁ 0 1 ⟨one_pos, le_rfl⟩
    have hu : {z : TauCeti.WithMetric (Assembly.formMetric (Sf.datum hI 0)) |
        (Sf.datum hI 0).ρ z.ofWithMetric ≤ 1 * (Sf.datum hI 0).Lb} = Set.univ := by
      ext z; simp [(Sf.datum hI 0).ρ_le_Lb]
    have : IsProbabilityMeasure (Models.normVol (Sf.datum hI 0)) := Existence.normVol_isProbability _
    rw [hu, measure_univ, ENNReal.one_le_ofReal] at h
    linarith
  have hts : Tendsto (fun k => (t k / 4) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k => t k / 4) atTop (𝓝 0) := by simpa using ht0.div_const 4
    have := (Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp h4
    rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] at this
    exact this
  refine ⟨fun k => |ε₁ k| + (t k / 4) ^ (2 / 3 : ℝ) * (1 + C₁), ?_, fun k => ?_⟩
  · simpa using hε₁.abs.add (hts.mul_const (1 + C₁))
  · set D := Sf.datum hI k with hD
    have : IsProbabilityMeasure (Models.normVol D) := Existence.normVol_isProbability D
    have hg : 0 < D.gs := D.gs_pos
    have hLb : 0 < D.Lb := hg.trans (D.gs_lt.trans D.LT_lt)
    have hLT : 0 < D.LT := hg.trans D.gs_lt
    have hmeasρ := Existence.rho_measurable D
    have hrk := hrel (k + Sf.N₀)
    have e2 : D.LT / D.Lb = t k := hrk.2.2.2.2.1
    have hτ0 : 0 ≤ |D.τ₀| := abs_nonneg _
    have key := ReducedSplitAux.red_early_abs (Models.normVol D) hmeasρ (L := D.Lb) (C₁ := C₁)
      (τ := |D.τ₀|) (θ := D.LT / 4) hLb (by positivity) hτ0 (fun z => D.ρ_pos _)
      (fun z => D.ρ_le_Lb _) (fun s hs => hC₁ k s hs)
    have hθ : D.LT / 4 / D.Lb = t k / 4 := by rw [← e2]; field_simp
    rw [hθ] at key
    have hpw : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ) := (hmeasρ.div_const _).pow_const _
    have hind : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        (if D.ρ z.ofWithMetric ≤ D.LT / 4 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le hmeasρ measurable_const) measurable_const measurable_const
    have hm : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        |D.τ₀| * (if D.ρ z.ofWithMetric ≤ D.LT / 4 then (1 : ℝ) else 0) *
          (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ) :=
      (measurable_const.mul hind).mul hpw
    have hmeas2 : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
        ENNReal.ofReal (|D.τ₀| * (if D.ρ z.ofWithMetric ≤ D.LT / 4 then (1 : ℝ) else 0) *
          (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ)) := hm.ennreal_ofReal
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal (redBound' D (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          D.w δ₀ z.ofWithMetric) +
        ENNReal.ofReal (|D.τ₀| * (if D.ρ z.ofWithMetric ≤ D.LT / 4 then 1 else 0) *
          (D.ρ z.ofWithMetric / D.Lb) ^ (-1 / 3 : ℝ))) ∂Models.normVol D := by
          refine lintegral_mono fun z => ?_
          refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
          congr 1
          unfold G2Datum.w δ₀
          ring
      _ = _ := lintegral_add_right _ hmeas2
      _ ≤ ENNReal.ofReal (ε₁ k * |D.τ₀|) + ENNReal.ofReal
          (|D.τ₀| * (t k / 4) ^ (2 / 3 : ℝ) * (1 + C₁ * |(-1 : ℝ)| / (2 + (-1 : ℝ)))) :=
          add_le_add (hint₁ k) key
      _ ≤ _ := by
          have ha : 0 ≤ |ε₁ k| * |D.τ₀| := by positivity
          have hb : 0 ≤ (t k / 4) ^ (2 / 3 : ℝ) * (1 + C₁) * |D.τ₀| :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (by have := hrk.2.1.le; positivity) _) (by linarith)) hτ0
          calc _ ≤ ENNReal.ofReal (|ε₁ k| * |D.τ₀|) +
                  ENNReal.ofReal ((t k / 4) ^ (2 / 3 : ℝ) * (1 + C₁) * |D.τ₀|) := by
                refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
                · exact mul_le_mul_of_nonneg_right (le_abs_self _) hτ0
                · have e1 : (1 + C₁ * |(-1 : ℝ)| / (2 + (-1 : ℝ))) = 1 + C₁ := by norm_num
                  rw [e1]; apply le_of_eq; ring
            _ = _ := by
                rw [← ENNReal.ofReal_add ha hb]; congr 1; ring
end Approx
end EinsteinSmallDiameter
