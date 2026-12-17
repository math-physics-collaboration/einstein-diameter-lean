import EinsteinSmallDiameter.Approx.ReducedParts

/-!
# Decomposition of `kernel_dkappa` (the approximate-kernel lemma, (d))

`kernel_dkappa` (in `KernelParts.lean`) quantifies its constant over arbitrary `Is` with `FamilyScales Is`; the constant of the
pointwise bound for `dκ_a` depends on the Atiyah–Hitchin package (`C_d`, frames, `|F−F₀|`), so as for `diam_core` the
package must be fixed (`Yc`, `hY`). Here: `kernel_dkappa_of_pointwise` (integration step), the lemma `kernel_dkappa_pt'`
(pointwise bound) and `kernel_dkappa'` (from the two and `kernel_volume`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- **`kernel_dkappa` from the pointwise bound and the volume bound**. If `|dκ_a| ≤ C'(rb' + |τ₀|)` pointwise
(`rb'` of `redBound'`: `|dκ_a| ≤ C(g_s/ρ² + m̃)` off the cores, `C/g_s` on `{ρ ≤ 4R}`) and `μ{ρ ≤ σL_b} ≤ Cσ²`, then
`∫|dκ_a| w_δ dμ ≤ C|τ₀|` (uses `reduced_integral_of_vol'` and the layer cake for `∫ w_δ dμ`). -/
theorem kernel_dkappa_of_pointwise (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3)
    (hvol : ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2))
    (hpt : ∃ C' : ℝ, ∀ k a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C' * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|)) :
    ∃ C : ℝ, ∀ k a, ∫⁻ z, ENNReal.ofReal (formNorm ((Sf.datum hI k).φ z.ofWithMetric)
        (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) z.ofWithMetric) *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (C * |(Sf.datum hI k).τ₀|) := by
  obtain ⟨ε₃, hε, hint⟩ := reduced_integral_of_vol' hI Sf hvol
  obtain ⟨C₁, hC₁⟩ := hvol
  obtain ⟨B, hB⟩ := hε.bddAbove_range
  obtain ⟨C', hC'⟩ := hpt
  set K : ℝ := 1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ)) with hK
  refine ⟨max C' 0 * (max B 0 + K), fun k a => ?_⟩
  set D := Sf.datum hI k with hD
  have : IsProbabilityMeasure (Models.normVol D) := Existence.normVol_isProbability D
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hmeasρ := Existence.rho_measurable D
  have hτ0 : 0 ≤ |D.τ₀| := abs_nonneg _
  have hK0 : 0 ≤ K := by
    have h := hC₁ k 1 ⟨one_pos, le_rfl⟩
    have hu : {z : TauCeti.WithMetric (Assembly.formMetric D) |
        D.ρ z.ofWithMetric ≤ 1 * D.Lb} = Set.univ := by
      ext z; simp [D.ρ_le_Lb]
    rw [hu, measure_univ, ENNReal.one_le_ofReal] at h
    rw [hK]; norm_num [abs_of_neg]
    norm_num at h
    linarith
  have hmw : Measurable fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
      ENNReal.ofReal (|D.τ₀| * D.w δ₀ z.ofWithMetric) := by
    unfold G2Datum.w δ₀
    exact (((hmeasρ.div_const _).pow_const _).const_mul _).ennreal_ofReal
  have hw1 := Existence.lintegral_rpow_le_of_meas_le (Models.normVol D) hmeasρ hLb
    (fun z => D.ρ_pos _) (fun z => D.ρ_le_Lb _) (δ := -1 / 3) (C₁ := C₁)
    (by norm_num) (by norm_num) (fun s hs => hC₁ k s hs)
  have hC'' : 0 ≤ max C' 0 := le_max_right _ _
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (max C' 0) * (ENNReal.ofReal (redBound' D (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          D.w δ₀ z.ofWithMetric) + ENNReal.ofReal (|D.τ₀| * D.w δ₀ z.ofWithMetric))
          ∂Models.normVol D := by
        refine lintegral_mono fun z => ?_
        have hw0 : 0 ≤ D.w δ₀ z.ofWithMetric := Real.rpow_nonneg
          (div_nonneg (D.ρ_pos _).le hLb.le) _
        have hrb := redBound'_nonneg D (Is (k + Sf.N₀)).P.R z.ofWithMetric
        rw [← ENNReal.ofReal_add (mul_nonneg hrb hw0) (mul_nonneg hτ0 hw0),
          ← ENNReal.ofReal_mul hC'']
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right
          ((hC' k a z.ofWithMetric).trans (mul_le_mul_of_nonneg_right (le_max_left C' (0 : ℝ))
            (add_nonneg hrb hτ0))) hw0
        nlinarith [this]
    _ = ENNReal.ofReal (max C' 0) * (∫⁻ z, ENNReal.ofReal (redBound' D (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          D.w δ₀ z.ofWithMetric) ∂Models.normVol D +
        ∫⁻ z, ENNReal.ofReal (|D.τ₀| * D.w δ₀ z.ofWithMetric) ∂Models.normVol D) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hmw]
    _ ≤ ENNReal.ofReal (max C' 0) * (ENNReal.ofReal (ε₃ k * |D.τ₀|) + ENNReal.ofReal (|D.τ₀| * K)) := by
        gcongr
        · exact hint k
        · rw [show (fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
              ENNReal.ofReal (|D.τ₀| * D.w δ₀ z.ofWithMetric)) = fun z =>
              ENNReal.ofReal |D.τ₀| * ENNReal.ofReal (D.w δ₀ z.ofWithMetric) from
              funext fun z => ENNReal.ofReal_mul hτ0,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hτ0]
          gcongr; exact hw1
    _ ≤ _ := by
        have hε : ε₃ k ≤ max B 0 := (hB ⟨k, rfl⟩).trans (le_max_left _ _)
        have hB0 : 0 ≤ max B 0 := le_max_right _ _
        calc _ ≤ ENNReal.ofReal (max C' 0) * (ENNReal.ofReal (max B 0 * |D.τ₀|) +
              ENNReal.ofReal (|D.τ₀| * K)) := by
              gcongr
          _ = _ := by
              rw [← ENNReal.ofReal_add (mul_nonneg hB0 hτ0) (mul_nonneg hτ0 hK0),
                ← ENNReal.ofReal_mul hC'']
              congr 1; ring

end Approx
end EinsteinSmallDiameter
