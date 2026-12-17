import EinsteinSmallDiameter.Existence.PackageSplit2Aux2
import EinsteinSmallDiameter.Existence.GenericLayerCake
import EinsteinSmallDiameter.Existence.BlowupKernelAsm

/-!
# Helpers of `PackageSplit2.lean`: the uniform weighted volume `∫ w_δ dμ ≤ K_w`, and `π_K`

`hq_wint`: `∫ w_δ d normVol ≤ K_w` uniformly in `i` (layer cake from `H.kernel.C₁`).
`hq_piK_w`: if `|f|_φ ≤ B w_δ` pointwise then `|π_K(f)_a| ≤ |τ₀|⁻¹ 35 C_κ B K_w`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hq_wint (H : L2Hyps D α δ) : ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ i,
    ∫⁻ z, ENNReal.ofReal ((D i).w δ z.ofWithMetric) ∂normVol (D i) ≤ ENNReal.ofReal Kw := by
  obtain ⟨C₁, hC₁0, -, hvol, -⟩ := H.kernel.C₁
  have h2 : 0 < 2 + δ := by linarith [H.hδ]
  refine ⟨1 + C₁ * |δ| / (2 + δ), by positivity, fun i => ?_⟩
  haveI := normVol_isProbability (D i)
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  exact lintegral_rpow_le_of_meas_le (normVol (D i)) (rho_measurable (D i)) hLb
    (fun z => (D i).ρ_pos _) (fun z => (D i).ρ_le_Lb _) (δ := δ) (C₁ := C₁)
    (by linarith [H.hδ]) H.hδ0 (fun s hs => hvol i s hs)

theorem hq_piK_w (G : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ G.M ℝ 3)
    (f : TauCeti.RoughForm 𝓘₇ G.M ℝ 4) (a : Fin 7) (δ Ck B Kw : ℝ) (hCk : 0 ≤ Ck) (hB : 0 ≤ B) (hKw0 : 0 ≤ Kw)
    (hκ : ∀ x, formNorm (G.φ x) (κ a x) ≤ Ck) (hf : ∀ x, formNorm (G.φ x) (f x) ≤ B * G.w δ x)
    (hKw : ∫⁻ z, ENNReal.ofReal (G.w δ z.ofWithMetric) ∂normVol G ≤ ENNReal.ofReal Kw) :
    |(G.piK4 κ f) a| ≤ |G.τ₀|⁻¹ * (35 * (Ck * (B * Kw))) := by
  have hLb : 0 < G.Lb := G.gs_pos.trans (G.gs_lt.trans G.LT_lt)
  have hw0 : ∀ x, 0 ≤ G.w δ x := fun x => Real.rpow_nonneg (div_pos (G.ρ_pos x) hLb).le _
  have hb : ∀ z : TauCeti.WithMetric (formMetric G), ‖topRatio (G.φ z.ofWithMetric)
      (ContinuousAlternatingMap.wedge (atPoint (κ a) z.ofWithMetric)
        (atPoint (k := 4) f z.ofWithMetric))‖ ≤ 35 * (Ck * B) * G.w δ z.ofWithMetric := by
    intro z
    rw [Real.norm_eq_abs]
    refine (sia_topRatio_wedge_le (G.positive z.ofWithMetric) _ _).trans ?_
    have h1 : formNorm (G.φ z.ofWithMetric) (atPoint (κ a) z.ofWithMetric) ≤ Ck := hκ _
    have h2 : formNorm (G.φ z.ofWithMetric) (atPoint (k := 4) f z.ofWithMetric) ≤ B * G.w δ z.ofWithMetric := hf _
    have h3 : 0 ≤ formNorm (G.φ z.ofWithMetric) (atPoint (κ a) z.ofWithMetric) := norm_nonneg _
    have h4 : 0 ≤ formNorm (G.φ z.ofWithMetric) (atPoint (k := 4) f z.ofWithMetric) := norm_nonneg _
    have h5 := mul_le_mul h1 h2 h4 hCk
    nlinarith [h5]
  have hI : ‖∫ z, topRatio (G.φ z.ofWithMetric)
      (ContinuousAlternatingMap.wedge (atPoint (κ a) z.ofWithMetric)
        (atPoint (k := 4) f z.ofWithMetric)) ∂normVol G‖ ≤ 35 * (Ck * B) * Kw := by
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have h1 : ∫⁻ z, ENNReal.ofReal ‖topRatio (G.φ z.ofWithMetric)
        (ContinuousAlternatingMap.wedge (atPoint (κ a) z.ofWithMetric)
          (atPoint (k := 4) f z.ofWithMetric))‖ ∂normVol G ≤
        ENNReal.ofReal (35 * (Ck * B)) * ENNReal.ofReal Kw := by
      calc _ ≤ ∫⁻ z, ENNReal.ofReal (35 * (Ck * B)) * ENNReal.ofReal (G.w δ z.ofWithMetric) ∂normVol G := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hb z)
        _ = ENNReal.ofReal (35 * (Ck * B)) * ∫⁻ z, ENNReal.ofReal (G.w δ z.ofWithMetric) ∂normVol G :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  have hτ : 0 ≤ |G.τ₀|⁻¹ := by positivity
  unfold G2Datum.piK4
  simp only [abs_mul, abs_inv, abs_abs]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  rw [← Real.norm_eq_abs]
  refine hI.trans (le_of_eq (by ring))

end Existence
end EinsteinSmallDiameter
