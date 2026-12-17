import EinsteinSmallDiameter.Existence.BlowupKernel

/-!
# Assembly of `flat_kernel_projection`

`flat_kernel_projection'` (same statement as `flat_kernel_projection` in `BlowupFlat.lean`) is derived
from the lemmas of `BlowupKernel.lean` and two small lemmas here: `rho_measurable`,
`flat_kernel_small`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma (measurability of `ρ` on the metric copy).** Proof: `ρ = min (max r g_s) L_b` is continuous
(`r_cont`), `ofWithMetric` is continuous (a homeomorphism for the Tau Ceti `WithMetric` copy), and the
measurable space of `WithMetric` is Borel (`Continuous.measurable`). -/
theorem rho_measurable (D : G2Datum) :
    Measurable (fun z : TauCeti.WithMetric (formMetric D) => D.ρ z.ofWithMetric) := by
  have : Continuous (fun z : TauCeti.WithMetric (formMetric D) => D.ρ z.ofWithMetric) := by
    unfold G2Datum.ρ
    exact (((D.r_cont.max continuous_const).min continuous_const).comp
      (TauCeti.WithMetric.homeomorph (formMetric D)).continuous)
  exact this.measurable

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma (smallness near the cores).** There is `C` with, for every member `j` and `σ ∈ (0,1]`:
`∫_{ρ < σL_b} w_δ dμ ≤ C σ^{2+δ}` and `μ{ρ < σL_b} ≤ C σ^{2+δ}` (`μ = normVol`). Proof:
`lintegral_rpow_small` with `normVol_isProbability`, `rho_measurable` and `H.kernel.C₁` (third clause)
for the first; for the second `{ρ < σL_b} ⊆ {ρ ≤ σL_b}`, `μ ≤ C₁σ²` and `σ² ≤ σ^{2+δ}` (`σ ≤ 1`, `δ < 0`,
`Real.rpow_le_rpow_of_exponent_ge`). -/
theorem flat_kernel_small (H : L2Hyps D α δ) :
    ∃ C : ℝ, ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ j : ℕ,
      ∫ z in {z : TauCeti.WithMetric (formMetric (D j)) | (D j).ρ z.ofWithMetric < σ * (D j).Lb},
          (D j).w δ z.ofWithMetric ∂normVol (D j) ≤ C * σ ^ (2 + δ) ∧
        (normVol (D j) {z | (D j).ρ z.ofWithMetric < σ * (D j).Lb}).toReal ≤ C * σ ^ (2 + δ) := by
  obtain ⟨C₁, hC₁, -, hmeas, -⟩ := H.kernel.C₁
  have hd2 : 0 < 2 + δ := by linarith [H.hδ]
  refine ⟨C₁ * (1 + |δ| / (2 + δ)), fun σ hσ j => ?_⟩
  have := normVol_isProbability (D j)
  have hLb : 0 < (D j).Lb :=
    (D j).gs_pos.trans ((D j).gs_lt.trans (D j).LT_lt)
  have hq : 0 ≤ |δ| / (2 + δ) := by positivity
  constructor
  · exact lintegral_rpow_small (normVol (D j)) (rho_measurable (D j)) hLb
      (fun z => (D j).ρ_pos _) (fun z => (D j).ρ_le_Lb _) (by linarith [H.hδ]) H.hδ0 hσ
      (fun s hs => hmeas j s hs)
  · have h1 : (normVol (D j) {z | (D j).ρ z.ofWithMetric < σ * (D j).Lb}).toReal ≤ C₁ * σ ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by have := hσ.1; positivity)
        ((measure_mono (show {z : TauCeti.WithMetric (formMetric (D j)) |
            (D j).ρ z.ofWithMetric < σ * (D j).Lb} ⊆ {z | (D j).ρ z.ofWithMetric ≤ σ * (D j).Lb} from
          fun z hz => by
              simp only [mem_setOf_eq] at hz ⊢; exact hz.le)).trans (hmeas j σ hσ))
    have h2 : σ ^ (2 : ℝ) ≤ σ ^ (2 + δ) :=
      Real.rpow_le_rpow_of_exponent_ge hσ.1 hσ.2 (by linarith [H.hδ0])
    rw [Real.rpow_two] at h2
    have hp : 0 ≤ σ ^ (2 + δ) := Real.rpow_nonneg hσ.1.le _
    calc _ ≤ C₁ * σ ^ 2 := h1
      _ ≤ C₁ * σ ^ (2 + δ) := mul_le_mul_of_nonneg_left h2 hC₁
      _ ≤ _ := by nlinarith [mul_nonneg hC₁ hq, mul_nonneg (mul_nonneg hC₁ hq) hp]

/-- **`flat_kernel_projection`, proved from the lemmas.** -/
theorem flat_kernel_projection' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (hcap : ∀ n, (S.m n).cap.isSome) (c : Alt 3) (hc : ∀ p ∈ Lᶜ, atPoint u p = c) (a : Fin 7) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ *
      ((D (i (φs n))).PiK (H.κ (i (φs n))) (F.η (φs n))) a) atTop
      (𝓝 (inner3φ stdPhi c (H.kb a))) := by
  obtain ⟨Cd, hd⟩ := flat_kernel_dominated H (F.comp φs hφs) a
  obtain ⟨Cs, hs⟩ := flat_kernel_small H
  have hw0 : ∀ n (z : TauCeti.WithMetric (formMetric (D (i (φs n))))),
      0 ≤ (D (i (φs n))).w δ z.ofWithMetric := fun n z =>
    Real.rpow_nonneg (div_nonneg ((D (i (φs n))).ρ_pos _).le
      ((D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)).le) _
  have key := integral_tendsto_of_split
    (X := fun n => TauCeti.WithMetric (formMetric (D (i (φs n)))))
    (fun n => normVol (D (i (φs n)))) (fun n => normVol_isProbability _)
    (fun n z => (D (i (φs n))).ρ z.ofWithMetric) (fun n z => (D (i (φs n))).w δ z.ofWithMetric)
    (fun n z => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * inner3φ ((D (i (φs n))).φ z.ofWithMetric)
      (F.η (φs n) z.ofWithMetric) (H.κ (i (φs n)) a z.ofWithMetric))
    (fun n => (D (i (φs n))).Lb) (inner3φ stdPhi c (H.kb a)) (max Cd Cs) (2 + δ)
    (by linarith [H.hδ]) (fun n => rho_measurable _) hw0 (fun n => (hd n).2.2) (fun n => (hd n).2.1)
    (flat_kernel_uniform H hi S F hφs hL hconv hdist hcap c hc a)
    (fun n z => ((hd n).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 n z)))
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
