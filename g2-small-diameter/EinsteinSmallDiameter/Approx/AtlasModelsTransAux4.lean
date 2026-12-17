import EinsteinSmallDiameter.Approx.AtlasModelsTransAux3

/-!
# Transition from a non-raw model chart to a raw chart: assembly

`transition_of_modelChart`: the generic lemma behind `hi_atlas`, `co_atlas`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A raw chart with constant `A` is a raw chart with every larger constant. -/
theorem RawChart.of_le {D : G2Datum} {c₀ A A' : ℝ} {x : D.M} {Φ raw : E7 → D.M} (hA : 0 < A) (hAA : A ≤ A')
    (h : RawChart D c₀ A x Φ raw) : RawChart D c₀ A' x Φ raw := by
  refine ⟨h.eq, h.zero, h.smooth, h.isInvertible, h.c3, h.bound.trans (ENNReal.ofReal_le_ofReal hAA), ?_, h.rho⟩
  intro p hp
  obtain ⟨h1, h2⟩ := h.pos p hp
  exact ⟨h1, fun v => le_trans (by gcongr) (h2 v)⟩

/-- **Generic lemma: transition from a model chart `Φ` (reading `f = s⁻³Φ^*φ`, `C³`-bounded at scale `μ`, positive with metric
`≥ B⁻¹`) to a raw chart at `z = Φ p`**, when `ℓ μ ≤ κ₀`, `ℓ = s/ρ(z)`: a smooth lift `τ` of `Φ` through `raw` on `B(p, μ/2)`
with values in `B(0, c₀/2)`, `τ p = 0`, and `‖D^jτ‖ (μ/2)^j ≤ C ℓ μ/2` for `j ≤ 3`. -/
theorem transition_of_modelChart (c₀ A B : ℝ) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ₀ > 0, ∃ C : ℝ, ∀ (D : G2Datum) (z : D.M) (Φz raw Φ : E7 → D.M) (p : E7) (s μ : ℝ),
      RawChart D c₀ A z Φz raw → 0 < s → 0 < μ → s / D.ρ z * μ ≤ κ₀ → Φ p = z →
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball p μ) →
      ContDiffOn ℝ 3 (fun q => s⁻¹ ^ 3 • chartReading Φ D.φ q) (ball p μ) →
      (∀ j ≤ 3, ∀ q ∈ ball p μ, ‖iteratedFDeriv ℝ j (fun q => s⁻¹ ^ 3 • chartReading Φ D.φ q) q‖ * μ ^ j ≤ B) →
      (∀ q ∈ ball p μ, IsPositive (s⁻¹ ^ 3 • chartReading Φ D.φ q) ∧
        ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ D.φ q) w‖ ^ 2) →
      ∃ τ : E7 → E7, τ p = 0 ∧ ContDiffOn ℝ ∞ τ (ball p (μ / 2)) ∧
        (∀ q ∈ ball p (μ / 2), τ q ∈ ball (0 : E7) (c₀ / 2) ∧ raw (τ q) = Φ q) ∧
        ∀ j ≤ 3, ∀ q ∈ ball p (μ / 2), ‖iteratedFDeriv ℝ j τ q‖ * (μ / 2) ^ j ≤ C * (s / D.ρ z) * (μ / 2) := by
  set A1 : ℝ := max A B with hA1
  have hA1pos : 0 < A1 := lt_max_of_lt_left hA
  have hAA1 : A ≤ A1 := le_max_left _ _
  have hBA1 : B ≤ A1 := le_max_right _ _
  obtain ⟨Cj, hCj⟩ := atm_jets c₀ A1 hc hc1 hA1pos
  set K1 : ℝ := 1 + A1 ^ 5 with hK1
  have hK1pos : 0 < K1 := by have := pow_pos hA1pos 5; linarith
  refine ⟨c₀ / (2 * K1), by positivity, max K1 Cj, ?_⟩
  intro D z Φz raw Φ p s μ hy hs hμ hsm hΦp hΦ hcd hjet hpl
  have hy1 : RawChart D c₀ A1 z Φz raw := hy.of_le hA hAA1
  have hρz : 0 < D.ρ z := csAux_rho_pos D z
  have S : AtmSetup c₀ A1 D z Φz raw Φ p s μ :=
    { hc := hc, hA := hA1pos, hs := hs, hRb := hμ, hy := hy1, hΦ := hΦ, hΦp := hΦp
      hpos := fun q hq => (hpl q hq).1
      hup := fun q hq => by
        have h0 := hjet 0 (by norm_num) q hq
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
        exact h0.trans hBA1
      hlow := fun q hq w => le_trans (by gcongr) ((hpl q hq).2 w) }
  have hSK : atmS A1 D z s = K1 * (s / D.ρ z) := rfl
  have hsm' : atmS A1 D z s * μ ≤ c₀ / 2 := by
    rw [hSK]
    have : K1 * (s / D.ρ z * μ) ≤ K1 * (c₀ / (2 * K1)) := by gcongr
    calc K1 * (s / D.ρ z) * μ = K1 * (s / D.ρ z * μ) := by ring
      _ ≤ K1 * (c₀ / (2 * K1)) := this
      _ = c₀ / 2 := by field_simp
  have hSpos := atmS_pos hA1pos D z hs
  have hR : atmR c₀ A1 D z s μ = μ / 2 := by
    unfold atmR
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hη⟩ := atm_main S
  rw [hR] at hη
  have hbd := atm_bound S (by positivity : 0 < μ / 2) (by linarith) hη
  refine ⟨η, hη.2.2, hη.1, fun q hq => ?_, fun j hj q hq => ?_⟩
  · refine ⟨?_, (hη.2.1 q hq).2⟩
    have h1 := hbd q hq
    rw [mem_ball, dist_eq_norm] at hq
    rw [mem_ball_zero_iff]
    have h2 : atmS A1 D z s * ‖q - p‖ ≤ atmS A1 D z s * (μ / 2) := by gcongr
    have : atmS A1 D z s * μ ≤ c₀ / 2 := hsm'
    linarith
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
      have h1 := hbd q hq
      rw [mem_ball, dist_eq_norm] at hq
      calc ‖η q‖ ≤ atmS A1 D z s * ‖q - p‖ := h1
        _ ≤ atmS A1 D z s * (μ / 2) := by gcongr
        _ = K1 * (s / D.ρ z) * (μ / 2) := by rw [hSK]
        _ ≤ max K1 Cj * (s / D.ρ z) * (μ / 2) := by
            have : 0 ≤ s / D.ρ z := by positivity
            gcongr; exact le_max_left _ _
    · have := hCj D z Φz raw Φ p s μ S hcd (fun i hi q hq => (hjet i hi q hq).trans hBA1) hsm' η hη j h0 hj q hq
      refine this.trans ?_
      have : 0 ≤ s / D.ρ z := by positivity
      gcongr
      exact le_max_right _ _

end Approx
end EinsteinSmallDiameter
