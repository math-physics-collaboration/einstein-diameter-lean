import EinsteinSmallDiameter.Approx.AtlasModelsTransAux4
import EinsteinSmallDiameter.Existence.ModelAmendments

/-!
# T1 `tra_atlas_of_model'`: `flatAtlas_of_model` with scale-invariant jets and weight constant `c₁`
(copy of `AtlasModelsBulkHighAtlasAux1.flatAtlas_of_model`.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem tra_atlas_of_model' (c₀ A B c₁ : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A)
    (hB : 0 < B) (hc₁ : 0 < c₁) :
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
      ∀ {D : G2Datum} {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α) (Ψ : E7 → E7 → D.M) (m : FlatModel) (R s : ℝ),
        0 < s → 0 < R →
        (∀ x : D.M, ∃ raw, RawChart D c₀ A x (At.chart x) raw) →
        (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) →
        (∀ v ∈ m.Adm R,
          ContDiffOn ℝ 3 (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) (ball v (m.rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v (m.rad v),
            ‖iteratedFDeriv ℝ j (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) p‖ * m.rad v ^ j ≤ B) ∧
          (∀ p ∈ ball v (m.rad v), IsPositive (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) ∧
            ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) w‖ ^ 2)) →
        (∀ v ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), c₁ * m.rad v ≤ D.ρ (Ψ v p) / s) →
        FlatAtlasCompat At Ψ m R r₂ CA := by
  obtain ⟨κ₀, hκ₀, C, hC⟩ := transition_of_modelChart c₀ A B hc hc1 hA hB
  set κ1 : ℝ := min κ₀ 1 with hκ1
  have hκ1pos : 0 < κ1 := lt_min hκ₀ one_pos
  have hκ1le : κ1 ≤ 1 := min_le_right _ _
  have hκ1κ : κ1 ≤ κ₀ := min_le_left _ _
  set c : ℝ := min c₁ 1 with hcdef
  have hcpos : 0 < c := lt_min hc₁ one_pos
  have hcle1 : c ≤ 1 := min_le_right _ _
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  set κ2 : ℝ := κ1 * c with hκ2
  have hκ2pos : 0 < κ2 := by positivity
  have hκ2le : κ2 ≤ 1 := by rw [hκ2]; nlinarith
  set C' : ℝ := max C 0 with hC'
  refine ⟨fun r => κ2 * r / 4, fun r => 5 * ((C' * κ1 / 4) * (4 / (κ2 * r)) ^ 3), fun r hr => by positivity, ?_⟩
  intro D C₀ At Ψ m R s hs hR hraw hsm hjet hwt r hr v hv hrv p hp
  have hradpos : 0 < m.rad v := by
    unfold FlatModel.rad
    refine lt_min one_pos ?_
    have := hv.2
    have : 0 < 1 / R := by positivity
    linarith
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  have hr1 : r ≤ 1 := hrv.trans hrad1
  set z : D.M := Ψ v p with hz
  obtain ⟨raw, hrawc⟩ := hraw z
  have hρz : 0 < D.ρ z := csAux_rho_pos D z
  have hc₁r : c₁ * r ≤ D.ρ z / s := by
    have := hwt v hv p hp
    nlinarith
  have hℓ : s / D.ρ z ≤ 1 / (c₁ * r) := by
    rw [div_le_div_iff₀ hρz (by positivity)]
    rw [le_div_iff₀ hs] at hc₁r
    nlinarith
  set μ : ℝ := κ2 * r / 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have hμr : μ ≤ r / 2 := by rw [hμ]; nlinarith
  have hball : ball p μ ⊆ ball v (m.rad v) := by
    intro q hq
    rw [mem_ball_iff_norm] at hq ⊢
    rw [mem_ball_iff_norm] at hp
    have : ‖q - v‖ ≤ ‖q - p‖ + ‖p - v‖ := by
      have := norm_add_le (q - p) (p - v); simpa using this
    linarith
  have hsr : ∀ t : ℝ, 0 ≤ t → s / D.ρ z * (c * r * t) ≤ t := by
    intro t ht
    have h0 : 0 ≤ s / D.ρ z := by positivity
    calc s / D.ρ z * (c * r * t) ≤ 1 / (c₁ * r) * (c * r * t) := by gcongr
      _ = c / c₁ * t := by field_simp
      _ ≤ 1 * t := by
        gcongr
        rw [div_le_one hc₁]; exact hcc₁
      _ = t := one_mul t
  have hlμ : s / D.ρ z * μ ≤ κ₀ := by
    have : μ = c * r * (κ1 / 2) := by rw [hμ, hκ2]; ring
    rw [this]
    have := hsr (κ1 / 2) (by positivity)
    linarith
  obtain ⟨τ, hτ0, hτs, hτm, hτj⟩ := hC D z (At.chart z) raw (Ψ v) p s μ hrawc hs hμ0 hlμ rfl
    ((hsm v).contMDiffOn.mono (Set.subset_univ _))
    ((hjet v hv).1.mono hball)
    (fun j hj q hq => by
      refine ((hjet v hv).2.1 j hj q (hball hq)).trans' ?_
      have : μ ^ j ≤ m.rad v ^ j := pow_le_pow_left₀ hμ0.le (by linarith) j
      gcongr)
    (fun q hq => (hjet v hv).2.2 q (hball hq))
  have hμ2 : μ / 2 = κ2 * r / 4 := by rw [hμ]; ring
  rw [hμ2] at hτs hτm hτj
  have hρ1 : κ2 * r / 4 ≤ 1 := by nlinarith
  refine ⟨τ, hτ0, fun q hq => ?_, ?_, hτs.of_le (by simp)⟩
  · obtain ⟨h1, h2⟩ := hτm q hq
    have hn : ‖τ q‖ ≤ c₀ := by
      rw [mem_ball_zero_iff] at h1; linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at h1 ⊢; linarith
    · rw [hrawc.eq, acpt_sqBall_eq hc hn, h2]
  · have hq0 : 0 < κ2 * r / 4 := by positivity
    have hjB : ∀ j ≤ 3, ∀ x ∈ ball p (κ2 * r / 4), ‖iteratedFDeriv ℝ j τ x‖ ≤
        (C' * κ1 / 4) * (4 / (κ2 * r)) ^ 3 := by
      intro j hj x hx
      have h1 := hτj j hj x hx
      have hCl : C * (s / D.ρ z) * (κ2 * r / 4) ≤ C' * κ1 / 4 := by
        have h0 : 0 ≤ s / D.ρ z := by positivity
        have h3 := hsr (κ1 / 4) (by positivity)
        have h4 : κ2 * r / 4 = c * r * (κ1 / 4) := by rw [hκ2]; ring
        rw [h4]
        calc C * (s / D.ρ z) * (c * r * (κ1 / 4)) = C * (s / D.ρ z * (c * r * (κ1 / 4))) := by ring
          _ ≤ C' * (s / D.ρ z * (c * r * (κ1 / 4))) := by
            gcongr; exact le_max_left _ _
          _ ≤ C' * (κ1 / 4) := by gcongr
          _ = C' * κ1 / 4 := by ring
      have hpw : (κ2 * r / 4) ^ 3 ≤ (κ2 * r / 4) ^ j := pow_le_pow_of_le_one hq0.le (by nlinarith) hj
      have hpj : 0 < (κ2 * r / 4) ^ j := by positivity
      have h2 : ‖iteratedFDeriv ℝ j τ x‖ ≤ (C' * κ1 / 4) / (κ2 * r / 4) ^ j := by
        rw [le_div_iff₀ hpj]; exact h1.trans hCl
      refine h2.trans ?_
      calc (C' * κ1 / 4) / (κ2 * r / 4) ^ j ≤ (C' * κ1 / 4) / (κ2 * r / 4) ^ 3 := by
            have hC0 : 0 ≤ C' * κ1 / 4 := by positivity
            gcongr
        _ = _ := by field_simp
    have hB0 : 0 ≤ (C' * κ1 / 4) * (4 / (κ2 * r)) ^ 3 := by positivity
    exact atg_holder2_of_jets hα hρ1 hB0 (hτs.of_le (by simp)) hjB

end Approx
end EinsteinSmallDiameter
