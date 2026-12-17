import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux1

/-!
# (A8) for flat model charts from the weight clause

`flatAtlas_of_weight`: `flatAtlas_of_model` with the hypothesis `rad v/2 ≤ ρ(Ψ_v p)/s` replaced by the weight clause
`|ρ(Ψ_v p)/s − dInf p| ≤ ε` with `ε ≤ 1/(4R)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `dInf p ≥ rad v` on `B(v, rad v/2)` for an admissible centre. -/
theorem flat_dInf_ge (m : FlatModel) {v p : E7} {R : ℝ} (hR : 0 < R) (hv : v ∈ m.Adm R)
    (hp : p ∈ ball v (m.rad v / 2)) : m.rad v ≤ m.dInf p := by
  have h2 : 2 * m.rad v ≤ infDist v m.L := by
    have := min_le_right 1 (infDist v m.L / 2)
    unfold FlatModel.rad; linarith
  have hd : dist v p < m.rad v / 2 := by rw [dist_comm]; exact mem_ball.1 hp
  have h3 := Metric.infDist_le_infDist_add_dist (x := v) (y := p) (s := m.L)
  have h0 : 0 ≤ m.rad v := le_min zero_le_one (by have := Metric.infDist_nonneg (x := v) (s := m.L); linarith)
  have h4 : m.rad v ≤ infDist p m.L := by linarith
  unfold FlatModel.dInf
  rcases hcap : m.cap with _ | d
  · simpa [hcap] using h4
  · simp only [hcap]
    refine le_min h4 ?_
    have hd1 : 1 ≤ d := m.cap_ge d (by rw [hcap]; rfl)
    exact (min_le_left _ _).trans hd1

theorem flatAtlas_of_weight (c₀ A B : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
      ∀ {D : G2Datum} {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α) (Ψ : E7 → E7 → D.M) (m : FlatModel) (R s ε : ℝ),
        0 < s → 1 ≤ R → ε ≤ 1 / (4 * R) →
        (∀ x : D.M, ∃ raw, RawChart D c₀ A x (At.chart x) raw) →
        (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) →
        (∀ v ∈ m.Adm R,
          ContDiffOn ℝ 3 (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) (ball v (m.rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v (m.rad v), ‖iteratedFDeriv ℝ j (fun p => s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) p‖ ≤ B) ∧
          (∀ p ∈ ball v (m.rad v), IsPositive (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) ∧
            ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading (Ψ v) D.φ p) w‖ ^ 2)) →
        (∀ v ∈ m.Adm R, ∀ p ∈ ball v (m.rad v), |D.ρ (Ψ v p) / s - m.dInf p| ≤ ε) →
        FlatAtlasCompat At Ψ m R r₂ CA := by
  obtain ⟨r₂, CA, hr₂, h⟩ := flatAtlas_of_model c₀ A B α hα hc hc1 hA hB
  refine ⟨r₂, CA, hr₂, fun At Ψ m R s ε hs hR hε hraw hsm hjet hw => ?_⟩
  refine h At Ψ m R s hs (by linarith) hraw hsm hjet (fun v hv p hp => ?_)
  have hR0 : 0 < R := by linarith
  have hradge : 1 / (2 * R) ≤ m.rad v := by
    unfold FlatModel.rad
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; linarith
    · have := hv.2
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / R ≤ infDist v m.L := this
      have h2 : 1 / R * R = 1 := by field_simp
      nlinarith
  have hε2 : ε ≤ m.rad v / 2 := by
    have : 1 / (4 * R) = 1 / (2 * R) / 2 := by field_simp; ring
    linarith
  have hp' : p ∈ ball v (m.rad v) := ball_subset_ball (by linarith [show 0 < m.rad v from lt_of_lt_of_le (by positivity) hradge]) hp
  have h1 := hw v hv p hp'
  have h2 := flat_dInf_ge m hR0 hv hp
  have := (abs_le.1 h1).1
  linarith

end Approx
end EinsteinSmallDiameter
