import EinsteinSmallDiameter.Approx.AtlasModelsNearTrivAux2
import EinsteinSmallDiameter.Approx.AtlasTransGeneric

/-!
# Trivial model: lemma T8 (atlas compatibility).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem ntv_lam_pos {c₀ : ℝ} (hc : 0 < c₀) {Smax : ℝ} (hS : 2 ≤ Smax) : 0 < trivLam c₀ Smax := by
  unfold trivLam; apply div_pos hc; linarith

theorem ntv_lam_le_one {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ < 1) {Smax : ℝ} (hS : 2 ≤ Smax) : trivLam c₀ Smax ≤ 1 := by
  unfold trivLam
  rw [div_le_one (by linarith)]; linarith

/-- Points of the model charts' half balls: `‖p‖ ≤ Smax + 1/2`. -/
theorem ntv_norm_half {Rm Smax : ℝ} (hR2 : Rm ≤ Smax) {v : E7} (hv : v ∈ mdlTriv.Adm Rm) {p : E7}
    (hp : p ∈ ball v (mdlTriv.rad v / 2)) : ‖p‖ < Smax + 1 / 2 := by
  rw [mem_ball, dist_eq_norm] at hp
  have h1 := ntv_rad_le v
  have h2 : ‖p‖ ≤ ‖p - v‖ + ‖v‖ := by simpa using norm_add_le (p - v) v
  linarith [hv.1]

theorem ntv_norm_full {Rm Smax : ℝ} (hR2 : Rm ≤ Smax) {v : E7} (hv : v ∈ mdlTriv.Adm Rm) {p : E7}
    (hp : p ∈ ball v (mdlTriv.rad v)) : ‖p‖ < Smax + 1 := by
  rw [mem_ball, dist_eq_norm] at hp
  have h1 := ntv_rad_le v
  have h2 : ‖p‖ ≤ ‖p - v‖ + ‖v‖ := by simpa using norm_add_le (p - v) v
  linarith [hv.1]

/-- Chart points are in `B(0, c₀/4)`. -/
theorem ntv_lam_norm {c₀ Smax : ℝ} (hc : 0 < c₀) (hS : 2 ≤ Smax) {p : E7} (hp : ‖p‖ < Smax + 1) :
    ‖trivLam c₀ Smax • p‖ < c₀ / 4 := by
  have hl := ntv_lam_pos hc hS
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  unfold trivLam
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem ntv_atlas : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧ ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        FlatAtlasCompat At (trivPsi At x (trivLam c₀ Smax)) mdlTriv Rm r₂ CA := by
  intro c₀ hc hc1 A₀ hA Smax hS
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  obtain ⟨r₁, hr₁, CT, hT⟩ := transition_of_rawChart c₀ A₀ α₀ hα hc hc1 hA
  refine ⟨fun _ => r₁, fun _ => CT, fun _ _ => hr₁, ?_⟩
  intro D C₀ At hraw x Rm hR1 hR2 r hr v hv _ p hp
  set lam := trivLam c₀ Smax with hlam
  have hl0 : 0 < lam := ntv_lam_pos hc hS
  have hl1 : lam ≤ 1 := ntv_lam_le_one hc hc1 hS
  have hpn : ‖p‖ < Smax + 1 := by have := ntv_norm_half hR2 hv hp; linarith
  have hp' : lam • p ∈ ball (0 : E7) c₀ := by
    rw [mem_ball, dist_zero_right]; have := ntv_lam_norm hc hS hpn; linarith
  obtain ⟨rx, hrx⟩ := hraw x
  obtain ⟨ry, hry⟩ := hraw (At.chart x (lam • p))
  have hρ := At.rho_compare x (lam • p) hp'
  obtain ⟨τ₀, h0, hτ1, hτ2, hτ3⟩ := hT D x (At.chart x (lam • p)) (At.chart x) (At.chart (At.chart x (lam • p))) rx ry
    hrx hry hρ.1 hρ.2 (lam • p) hp' rfl
  have hmaps : ∀ q ∈ ball p r₁, lam • q ∈ ball (lam • p) r₁ := by
    intro q hq
    rw [mem_ball] at hq ⊢
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hl0]
    nlinarith [dist_nonneg (x := q) (y := p)]
  refine ⟨fun q => τ₀ (lam • q), by simp [h0], ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := hτ1 _ (hmaps q hq)
    exact ⟨ball_subset_ball (by linarith) h1, h2⟩
  · refine (ntv_dil 2 α₀ lam hl0 hl1 (ball p r₁) (ball (lam • p) r₁) isOpen_ball hmaps τ₀ ?_).trans hτ2
    exact_mod_cast hτ3
  · have : ContDiffOn ℝ 2 τ₀ (ball (lam • p) r₁) := hτ3
    exact this.comp (contDiff_const_smul lam).contDiffOn hmaps

end Approx
end EinsteinSmallDiameter
