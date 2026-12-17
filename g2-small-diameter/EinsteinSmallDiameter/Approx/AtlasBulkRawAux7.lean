import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux8

/-!
# Bulk raw chart, auxiliary 7: positivity of the `φ_add` reading in a general bulk chart

`cvr_phi_gen` gives the `C³` bound and the metric lower bound of `ρ⁻³Φ^*φ_add` but does not export that the
reading is POSITIVE (`frame` is the identity on non-positive forms, so the lower bound alone does not give it, and
`RawChart.pos` / `.isInvertible` need it). Its proof shows `ρ⁻³Φ^*φ_add = pullAlt Λ (stdForm c)` with `Λ` within `1/2` of the
identity (`cvr_Lam_near`) and `c` near `1`; `abr_phi_pos` re-derives positivity from exactly the same ingredients.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology InnerProductSpace
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1600000 in
/-- **Positivity of the scaled `φ_add` reading** (same hypotheses as `cvr_phi_gen`). -/
theorem abr_phi_pos (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (cB N₀ : ℝ), 0 < cB ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ cB →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ : ℝ, |τ| < 3 →
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / 2 ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ x ∈ ball (0 : E7) r,
        IsPositive (ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) x)) := by
  obtain ⟨δ₁, hδ₁, hposb⟩ := exists_ball_positive
  set δ : ℝ := δ₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hposc : ∀ c ∈ closedBall (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := fun c hc =>
    hposb c (closedBall_subset_ball (by linarith) hc)
  obtain ⟨Nn, hNn⟩ := cvr_cF_near hI hδ0
  obtain ⟨Kθ, Nθ, hKθ, hθ⟩ := cvr_theta_gen hI hF
  have hcB : 0 < min 1 (1 / (6 * (4 * Kθ + 2))) := lt_min one_pos (by positivity)
  refine ⟨min 1 (1 / (6 * (4 * Kθ + 2))), max Nθ Nn, hcB,
    fun N hN ρ hρ hmρ c r hr0 hrcB hΦM hdom hG hrm hvr x hx => ?_⟩
  have hr1 : r ≤ 1 := hrcB.trans (min_le_left _ _)
  have hNθ : Nθ ≤ N := (le_max_left _ _).trans hN
  have hNnN : Nn ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hℓsm, hℓj, hℓc⟩ := hθ N hNθ ρ hρ hmρ c hr0 hr1 hΦM hdom hG hrm hvr
  set P := (Is N).P with hP
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 r with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ r := fun p hp => (mem_ball_zero_iff.1 hp).le
  set Φ : E7 → BulkCover (Is N).D := bulkChartUp (Is N) c ρ with hΦ
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p := fun p hp =>
    (hΦM p hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  set cc : E7 → (Fin 4 → ℝ) := fun p => c6 P (abxBase P ρ u p) with hcc
  have hnear : ‖cc x - 1‖ < δ := by
    have := hNn N hNnN (toE6.symm (abxBase P ρ u x)) (hrm x hx)
    simpa [hcc] using this
  have hcb : cc x ∈ closedBall (1 : Fin 4 → ℝ) δ := by
    rw [mem_closedBall_iff_norm]; exact hnear.le
  have hpsi := cn_psi_eq (Is N) Φ hρ x
  have hcl : cc x = c6 P (toE6 (bulkProj (Is N).D (Φ x))) := by rw [hG x hx]
  have hnearL : ∀ w, ‖Lam (Is N) Φ ρ x w - w‖ ≤ 1 / 2 * ‖w‖ := by
    intro w
    have h := cvr_Lam_near (Is N) Φ isOpen_ball hΦsm hρ hmρ u hG hx hr0.le (by positivity) (hn2 x hx)
      (K := 4 * Kθ) (hℓc x hx) w
    refine h.trans ?_
    have hr6 : 3 * ((4 * Kθ + 2) * r) ≤ 1 / 2 := by
      have : r ≤ 1 / (6 * (4 * Kθ + 2)) := hrcB.trans (min_le_right _ _)
      have h0 : 0 < 6 * (4 * Kθ + 2) := by positivity
      rw [le_div_iff₀ h0] at this
      nlinarith
    have : 3 * ((4 * Kθ + 2) * r * ‖w‖) = (3 * ((4 * Kθ + 2) * r)) * ‖w‖ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hr6 (norm_nonneg _)
  have e : ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x = pullAlt (Lam (Is N) Φ ρ x) (stdForm (cc x)) := by
    rw [hcl]; exact (cn_psi_eq (Is N) Φ hρ x).symm
  show IsPositive (ρ⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) x)
  rw [e]
  -- `Lam` is within `1/2` of the identity, hence invertible
  set Λ := Lam (Is N) Φ ρ x with hΛ
  have hn : ∀ v, ‖v‖ / 2 ≤ ‖Λ v‖ := fun v => by
    have := hnearL v
    have h2 : ‖v‖ ≤ ‖Λ v‖ + ‖Λ v - v‖ := by
      calc ‖v‖ = ‖Λ v - (Λ v - v)‖ := by congr 1; abel
        _ ≤ ‖Λ v‖ + ‖Λ v - v‖ := norm_sub_le _ _
    linarith
  have hinj : Function.Injective Λ := by
    intro a b hab
    have h0 : Λ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have := hn (a - b)
    rw [h0, norm_zero] at this
    have : ‖a - b‖ = 0 := by linarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hsurj : Function.Surjective Λ :=
    LinearMap.injective_iff_surjective.1 (show Function.Injective (Λ : E7 →ₗ[ℝ] E7) from hinj)
  set B : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.ofBijective Λ
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj) with hB
  have hBc : (B : E7 →L[ℝ] E7) = Λ := rfl
  have := csAux_isPositive_pullAlt (hposc _ hcb) B
  rwa [hBc] at this

end Approx
end EinsteinSmallDiameter
