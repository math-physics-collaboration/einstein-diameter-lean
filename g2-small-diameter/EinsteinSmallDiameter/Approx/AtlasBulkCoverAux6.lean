import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux4
import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux5
import EinsteinSmallDiameter.Approx.ChartNormKData
import EinsteinSmallDiameter.Approx.ChartNormCore
import EinsteinSmallDiameter.Approx.BulkTorsionTheta

/-!
# Bulk cover clause, auxiliary 6: algebra of the chart coframe `Lam = Λh + S ℓ`

* `cvr_vec7`: a vector of `ℝ⁷` with all coordinates `≤ c` has norm `≤ 3c`.
* `cvrS : Alt 1 →L (E7 →L E7)`, `cvrS om v = om(v) e₀`.
* `cvr_Lam_eq`: on the ball, `Lam I Φ ρ p = ρ⁻¹ abxLam P ρ p + cvrS (ρ⁻¹ Φ^*θ̃_p)`.
* `cvr_Lam_near`: `‖Lam v − v‖ ≤ 3(4K+2) r ‖v‖`.
* `cvr_metric_lower`: lower metric bound of `pullAlt Λ (stdForm c)` from `‖Λ v − v‖ ≤ ½‖v‖`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology InnerProductSpace
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem cvr_vec7 (x : E7) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i : Fin 7, |E7.coord i x| ≤ c) : ‖x‖ ≤ 3 * c := by
  have h1 := E7.norm_sq_eq x
  have h2 : ∀ i : Fin 7, E7.coord i x * E7.coord i x ≤ c ^ 2 := fun i => by
    have := h i
    nlinarith [abs_nonneg (E7.coord i x), sq_abs (E7.coord i x)]
  have h3 : ∑ i : Fin 7, E7.coord i x * E7.coord i x ≤ 7 * c ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    simp
  have h4 : ‖x‖ ^ 2 ≤ (3 * c) ^ 2 := by nlinarith [sq_nonneg c]
  exact le_of_sq_le_sq h4 (by positivity)

/-- The inverse of `abxJ`. -/
noncomputable def cvrJinv : (E7 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E7 →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap

theorem cvrJinv_apply (om : E7 [⋀^Fin 1]→L[ℝ] ℝ) (v : E7) : cvrJinv om v = om ![v] := by
  have h : abxJ (cvrJinv om) = om :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).apply_symm_apply om
  rw [← abxJ_apply, h]

theorem cvrJinv_norm (om : E7 [⋀^Fin 1]→L[ℝ] ℝ) : ‖cvrJinv om‖ = ‖om‖ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).symm.norm_map om

/-- `om ↦ (v ↦ om(v) e₀)`. -/
noncomputable def cvrS : (E7 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E7 →L[ℝ] E7) :=
  (ContinuousLinearMap.compL ℝ E7 ℝ E7 (ContinuousLinearMap.toSpanSingleton ℝ (E7.e 0))).comp cvrJinv

theorem cvrS_apply (om : E7 [⋀^Fin 1]→L[ℝ] ℝ) (v : E7) : cvrS om v = om ![v] • E7.e 0 := by
  simp [cvrS, cvrJinv_apply]

theorem cvr_abs_alt1 (om : E7 [⋀^Fin 1]→L[ℝ] ℝ) (v : E7) : |om ![v]| ≤ ‖om‖ * ‖v‖ := by
  have h := om.le_opNorm ![v]
  simpa [Real.norm_eq_abs] using h

/-- Lower metric bound for forms `pullAlt Λ (stdForm c)` with `Λ` close to the identity. -/
theorem cvr_metric_lower {K : Set (Alt 3)} (hK : IsCompact K) (hpos : ∀ w ∈ K, IsPositive w) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ w ∈ K, ∀ Λ : E7 →L[ℝ] E7, (∀ v, ‖Λ v - v‖ ≤ 1 / 2 * ‖v‖) → ∀ v : E7,
      lam / 4 * ‖v‖ ^ 2 ≤ ‖frame (pullAlt Λ w) v‖ ^ 2 := by
  obtain ⟨lam, hlam, hl⟩ := cn_Sm_lower hK hpos
  refine ⟨lam, hlam, fun w hw Λ hΛ v => ?_⟩
  have hn : ∀ v, ‖v‖ / 2 ≤ ‖Λ v‖ := fun v => by
    have := hΛ v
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
  have hcov := Sm_cov (hpos w hw) B v v
  rw [hBc] at hcov
  have e1 : ‖frame (pullAlt Λ w) v‖ ^ 2 = ⟪v, Sm (pullAlt Λ w) v⟫_ℝ := by
    rw [Sm_inner, real_inner_self_eq_norm_sq]; rfl
  rw [e1, hcov]
  have hBv : B v = Λ v := rfl
  rw [hBv]
  have hB2 : ‖v‖ ^ 2 / 4 ≤ ‖Λ v‖ ^ 2 := by nlinarith [hn v, norm_nonneg v]
  have h5 : lam * (‖v‖ ^ 2 / 4) ≤ lam * ‖Λ v‖ ^ 2 := by gcongr
  have h4 := hl w hw (Λ v)
  nlinarith

end Approx
end EinsteinSmallDiameter
