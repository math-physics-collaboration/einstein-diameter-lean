import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux1

/-!
# Bulk cover clause, auxiliary 2: order-3 jets of the reading of `dθ̃`

* `cvr_pull_jets3`: generic `C³` bound for `p ↦ pullAlt (Λ p) (T p)` (Faà di Bruno, `cvr_comp3`).
* `cvr_FF_jets3`: `‖D^j (FF ∘ abxBase)‖ ≤ K (m̃ + 2E/ρ)` for `j ≤ 3` (`E = ε log(1/ε)`), from `abx_FF_chart_jets`,
  `abx_FF_chart_jets3` with `ϱ₀ = ρ/2`, `r ≤ 1`, `m̃ρ ≤ 1/2`.
* `cvr_lamh_bounds`: jets of `Λh = ρ⁻¹ abxLam` (affine).
* `cvr_G_jets3`: the order-3 version of `abk_G_jets`: `‖D^j (Λ^*FF∘Y)‖ ≤ K ρ`, `j ≤ 3`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **Generic `C³` bound for `pullAlt (Λ p) (T p)`.** -/
theorem cvr_pull_jets3 (k : ℕ) (M M₁ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7}, IsOpen U → ∀ {Λ : E7 → E7 →L[ℝ] E7}, ContDiff ℝ ∞ Λ →
      (∀ q ∈ U, ‖Λ q‖ ≤ M) → (∀ q ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i Λ q‖ ≤ M₁) →
      ∀ {T : E7 → Alt k} {B : ℝ}, 0 ≤ B → ContDiffOn ℝ 3 T U → (∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j T q‖ ≤ B) →
      ∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun p => pullAlt (Λ p) (T p)) q‖ ≤ K * B := by
  have hPj := csn_contDiff_pullAlt_joint k
  have hKc : IsCompact (Metric.closedBall (0 : E7 →L[ℝ] E7) M ×ˢ Metric.closedBall (0 : Alt k) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC0, hC⟩ := cvr_comp3 hPj hKc
  set D : ℝ := 1 + |M₁| + 1 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg M₁; linarith
  refine ⟨C * D ^ 3, by positivity, ?_⟩
  intro U hU Λ hΛ hΛM hΛj T B hB hT hTj q hq j hj
  by_cases hB0 : B = 0
  · subst hB0
    have hz : ∀ p ∈ U, T p = 0 := fun p hp => norm_le_zero_iff.1 (by simpa using hTj p hp 0 (by norm_num))
    have hev : (fun p => pullAlt (Λ p) (T p)) =ᶠ[nhds q] fun _ => (0 : Alt k) := by
      filter_upwards [hU.mem_nhds hq] with p hp
      rw [hz p hp]; ext v; simp [pullAlt_apply]
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    simp
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hBpos
  set t' : E7 → Alt k := fun p => B⁻¹ • T p with ht'
  have ht'U : ContDiffOn ℝ 3 t' U := hT.const_smul B⁻¹
  set a : E7 → (E7 →L[ℝ] E7) × Alt k := fun p => (Λ p, t' p) with ha
  have haU : ContDiffOn ℝ 3 a U := (hΛ.contDiffOn.of_le (by norm_cast)).prodMk ht'U
  have haK : ∀ y ∈ U, a y ∈ Metric.closedBall (0 : E7 →L[ℝ] E7) M ×ˢ Metric.closedBall (0 : Alt k) 1 := by
    intro y hy
    refine ⟨mem_closedBall_zero_iff.2 (hΛM y hy), mem_closedBall_zero_iff.2 ?_⟩
    show ‖B⁻¹ • T y‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hBinv]
    calc B⁻¹ * ‖T y‖ ≤ B⁻¹ * B := by
          gcongr
          simpa using hTj y hy 0 (by norm_num)
      _ = 1 := inv_mul_cancel₀ hBpos.ne'
  have hres := hC hU haU haK hD1 q hq (fun i h1 h3 => by
    have hΛc : ContDiffAt ℝ i Λ q := hΛ.contDiffAt.of_le (by exact_mod_cast le_top)
    have htc : ContDiffAt ℝ i t' q :=
      ((ht'U.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3))
    have h := cvr_iter_prod hΛc htc
    refine h.trans ?_
    have e1 := hΛj q hq i h1 h3
    have e2 : ‖iteratedFDeriv ℝ i t' q‖ ≤ 1 := by
      have hTc : ContDiffAt ℝ i T q := ((hT.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3))
      rw [ht', iteratedFDeriv_const_smul_apply' hTc, norm_smul, Real.norm_eq_abs, abs_of_pos hBinv]
      calc B⁻¹ * ‖iteratedFDeriv ℝ i T q‖ ≤ B⁻¹ * B := by gcongr; exact hTj q hq i (h3)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have : M₁ ≤ |M₁| := le_abs_self _
    rw [hD]; linarith) j hj
  have hfun : (fun p => pullAlt (Λ p) (T p)) = fun p => B • pullAlt (Λ p) (t' p) := by
    funext p
    show pullAlt (Λ p) (T p) = B • pullAlt (Λ p) (B⁻¹ • T p)
    have : ∀ (c : ℝ) (x : Alt k), pullAlt (Λ p) (c • x) = c • pullAlt (Λ p) x := fun c x => by ext v; rfl
    rw [this, smul_smul, mul_inv_cancel₀ hBpos.ne', one_smul]
  have hcd : ContDiffAt ℝ j (fun p => pullAlt (Λ p) (t' p)) q :=
    ((((hPj.contDiffAt (x := a q)).of_le (by norm_cast)).comp q ((haU.contDiffAt (hU.mem_nhds hq)))).of_le (by exact_mod_cast hj))
  rw [hfun, iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_eq_abs, abs_of_pos hBpos]
  have hr : ‖iteratedFDeriv ℝ j (fun p => pullAlt (Λ p) (t' p)) q‖ ≤ C * D ^ 3 := hres
  calc B * ‖iteratedFDeriv ℝ j (fun p => pullAlt (Λ p) (t' p)) q‖ ≤ B * (C * D ^ 3) := by gcongr
    _ = C * D ^ 3 * B := by ring

/-- Elementary inequalities for the order-3 scaling of the frame jets of `FF`. -/
theorem cvr_alg (m E ρ x C Ls : ℝ) (hm : 0 ≤ m) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hρ : 0 < ρ) (hx : ρ * x = 2)
    (hx0 : 0 ≤ x) (hC : 0 ≤ C) (hmρ : m * ρ ≤ 1 / 2) (hLs : Ls ≤ 3 * ρ) (hLs0 : 0 ≤ Ls) :
    C * (m + E * x) ≤ 60000 * C * (m + E * x) ∧
    6 * Ls * (C * (m * E * x + E * x ^ 2)) ≤ 60000 * C * (m + E * x) ∧
    36 * Ls ^ 2 * (C * (m * E * x ^ 2 + E * x ^ 3)) + 24 * (m * ρ ^ 2) * (C * (m * E * x + E * x ^ 2)) ≤
      60000 * C * (m + E * x) ∧
    216 * Ls ^ 3 * (C * (m * E * x ^ 3 + E * x ^ 4)) +
      432 * (m * ρ ^ 2) * Ls * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤ 60000 * C * (m + E * x) := by
  have hx1 : 0 ≤ E * x := mul_nonneg hE0 hx0
  have hB0 : 0 ≤ m + E * x := by positivity
  have hmE : m * E ≤ m := by nlinarith
  have hEx : m * E + E * x ≤ m + E * x := by linarith
  have hLs2 : Ls ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  have hLs3 : Ls ^ 3 ≤ 27 * ρ ^ 3 := by
    have := pow_le_pow_left₀ hLs0 hLs 3
    nlinarith [this]
  have hρx2 : ρ ^ 2 * x ^ 2 = 4 := by nlinarith
  have hρx3 : ρ ^ 3 * x ^ 3 = 8 := by
    have : ρ ^ 3 * x ^ 3 = (ρ * x) ^ 3 := by ring
    rw [this, hx]; norm_num
  have hs1 : 0 ≤ C * (m + E * x) := by positivity
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · -- order 1
    have e : ρ * (m * E * x + E * x ^ 2) = 2 * (m * E + E * x) := by linear_combination (m * E + E * x) * hx
    have h1 : 6 * Ls * (C * (m * E * x + E * x ^ 2)) ≤ 6 * (3 * ρ) * (C * (m * E * x + E * x ^ 2)) := by
      gcongr
    have h2 : 6 * (3 * ρ) * (C * (m * E * x + E * x ^ 2)) = 18 * C * (ρ * (m * E * x + E * x ^ 2)) := by ring
    rw [e] at h2
    have h3 : 18 * C * (2 * (m * E + E * x)) ≤ 36 * C * (m + E * x) := by
      have := mul_le_mul_of_nonneg_left hEx hC
      nlinarith
    nlinarith [mul_nonneg hC hB0]
  · -- order 2
    have e1 : ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3) = 4 * m * E + 4 * E * x := by
      have : ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3) = m * E * (ρ ^ 2 * x ^ 2) + E * x * (ρ ^ 2 * x ^ 2) := by ring
      rw [this, hρx2]; ring
    have e2 : ρ ^ 2 * (m * E * x + E * x ^ 2) = 2 * m * E * ρ + 4 * E := by
      have : ρ ^ 2 * (m * E * x + E * x ^ 2) = m * E * ρ * (ρ * x) + E * (ρ ^ 2 * x ^ 2) := by ring
      rw [this, hx, hρx2]; ring
    have h1 : 36 * Ls ^ 2 * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤
        36 * (9 * ρ ^ 2) * (C * (m * E * x ^ 2 + E * x ^ 3)) := by gcongr
    have h1' : 36 * (9 * ρ ^ 2) * (C * (m * E * x ^ 2 + E * x ^ 3)) = 324 * C * (ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3)) := by ring
    have h2 : 24 * (m * ρ ^ 2) * (C * (m * E * x + E * x ^ 2)) = 24 * C * m * (ρ ^ 2 * (m * E * x + E * x ^ 2)) := by ring
    rw [e1] at h1'
    rw [e2] at h2
    have h4 : 24 * C * m * (2 * m * E * ρ + 4 * E) ≤ 24 * C * (m * E * 5) := by
      have h5 : 2 * E * m * (m * ρ) ≤ E * m := by
        nlinarith [mul_nonneg (mul_nonneg hE0 hm) (by linarith : 0 ≤ 1 - 2 * (m * ρ))]
      have e : 24 * C * m * (2 * m * E * ρ + 4 * E) = 24 * C * (2 * E * m * (m * ρ) + 4 * m * E) := by ring
      rw [e]
      have : 2 * E * m * (m * ρ) + 4 * m * E ≤ m * E * 5 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [mul_nonneg hC hB0, mul_le_mul_of_nonneg_left hEx hC, mul_nonneg hC hm, mul_nonneg hC hx1,
      mul_nonneg hC (mul_nonneg hm hE0), mul_le_mul_of_nonneg_left hmE hC]
  · -- order 3
    have e1 : ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4) = 8 * m * E + 8 * E * x := by
      have : ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4) = m * E * (ρ ^ 3 * x ^ 3) + E * x * (ρ ^ 3 * x ^ 3) := by ring
      rw [this, hρx3]; ring
    have e2 : ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3) = 4 * m * E * ρ + 8 * E := by
      have : ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3) = m * E * ρ * (ρ ^ 2 * x ^ 2) + E * (ρ ^ 3 * x ^ 3) := by ring
      rw [this, hρx2, hρx3]; ring
    have h1 : 216 * Ls ^ 3 * (C * (m * E * x ^ 3 + E * x ^ 4)) ≤
        216 * (27 * ρ ^ 3) * (C * (m * E * x ^ 3 + E * x ^ 4)) := by gcongr
    have h1' : 216 * (27 * ρ ^ 3) * (C * (m * E * x ^ 3 + E * x ^ 4)) =
        5832 * C * (ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4)) := by ring
    rw [e1] at h1'
    have h2 : 432 * (m * ρ ^ 2) * Ls * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤
        432 * (m * ρ ^ 2) * (3 * ρ) * (C * (m * E * x ^ 2 + E * x ^ 3)) := by gcongr
    have h2' : 432 * (m * ρ ^ 2) * (3 * ρ) * (C * (m * E * x ^ 2 + E * x ^ 3)) =
        1296 * C * m * (ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3)) := by ring
    rw [e2] at h2'
    have h5 : 1296 * C * m * (4 * m * E * ρ + 8 * E) ≤ 1296 * C * (m * E * 10) := by
      have h6 : 4 * E * m * (m * ρ) ≤ 2 * E * m := by
        nlinarith [mul_nonneg (mul_nonneg hE0 hm) (by linarith : 0 ≤ 1 - 2 * (m * ρ))]
      have e : 1296 * C * m * (4 * m * E * ρ + 8 * E) = 1296 * C * (4 * E * m * (m * ρ) + 8 * m * E) := by ring
      rw [e]
      have : 4 * E * m * (m * ρ) + 8 * m * E ≤ m * E * 10 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [mul_nonneg hC hB0, mul_le_mul_of_nonneg_left hEx hC, mul_nonneg hC hm, mul_nonneg hC hx1,
      mul_nonneg hC (mul_nonneg hm hE0), mul_le_mul_of_nonneg_left hmE hC]

end Approx
end EinsteinSmallDiameter
