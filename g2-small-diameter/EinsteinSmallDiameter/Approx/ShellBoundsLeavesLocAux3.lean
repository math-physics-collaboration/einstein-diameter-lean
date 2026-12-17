import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux2

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 3: `sblo_ccs_ball`

`sblo_dil_chart`: a chart `Φ` smooth only on the unit ball is replaced by the globally smooth `Φ ∘ σ`, `σ v = t β(v) v`
(`β` a bump equal to `1` on the unit ball), which agrees with `Φ(t ·)` on the unit ball. `sblo_ccs_ball_aux` applies
`CoreChartSmall` to it at scale `t s` and lets `t = 1 - 1/(n+2) → 1` (`ShellBoundsLeavesLocAux2`).
-/


namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sblo_pullAlt_comp_smul {k : ℕ} (L : E7 →L[ℝ] E7) (t : ℝ) (w : Alt k) :
    pullAlt (L.comp (t • ContinuousLinearMap.id ℝ E7)) w = t ^ k • pullAlt L w := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  simp only [map_smul]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

/-- A dilated, globally smooth copy of a chart that is smooth only on the unit ball. -/
theorem sblo_dil_chart {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (Φ : E7 → M) (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ Φt : E7 → M, ContMDiff 𝓘₇ 𝓘₇ ∞ Φt ∧ (∀ p ∈ ball (0 : E7) 1, Φt p = Φ (t • p)) ∧
      ∀ {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ M ℝ k), ∀ p ∈ ball (0 : E7) 1,
        chartReading Φt om p = t ^ k • chartReading Φ om (t • p) := by
  have hR1 : 1 < (1 + t⁻¹) / 2 := by
    have : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
    linarith
  have htR : t * ((1 + t⁻¹) / 2) < 1 := by
    have : t * ((1 + t⁻¹) / 2) = (t + 1) / 2 := by field_simp
    rw [this]; linarith
  let β : ContDiffBump (0 : E7) := ⟨1, (1 + t⁻¹) / 2, one_pos, hR1⟩
  set σ : E7 → E7 := fun v => (t * β v) • v with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_const.mul β.contDiff).smul contDiff_id
  have hσb : ∀ v, σ v ∈ ball (0 : E7) 1 := by
    intro v
    rw [mem_ball_zero_iff]
    show ‖(t * β v) • v‖ < 1
    by_cases hv : ‖v‖ < (1 + t⁻¹) / 2
    · rw [norm_smul, Real.norm_of_nonneg (by have := β.nonneg (x := v); positivity)]
      calc t * β v * ‖v‖ ≤ t * 1 * ‖v‖ := by
            have := β.le_one (x := v); have := β.nonneg (x := v); gcongr
        _ ≤ t * 1 * ((1 + t⁻¹) / 2) := by gcongr
        _ < 1 := by simpa using htR
    · have : β v = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hv)
      simp [hσ, this]
  have hσeq : ∀ p ∈ ball (0 : E7) 1, σ =ᶠ[𝓝 p] fun v => t • v := by
    intro p hp
    have := β.eventuallyEq_one_of_mem_ball (by simpa using hp)
    filter_upwards [this] with v hv
    simp [hσ, hv]
  refine ⟨Φ ∘ σ, ?_, ?_, ?_⟩
  · exact hΦ.comp_contMDiff (contMDiff_iff_contDiff.2 hσs) hσb
  · intro p hp
    simp [Function.comp, (hσeq p hp).self_of_nhds]
  · intro k om p hp
    have hσp : σ p = t • p := (hσeq p hp).self_of_nhds
    have hmem : t • p ∈ ball (0 : E7) 1 := by rw [← hσp]; exact hσb p
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (σ p) := by
      rw [hσp]
      exact (hΦ.contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hσd : MDifferentiableAt 𝓘₇ 𝓘₇ σ p := (contMDiff_iff_contDiff.2 hσs).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) p hΦd hσd
    have hfd : fderiv ℝ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [(hσeq p hp).fderiv_eq]
      exact ((hasFDerivAt_id p).const_smul t).fderiv
    have hmf : mfderiv 𝓘₇ 𝓘₇ σ p = t • ContinuousLinearMap.id ℝ E7 := by
      rw [mfderiv_eq_fderiv]; exact hfd
    unfold chartReading
    rw [hc, hmf]
    simp only [Function.comp]
    rw [hσp]
    exact sblo_pullAlt_comp_smul _ _ _


section Holder
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sblo_holder_dil_le (f : E7 → F) (j : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    holderENormOn j 0 (ball 0 1) (fun p => f (t • p)) ≤ holderENormOn j 0 (ball 0 1) f := by
  have h := holderENormOn_comp_smul j 0 (c := 1) ht0 f
  have hm : max 1 (t ^ ((j : ℝ) + ((0 : ℝ≥0) : ℝ))) = 1 := by
    rw [max_eq_left]
    simp only [NNReal.coe_zero, add_zero, Real.rpow_natCast]
    exact pow_le_one₀ ht0.le ht1
  rw [hm, ENNReal.ofReal_one, one_mul] at h
  exact h.trans (holderENormOn_mono j 0 (ball_subset_ball (by linarith)) f)

theorem sblo_holder_scale_up (f : E7 → F) (j : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    holderENormOn j 0 (ball 0 t) f ≤
      ENNReal.ofReal (t⁻¹ ^ j) * holderENormOn j 0 (ball 0 1) (fun p => f (t • p)) := by
  have h := holderENormOn_comp_smul j 0 (c := t) (inv_pos.2 ht0) (fun p => f (t • p))
  have e1 : (fun p : E7 => (fun p => f (t • p)) (t⁻¹ • p)) = f := by
    funext p; simp only [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  have hm : max 1 (t⁻¹ ^ ((j : ℝ) + ((0 : ℝ≥0) : ℝ))) = t⁻¹ ^ j := by
    rw [max_eq_right]
    · simp only [NNReal.coe_zero, add_zero, Real.rpow_natCast]
    · simp only [NNReal.coe_zero, add_zero, Real.rpow_natCast]
      exact one_le_pow₀ (one_le_inv₀ ht0 |>.2 ht1)
  rw [e1, hm, inv_mul_cancel₀ ht0.ne'] at h
  exact h

end Holder


variable (I : ConstructionInput)

theorem sblo_ccs_ball_aux {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ} {om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k}
    {j : ℕ} {e : ℝ} (h : CoreChartSmall I K lo hi om j e) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ)
    (hΦ : CoreAdmB I lo hi Φ s A) :
    holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (K A * e) := by
  obtain ⟨hs, hΦs, hreg, hphi, hmet, hpos⟩ := hΦ
  refine sblo_holder_ball_limit _ j _ fun n => ?_
  set t := sbloRad n with ht
  have ht0 : 0 < t := sbloRad_pos n
  have ht1 : t < 1 := sbloRad_lt_one n
  obtain ⟨Φt, hΦt, hΦteq, hread⟩ := sblo_dil_chart Φ hΦs ht0 ht1
  have hmem : ∀ p ∈ ball (0 : E7) 1, t • p ∈ ball (0 : E7) 1 := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  have hts : 0 < t * s := mul_pos ht0 hs
  have hrd : ∀ {k' : ℕ} (om' : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k'), ∀ p ∈ ball (0 : E7) 1,
      (t * s)⁻¹ ^ k' • chartReading Φt om' p = s⁻¹ ^ k' • chartReading Φ om' (t • p) := by
    intro k' om' p hp
    rw [hread om' p hp, smul_smul]
    congr 1
    rw [mul_inv, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
  have hreg' : ∀ p ∈ ball (0 : E7) 1, lo ≤ I.P.gs * I.AH.r (Φt p).1.2 ∧ I.P.gs * I.AH.r (Φt p).1.2 ≤ hi ∧
      t * s ≤ max I.P.gs (I.P.gs * I.AH.r (Φt p).1.2) := by
    intro p hp
    rw [hΦteq p hp]
    obtain ⟨a, b, c⟩ := hreg (t • p) (hmem p hp)
    exact ⟨a, b, le_trans (mul_le_of_le_one_left hs.le ht1.le) c⟩
  have hphi' : holderENormOn 3 0 (ball 0 1) (fun p ↦ (t * s)⁻¹ ^ 3 • chartReading Φt (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A := by
    have e : holderENormOn 3 0 (ball 0 1) (fun p ↦ (t * s)⁻¹ ^ 3 • chartReading Φt (phiProd I.P I.AH) p) =
        holderENormOn 3 0 (ball 0 1)
          (fun p ↦ (fun q ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) q) (t • p)) :=
      sblo_holder_congr isOpen_ball (fun p hp => hrd (phiProd I.P I.AH) p hp) 3
    rw [e]
    have h1 := sblo_holder_dil_le (F := Alt 3) (fun q ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) q) 3 ht0 ht1.le
    exact h1.trans hphi
  have hmet' : ∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame ((t * s)⁻¹ ^ 3 • chartReading Φt (phiProd I.P I.AH) p) v‖ ^ 2 := by
    intro p hp v
    rw [hrd (phiProd I.P I.AH) p hp]
    exact hmet (t • p) (hmem p hp) v
  have hpos' : ∀ p ∈ ball (0 : E7) 1, IsPositive ((t * s)⁻¹ ^ 3 • chartReading Φt (phiProd I.P I.AH) p) := by
    intro p hp
    rw [hrd (phiProd I.P I.AH) p hp]
    exact hpos (t • p) (hmem p hp)
  have key := h Φt (t * s) A hts hΦt hreg' hphi' hmet' hpos'
  have e2 : holderENormOn j 0 (ball 0 1) (fun p ↦ (t * s)⁻¹ ^ k • chartReading Φt om p) =
      holderENormOn j 0 (ball 0 1) (fun p ↦ (fun q ↦ s⁻¹ ^ k • chartReading Φ om q) (t • p)) :=
    sblo_holder_congr isOpen_ball (fun p hp => hrd om p hp) j
  rw [e2] at key
  have h3 := sblo_holder_scale_up (F := Alt k) (fun q ↦ s⁻¹ ^ k • chartReading Φ om q) j ht0 ht1.le
  exact h3.trans (mul_le_mul' le_rfl key)

end Approx
end EinsteinSmallDiameter
