import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1

/-!
# The Θ lemma for the bulk: the algebraic function `𝒜` of the bulk torsion proposition

`stdForm c` is positive near `c = 1`, `𝒜 = aStd` is smooth there, `𝒜(1) = 0`, `|𝒜(c)| ≤ K|c − 1|`,
`‖D𝒜‖, ‖D²𝒜‖ ≤ K`, and the metric of `stdForm c` is uniformly equivalent to the Euclidean one.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem stdForm_one : stdForm (fun _ ↦ 1) = stdPhi := by simp [stdForm]

theorem contDiff_stdForm : ContDiff ℝ ∞ stdForm := by
  unfold stdForm
  refine contDiff_const.add (ContDiff.sum fun F _ ↦ ?_)
  have h : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦ c F - 1) :=
    (contDiff_pi.mp contDiff_id F).sub contDiff_const
  exact h.smul contDiff_const

theorem isPositive_stdForm_one : IsPositive (stdForm (fun _ ↦ 1)) := by
  rw [stdForm_one]
  exact ⟨ContinuousLinearEquiv.refl ℝ E7, by
    have := pullAlt_id (k := 3) stdPhi
    exact this.symm⟩

theorem aStd_one : aStd (fun _ ↦ 1) = 0 := by
  have h : Theta stdPhi = stdPsi := by
    have := Theta_eq_pullAlt (ContinuousLinearEquiv.refl ℝ E7)
    simpa [pullAlt_id] using this
  simp [aStd, stdForm_one, h]

/-- The open set where `stdForm c` is positive contains a ball around `1`. -/
theorem exists_ball_positive : ∃ δ > 0, ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) := by
  have hU : IsOpen {c : Fin 4 → ℝ | IsPositive (stdForm c)} :=
    isOpen_setOf_isPositive.preimage contDiff_stdForm.continuous
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU (fun _ ↦ 1) isPositive_stdForm_one
  exact ⟨δ, hδ, hb⟩

theorem contDiffOn_aStd {δ : ℝ} (hpos : ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c)) :
    ContDiffOn ℝ ∞ aStd (Metric.ball (1 : Fin 4 → ℝ) δ) := by
  have h1 : ContDiffOn ℝ ∞ (Theta ∘ stdForm) (Metric.ball (1 : Fin 4 → ℝ) δ) :=
    contDiffOn_Theta.comp contDiff_stdForm.contDiffOn (fun c hc ↦ hpos c hc)
  have h2 : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦
      (((2 : ℝ) * ∑ F, (c F - 1)) • e4s 2 3 4 5)) := by
    have hs : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦ (2 : ℝ) * ∑ F, (c F - 1)) :=
      contDiff_const.mul (ContDiff.sum fun F _ ↦
        ((contDiff_pi.mp contDiff_id F).sub contDiff_const : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦ c F - 1)))
    exact hs.smul (contDiff_const (c := e4s 2 3 4 5))
  unfold aStd
  exact ((h1.sub contDiffOn_const).const_smul (2 : ℝ)).sub h2.contDiffOn

/-- **The Θ lemma for the bulk.** -/
theorem bt_aStd_bound :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ContDiffOn ℝ ∞ aStd (Metric.ball (1 : Fin 4 → ℝ) δ) ∧
      ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, IsPositive (stdForm c) ∧ ‖aStd c‖ ≤ K * ‖c - 1‖ ∧
        ‖fderiv ℝ aStd c‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 aStd c‖ ≤ K := by
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_ball_positive
  have hsm := contDiffOn_aStd hpos
  have hopen : IsOpen (Metric.ball (1 : Fin 4 → ℝ) δ₁) := Metric.isOpen_ball
  set δ := δ₁ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hsub : Metric.closedBall (1 : Fin 4 → ℝ) δ ⊆ Metric.ball (1 : Fin 4 → ℝ) δ₁ :=
    Metric.closedBall_subset_ball (by rw [hδ]; linarith)
  have hcpt : IsCompact (Metric.closedBall (1 : Fin 4 → ℝ) δ) := isCompact_closedBall _ _
  have hc1 : ContinuousOn (iteratedFDeriv ℝ 1 aStd) (Metric.ball (1 : Fin 4 → ℝ) δ₁) := by
    have := hsm.continuousOn_iteratedFDerivWithin (m := 1) (by simp) hopen.uniqueDiffOn
    exact this.congr (fun x hx ↦ (iteratedFDerivWithin_of_isOpen 1 hopen hx).symm)
  have hnorm1 : ∀ x : Fin 4 → ℝ, ‖fderiv ℝ aStd x‖ = ‖iteratedFDeriv ℝ 1 aStd x‖ := by
    intro x
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := aStd) (x := x) (n := 0)
    simp only [norm_iteratedFDeriv_zero] at this
    exact this
  have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 aStd) (Metric.ball (1 : Fin 4 → ℝ) δ₁) := by
    have := hsm.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hopen.uniqueDiffOn
    exact this.congr (fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hopen hx).symm)
  obtain ⟨K₁, hK₁⟩ := hcpt.exists_bound_of_continuousOn (hc1.norm.mono hsub)
  obtain ⟨K₂, hK₂⟩ := hcpt.exists_bound_of_continuousOn (hc2.norm.mono hsub)
  set K := max (max K₁ K₂) 0 with hK
  have hKK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hb1 : ∀ x ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, ‖fderiv ℝ aStd x‖ ≤ K := by
    intro x hx
    rw [hnorm1]
    have := hK₁ x hx
    rw [norm_norm] at this
    exact this.trans hKK₁
  have hb2 : ∀ x ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, ‖iteratedFDeriv ℝ 2 aStd x‖ ≤ K := by
    intro x hx
    have := hK₂ x hx
    rw [norm_norm] at this
    exact this.trans hKK₂
  refine ⟨δ, K, hδpos, le_max_right _ _,
    hsm.mono (Metric.ball_subset_ball (by rw [hδ]; linarith)), ?_⟩
  intro c hc
  have hcb : c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.ball_subset_closedBall hc
  have hcK : c ∈ Metric.ball (1 : Fin 4 → ℝ) δ₁ := hsub hcb
  refine ⟨hpos c hcK, ?_, hb1 c hcb, hb2 c hcb⟩
  -- mean value inequality from `aStd 1 = 0`
  have hconv : Convex ℝ (Metric.closedBall (1 : Fin 4 → ℝ) δ) := convex_closedBall _ _
  have hd : ∀ x ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ, HasFDerivAt aStd (fderiv ℝ aStd x) x := by
    intro x hx
    exact ((hsm.contDiffAt (hopen.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt
  have h1mem : (1 : Fin 4 → ℝ) ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.mem_closedBall_self hδpos.le
  have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ (hd x hx).differentiableAt)
    hb1 h1mem hcb
  have h1 : (1 : Fin 4 → ℝ) = fun _ ↦ 1 := rfl
  rw [h1, aStd_one, sub_zero] at this
  simpa [h1, norm_sub_rev] using this

theorem formNorm_smul_right_aux {k : ℕ} (w : Alt 3) (s : ℝ) (η : Alt k) :
    formNorm w (s • η) = |s| * formNorm w η := by
  unfold formNorm
  have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (s • η) =
      s • pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η := by
    ext v; simp [pullAlt]
  rw [this, norm_smul, Real.norm_eq_abs]

/-- **Uniform metric equivalence.** `formNorm (φ(c)) η ≤ K‖η‖` for `c` near `1` (compactness of
`closedBall × closedBall` and continuity of `(w, η) ↦ formNorm w η` on positive forms). -/
theorem bt_stdForm_formNorm_le :
    ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ c ∈ Metric.ball (1 : Fin 4 → ℝ) δ, ∀ η : Alt 4,
      formNorm (stdForm c) η ≤ K * ‖η‖ := by
  obtain ⟨δ₁, hδ₁, hpos⟩ := exists_ball_positive
  set δ := δ₁ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hsub : Metric.closedBall (1 : Fin 4 → ℝ) δ ⊆ Metric.ball (1 : Fin 4 → ℝ) δ₁ :=
    Metric.closedBall_subset_ball (by rw [hδ]; linarith)
  have hcpt : IsCompact (Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt 4) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : (Fin 4 → ℝ) × Alt 4 ↦ formNorm (stdForm q.1) q.2)
      (Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt 4) 1) := by
    have h := (bfA_continuousOn_formNorm (k := 4)).comp
      (g := fun p : Alt 3 × Alt 4 × Alt 4 ↦ formNorm p.1 p.2.1)
      (f := fun q : (Fin 4 → ℝ) × Alt 4 ↦ (stdForm q.1, q.2, q.2))
      (s := Metric.closedBall (1 : Fin 4 → ℝ) δ ×ˢ Metric.closedBall (0 : Alt 4) 1)
      ((contDiff_stdForm.continuous.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_snd)).continuousOn
      (fun q hq ↦ hpos q.1 (hsub (Set.mem_prod.mp hq).1))
    exact h
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨δ, max K 0, hδpos, le_max_right _ _, fun c hc η ↦ ?_⟩
  have hcb : c ∈ Metric.closedBall (1 : Fin 4 → ℝ) δ := Metric.ball_subset_closedBall hc
  by_cases hη : η = 0
  · subst hη
    have := formNorm_smul_right_aux (stdForm c) 0 (0 : Alt 4)
    simp at this ⊢
    exact this.le
  · have hn : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have h1 := hK (c, ‖η‖⁻¹ • η) ⟨hcb, by
      simp [norm_smul, hn.ne']⟩
    have h2 := formNorm_smul_right_aux (stdForm c) ‖η‖ (‖η‖⁻¹ • η)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, abs_of_pos hn] at h2
    have h3 : ‖η‖ * formNorm (stdForm c) (‖η‖⁻¹ • η) ≤ ‖η‖ * K := by
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      have h1' : formNorm (stdForm c) (‖η‖⁻¹ • η) ≤ K := by
        have := le_abs_self (formNorm (stdForm c) (‖η‖⁻¹ • η))
        simpa [Real.norm_eq_abs] using this.trans h1
      exact h1'
    calc formNorm (stdForm c) η = ‖η‖ * formNorm (stdForm c) (‖η‖⁻¹ • η) := h2
      _ ≤ ‖η‖ * K := h3
      _ ≤ max K 0 * ‖η‖ := by nlinarith [le_max_left K 0, norm_nonneg η]

end BulkTorsion
end Approx
end EinsteinSmallDiameter
