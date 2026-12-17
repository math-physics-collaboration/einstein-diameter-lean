import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC2

/-!
# Helpers of `BlowupReadings.lean` (C, 4): compatibility of two readings at a point

`brc_compat_point`: if `f_v = G(Dτ) (g ∘ τ)` on a ball (`G` smooth operator-valued with `G 1 = 1`,
e.g. `brcG k`), `τ` is `ε`-close to the identity in `C²` and `g` has `C^{1,α}` data on the ball, then
`f_v` and `g` differ at the centre by `≤ X (3L+2)(ε + ε^α)` in `C¹`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local constant of a smooth operator-valued `G`. -/
def BrcLocal (G : (E7 →L[ℝ] E7) → (F →L[ℝ] F)) (L : ℝ) : Prop :=
  (∀ A : E7 →L[ℝ] E7, ‖A - 1‖ ≤ 1 → ‖G A - 1‖ ≤ L * ‖A - 1‖) ∧
    (∀ A : E7 →L[ℝ] E7, ‖A - 1‖ ≤ 1 → ‖fderiv ℝ G A‖ ≤ L)

/-- Lipschitz and derivative bounds on the unit ball around a point for a `C¹` map on a finite-dimensional space. -/
theorem brc_local_generic {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {G : F₁ → F₂}
    (hG : ContDiff ℝ 1 G) (A₀ : F₁) : ∃ L : ℝ, 0 ≤ L ∧
    (∀ A : F₁, ‖A - A₀‖ ≤ 1 → ‖G A - G A₀‖ ≤ L * ‖A - A₀‖) ∧
    (∀ A : F₁, ‖A - A₀‖ ≤ 1 → ‖fderiv ℝ G A‖ ≤ L) := by
  have : ProperSpace F₁ := FiniteDimensional.proper_real F₁
  have hc : IsCompact (closedBall A₀ 1) := isCompact_closedBall _ _
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL A₀ (mem_closedBall_self zero_le_one))
  refine ⟨L, hL0, fun A hA => ?_, fun A hA => ?_⟩
  · exact (convex_closedBall A₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y hy => hL y hy) (mem_closedBall_self zero_le_one)
      (mem_closedBall.2 (by rwa [dist_eq_norm]))
  · exact hL A (mem_closedBall.2 (by rwa [dist_eq_norm]))

/-- `BrcLocal` for a smooth `G` with `G 1 = 1`. -/
theorem brc_local_of_smooth {G : (E7 →L[ℝ] E7) → (F →L[ℝ] F)} (hG : ContDiff ℝ 1 G)
    (h1 : G 1 = 1) : ∃ L : ℝ, 0 ≤ L ∧ BrcLocal G L := by
  obtain ⟨L, hL0, h2, h3⟩ := brc_local_generic hG (1 : E7 →L[ℝ] E7)
  exact ⟨L, hL0, fun A hA => by simpa [h1] using h2 A hA, h3⟩

/-- `brcG k 1 = 1`. -/
theorem brcG_one (k : ℕ) : brcG k (1 : E7 →L[ℝ] E7) = 1 := by
  ext w v; rfl

/-- `BrcLocal` for `brcG k`. -/
theorem brcG_local (k : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ BrcLocal (F := Alt k) (brcG k) L :=
  brc_local_of_smooth (F := Alt k) ((brcG_contDiff k).of_le (by simp)) (brcG_one k)


/-- Comparison of `f_v = G(Dτ)(g∘τ)` and `g` at the centre of a ball (see the header). -/
theorem brc_compat_point {G : (E7 →L[ℝ] E7) → (F →L[ℝ] F)} (hG : ContDiff ℝ 1 G) {L : ℝ}
    (hL0 : 0 ≤ L) (hLG : BrcLocal G L) {α : ℝ≥0} {g fv : E7 → F} {τ : E7 → E7} {p : E7}
    {ρ ε X : ℝ} (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεr : ε < ρ) (hX : 0 ≤ X)
    (hgd : ∀ q ∈ ball p ρ, DifferentiableAt ℝ g q) (hgb : BrcData α g (ball p ρ) X)
    (hτ2 : ContDiffOn ℝ 2 τ (ball p ρ)) (hτ0 : ∀ q ∈ ball p ρ, ‖τ q - q‖ ≤ ε)
    (hτ1 : ‖fderiv ℝ τ p - 1‖ ≤ ε) (hτ2' : ‖fderiv ℝ (fderiv ℝ τ) p‖ ≤ ε)
    (hfv : ∀ q ∈ ball p ρ, fv q = G (fderiv ℝ τ q) (g (τ q))) :
    ‖fv p - g p‖ ≤ X * (3 * L + 2) * (ε + ε ^ (α : ℝ)) ∧
      ‖fderiv ℝ fv p - fderiv ℝ g p‖ ≤ X * (3 * L + 2) * (ε + ε ^ (α : ℝ)) := by
  have hp : p ∈ ball p ρ := mem_ball_self hρ
  set y := τ p with hy
  set A := fderiv ℝ τ p with hA
  have hyb : y ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hτ0 p hp) hεr
  have hεα : 0 ≤ ε ^ (α : ℝ) := Real.rpow_nonneg hε0 _
  have hGA : ‖G A - 1‖ ≤ L * ε := by
    refine (hLG.1 A (hτ1.trans hε1)).trans ?_
    exact mul_le_mul_of_nonneg_left hτ1 hL0
  have hAn : ‖A‖ ≤ 2 := by
    have : ‖A‖ ≤ ‖(1 : E7 →L[ℝ] E7)‖ + ‖A - 1‖ := by
      calc ‖A‖ = ‖(1 : E7 →L[ℝ] E7) + (A - 1)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h1 : ‖(1 : E7 →L[ℝ] E7)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hgy := (hgb.1 y hyb)
  have hgp := (hgb.1 p hp)
  -- value
  have hval : ‖fv p - g p‖ ≤ X * (3 * L + 2) * (ε + ε ^ (α : ℝ)) := by
    have hfp : fv p = G A (g y) := hfv p hp
    have h1 : ‖(G A - 1) (g y)‖ ≤ L * ε * X :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hGA hgy.1 (norm_nonneg _) (by positivity))
    have h2 : ‖g y - g p‖ ≤ X * ε := by
      have := (convex_ball p ρ).norm_image_sub_le_of_norm_fderiv_le hgd
        (fun q hq => (hgb.1 q hq).2) hp hyb
      calc ‖g y - g p‖ ≤ X * ‖y - p‖ := this
        _ ≤ X * ε := mul_le_mul_of_nonneg_left (hτ0 p hp) hX
    have h3 : fv p - g p = (G A - 1) (g y) + (g y - g p) := by
      rw [hfp]; simp
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_nonneg hX hL0, mul_nonneg hX hε0, mul_nonneg hX hεα, mul_nonneg (mul_nonneg hX hL0) hε0]
  refine ⟨hval, ?_⟩
  -- derivative
  have hDτ1 : ContDiffOn ℝ 1 (fderiv ℝ τ) (ball p ρ) :=
    hτ2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hDτd : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (hDτ1.differentiableOn one_ne_zero p hp).differentiableAt (isOpen_ball.mem_nhds hp)
  have hτd : DifferentiableAt ℝ τ p :=
    ((hτ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_ball.mem_nhds hp)
  have hGd : DifferentiableAt ℝ G A := (hG.differentiable (by simp)) A
  have hT : HasFDerivAt (fun q => G (fderiv ℝ τ q))
      ((fderiv ℝ G A).comp (fderiv ℝ (fderiv ℝ τ) p)) p :=
    hGd.hasFDerivAt.comp p hDτd.hasFDerivAt
  have hgτ : HasFDerivAt (fun q => g (τ q)) ((fderiv ℝ g y).comp A) p :=
    (hgd y hyb).hasFDerivAt.comp p hτd.hasFDerivAt
  have hP := hT.clm_apply hgτ
  have hev : fv =ᶠ[nhds p] fun q => G (fderiv ℝ τ q) (g (τ q)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) hfv
  rw [hev.fderiv_eq, hP.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hkey : ((G A).comp ((fderiv ℝ g y).comp A) +
        ((fderiv ℝ G A).comp (fderiv ℝ (fderiv ℝ τ) p)).flip (g y) - fderiv ℝ g p) h =
      (G A - 1) (fderiv ℝ g y (A h)) + (fderiv ℝ g y - fderiv ℝ g p) (A h) +
        fderiv ℝ g p ((A - 1) h) + (fderiv ℝ G A (fderiv ℝ (fderiv ℝ τ) p h)) (g y) := by
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, one_apply_eq_self,
      map_sub]
    abel
  rw [hkey]
  have hDg : ‖fderiv ℝ g y - fderiv ℝ g p‖ ≤ X * ε ^ (α : ℝ) := by
    have := brc_holderOnWith_dist_le hgb.2 hyb hp
    rw [dist_eq_norm, Real.coe_toNNReal _ hX] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hX)
    refine Real.rpow_le_rpow dist_nonneg ?_ (by positivity)
    rw [dist_eq_norm]; exact hτ0 p hp
  have hAh : ‖A h‖ ≤ 2 * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  have t1 : ‖(G A - 1) (fderiv ℝ g y (A h))‖ ≤ L * ε * (X * (2 * ‖h‖)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul hGA ?_ (norm_nonneg _) (by positivity)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgy.2 hAh (norm_nonneg _) hX)
  have t2 : ‖(fderiv ℝ g y - fderiv ℝ g p) (A h)‖ ≤ X * ε ^ (α : ℝ) * (2 * ‖h‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDg hAh (norm_nonneg _) (by positivity))
  have t3 : ‖fderiv ℝ g p ((A - 1) h)‖ ≤ X * (ε * ‖h‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgp.2 ?_ (norm_nonneg _) hX)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hτ1 (norm_nonneg _))
  have t4 : ‖(fderiv ℝ G A (fderiv ℝ (fderiv ℝ τ) p h)) (g y)‖ ≤ L * (ε * ‖h‖) * X := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hgy.1 (norm_nonneg _) (by positivity))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hLG.2 A (hτ1.trans hε1)) ?_ (norm_nonneg _) hL0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hτ2' (norm_nonneg _))
  have hn := norm_nonneg h
  calc _ ≤ ‖(G A - 1) (fderiv ℝ g y (A h))‖ + ‖(fderiv ℝ g y - fderiv ℝ g p) (A h)‖ +
        ‖fderiv ℝ g p ((A - 1) h)‖ + ‖(fderiv ℝ G A (fderiv ℝ (fderiv ℝ τ) p h)) (g y)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ L * ε * (X * (2 * ‖h‖)) + X * ε ^ (α : ℝ) * (2 * ‖h‖) + X * (ε * ‖h‖) + L * (ε * ‖h‖) * X :=
        by gcongr
    _ ≤ _ := by
        have e1 := mul_nonneg (mul_nonneg hX hL0) (mul_nonneg hε0 hn)
        have e2 := mul_nonneg (mul_nonneg hX hεα) hn
        have e3 := mul_nonneg (mul_nonneg hX hε0) hn
        nlinarith

end Existence
end EinsteinSmallDiameter
