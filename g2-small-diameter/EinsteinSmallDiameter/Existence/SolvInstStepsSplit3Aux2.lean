import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux11

/-!
# Helpers (2): the assembly of `step3_estimate` over abstract normed spaces
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

/-- From `‖ζ‖ ≤ C‖⋆Pζ‖ + ‖Rc p‖` and compactness of `⋆P - A` to the estimate for `A`. -/
theorem est_assemble {E H3 H4 Hs G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H3] [NormedSpace ℝ H3] [NormedAddCommGroup H4] [NormedSpace ℝ H4]
    [NormedAddCommGroup Hs] [NormedSpace ℝ Hs] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (z : E →L[ℝ] H3) (g : E →L[ℝ] H4) (s : E →L[ℝ] H3) (A : E →L[ℝ] Hs) (sub : Hs →L[ℝ] H3)
    (hsub : ∀ x, ‖sub x‖ = ‖x‖) (S : H4 →L[ℝ] H3) (hS : ∀ u, ‖S u‖ = ‖u‖)
    (T : H3 →L[ℝ] H4) (τ : ℝ) (hs : ∀ p, s p = S (g p - τ • T (z p)))
    (hnorm : ∀ p, ‖p‖ ≤ ‖z p‖ + ‖g p‖)
    (hK : IsCompactOperator (s - sub.comp A)) (Rc : E →L[ℝ] G) (C : ℝ) (hRc : IsCompactOperator Rc)
    (hR : ∀ p, ‖z p‖ ≤ C * ‖s p‖ + ‖Rc p‖) :
    ∃ (G' : Type) (_ : NormedAddCommGroup G') (_ : NormedSpace ℝ G') (KA : E →L[ℝ] G') (CA : ℝ),
      IsCompactOperator KA ∧ ∀ p, ‖p‖ ≤ CA * ‖A p‖ + ‖KA p‖ := by
  set K1 : E →L[ℝ] H3 := s - sub.comp A with hK1
  set M : ℝ := |τ| * ‖T‖ with hM
  have hM0 : 0 ≤ M := by positivity
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set a : ℝ := (1 + M) * C' + 1 with ha
  set b : ℝ := 1 + M with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hg : ∀ p, ‖g p‖ ≤ ‖s p‖ + M * ‖z p‖ := by
    intro p
    have h1 : ‖g p - τ • T (z p)‖ = ‖s p‖ := by rw [hs p, hS]
    have h2 : ‖τ • T (z p)‖ ≤ M * ‖z p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hM, mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (abs_nonneg _)
    calc ‖g p‖ = ‖(g p - τ • T (z p)) + τ • T (z p)‖ := by rw [sub_add_cancel]
      _ ≤ ‖g p - τ • T (z p)‖ + ‖τ • T (z p)‖ := norm_add_le _ _
      _ ≤ ‖s p‖ + M * ‖z p‖ := by rw [h1]; gcongr
  have hsA : ∀ p, ‖s p‖ ≤ ‖A p‖ + ‖K1 p‖ := by
    intro p
    have : s p = sub (A p) + K1 p := by simp [hK1]
    rw [this]
    calc ‖sub (A p) + K1 p‖ ≤ ‖sub (A p)‖ + ‖K1 p‖ := norm_add_le _ _
      _ = ‖A p‖ + ‖K1 p‖ := by rw [hsub]
  have hmain : ∀ p, ‖p‖ ≤ a * ‖A p‖ + a * ‖K1 p‖ + b * ‖Rc p‖ := by
    intro p
    have hz : ‖z p‖ ≤ C' * (‖A p‖ + ‖K1 p‖) + ‖Rc p‖ := by
      refine (hR p).trans ?_
      have := hsA p
      have h3 : C * ‖s p‖ ≤ C' * ‖s p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have h4 : C' * ‖s p‖ ≤ C' * (‖A p‖ + ‖K1 p‖) := mul_le_mul_of_nonneg_left this hC'0
      linarith
    have h5 : ‖p‖ ≤ b * ‖z p‖ + ‖s p‖ := by
      have := hnorm p
      have := hg p
      rw [hb]; nlinarith [norm_nonneg (z p), norm_nonneg (g p), norm_nonneg (s p)]
    have h6 := hsA p
    have h7 : b * ‖z p‖ ≤ b * (C' * (‖A p‖ + ‖K1 p‖) + ‖Rc p‖) := mul_le_mul_of_nonneg_left hz hb0
    have h8 : a * ‖A p‖ + a * ‖K1 p‖ + b * ‖Rc p‖ =
        b * (C' * (‖A p‖ + ‖K1 p‖) + ‖Rc p‖) + (‖A p‖ + ‖K1 p‖) := by
      rw [ha]; ring
    rw [h8]
    linarith
  refine ⟨H3 × G, inferInstance, inferInstance, ((2 * a) • K1).prod ((2 * b) • Rc), a, ?_, fun p => ?_⟩
  · have h1 : IsCompactOperator ((2 * a) • K1) := hK.smul _
    have h2 : IsCompactOperator ((2 * b) • Rc) := hRc.smul _
    exact grpD_compact_prod h1 h2
  · have e1 : ‖((2 * a) • K1) p‖ = 2 * a * ‖K1 p‖ := by
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e2 : ‖((2 * b) • Rc) p‖ = 2 * b * ‖Rc p‖ := by
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hk : ‖(((2 * a) • K1).prod ((2 * b) • Rc)) p‖ =
        max (2 * a * ‖K1 p‖) (2 * b * ‖Rc p‖) := by
      show ‖(((2 * a) • K1) p, ((2 * b) • Rc) p)‖ = _
      rw [Prod.norm_def, e1, e2]
    have := hmain p
    rw [hk]
    have l1 := le_max_left (2 * a * ‖K1 p‖) (2 * b * ‖Rc p‖)
    have l2 := le_max_right (2 * a * ‖K1 p‖) (2 * b * ‖Rc p‖)
    linarith

end GrpE
end Existence
end EinsteinSmallDiameter
