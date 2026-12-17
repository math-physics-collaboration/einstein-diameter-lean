import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB4
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB3

/-!
# Helpers for `phi1Of_norm`: the adapted frame of `φ_prod` and operator-norm bounds of the pulled-back forms.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil CoreFrame

theorem cc_adapt_norm_sq (Y : CoreY) (p : E3 × Y.ah.Y) (a : E3) (w' : TangentSpace 𝓘(ℝ, E4) p.2) :
    ‖adaptedMap Y p (e37 (a, w'))‖ ^ 2 = ‖a‖ ^ 2 + ‖w'‖ ^ 2 := by
  refine (EuclideanSpace.norm_sq_eq _).trans ?_
  simp only [Fin.sum_univ_seven, adaptedMap_apply, adaptedFun, E7.ofFun, adaptedCoords, signN, permN,
    ContinuousLinearEquiv.symm_apply_apply]
  have hP := (adaptedBasis Y p.2).sum_sq_norm_inner_right w'
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hP
  have h1 : ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  rw [← hP, h1]
  simp [Matrix.cons_val, Fin.isValue]
  ring

theorem cc_sq_le {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : x ^ 2 = A ^ 2 + B ^ 2) :
    A ≤ x ∧ B ≤ x :=
  ⟨by nlinarith [sq_nonneg B, sq_nonneg (A - x), sq_nonneg (A + x)],
   by nlinarith [sq_nonneg A, sq_nonneg (B - x), sq_nonneg (B + x)]⟩

theorem cc_adapt_symm_bounds (Y : CoreY) (p : E3 × Y.ah.Y) (u : E7) (a : E3)
    (w' : TangentSpace 𝓘(ℝ, E4) p.2) (h : e37 (a, w') = (adaptedMap Y p).symm u) :
    ‖a‖ ≤ ‖u‖ ∧ ‖w'‖ ≤ ‖u‖ := by
  have h2 := cc_adapt_norm_sq Y p a w'
  rw [h, ContinuousLinearEquiv.apply_symm_apply] at h2
  exact cc_sq_le (norm_nonneg u) (norm_nonneg _) (norm_nonneg _) h2

section FrameF

variable (P : Params) (Y : CoreY)

/-- The inverse of the adapted frame of `φ_prod` at `q`: `F = (Ξ_p ∘ M_q)⁻¹`. -/
noncomputable def ccF (q : CoreCover P Y.ah) : E7 →L[ℝ] E7 :=
  (((ccpM P Y q).trans (adaptedMap Y q.1)).symm : E7 ≃L[ℝ] E7)

theorem cc_MF (q : CoreCover P Y.ah) (u : E7) :
    ccpM P Y q (ccF P Y q u) = (adaptedMap Y q.1).symm u := by
  have h := ((ccpM P Y q).trans (adaptedMap Y q.1)).apply_symm_apply u
  have h' : adaptedMap Y q.1 (ccpM P Y q (ccF P Y q u)) = u := h
  exact ((adaptedMap Y q.1).symm_apply_eq.2 h'.symm).symm

theorem cc_lam_F (i : Fin 3) (q : CoreCover P Y.ah) (u : E7) :
    |lam P Y.ah i q ![ccF P Y q u]| ≤ ‖u‖ := by
  rw [ccp_lam_apply]
  have h1 := cc_MF P Y q u
  rw [ccpM_apply] at h1
  have h2 := cc_adapt_symm_bounds Y q.1 u _ _ h1
  refine le_trans ?_ h2.1
  have := PiLp.norm_apply_le (ccpLam P q.1.1 (e37.symm (ccF P Y q u)).1) i
  rwa [Real.norm_eq_abs] at this

theorem cc_snd_F (q : CoreCover P Y.ah) (u : E7) (w : TangentSpace 𝓘(ℝ, E4) q.1.2)
    (hw : w = (e37.symm (ccF P Y q u)).2) : ‖w‖ * P.gs ≤ ‖u‖ := by
  have h1 := cc_MF P Y q u
  rw [ccpM_apply] at h1
  have h2 := cc_adapt_symm_bounds Y q.1 u _ (P.gs • w) (by rw [hw]; exact h1)
  have h3 : ‖P.gs • w‖ = P.gs * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.gs_pos]
  linarith [h2.2]

theorem cc_yForm_opNorm_le {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) Y.ah.Y ℝ k) (q : CoreCover P Y.ah) :
    ‖(atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P Y.ah ↦ q.1.2) om) q).compContinuousLinearMap
        (ccF P Y q)‖ ≤ ‖om q.1.2‖ * (1 / P.gs) ^ k := by
  have hg := P.gs_pos
  refine (ContinuousAlternatingMap.opNorm_le_iff (by positivity)).2 fun m => ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin k → TangentSpace 𝓘(ℝ, E4) q.1.2,
      ∀ j, w j = (e37.symm (ccF P Y q (m j))).2 := ⟨fun j => (e37.symm (ccF P Y q (m j))).2, fun j => rfl⟩
  have e : (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P Y.ah ↦ q.1.2) om) q).compContinuousLinearMap
        (ccF P Y q) m = om q.1.2 w := by
    refine (TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E4)) (fun q : CoreCover P Y.ah ↦ q.1.2) om q
      (fun j => ccF P Y q (m j))).trans ?_
    congr 1
    funext j
    rw [hw j]
    exact ccp_mfderiv_snd P Y q _
  rw [e]
  refine (ContinuousAlternatingMap.le_opNorm (om q.1.2) w).trans ?_
  have hprod : ∏ j : Fin k, ‖w j‖ ≤ ∏ j : Fin k, (‖m j‖ * (1 / P.gs)) := by
    refine Finset.prod_le_prod₀ (h0 := fun j _ => norm_nonneg _) (h1 := fun j _ => ?_)
    have := cc_snd_F P Y q (m j) (w j) (hw j)
    rw [mul_one_div, le_div_iff₀ hg]
    exact this
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc ‖om q.1.2‖ * ∏ j : Fin k, ‖w j‖
      ≤ ‖om q.1.2‖ * ((∏ j : Fin k, ‖m j‖) * (1 / P.gs) ^ k) := by
        gcongr
    _ = ‖om q.1.2‖ * (1 / P.gs) ^ k * ∏ j : Fin k, ‖m j‖ := by ring

theorem cc_lam_opNorm_le (i : Fin 3) (q : CoreCover P Y.ah) :
    ‖(lam P Y.ah i q).compContinuousLinearMap (ccF P Y q)‖ ≤ 1 := by
  refine (ContinuousAlternatingMap.opNorm_le_iff zero_le_one).2 fun m => ?_
  have e : (lam P Y.ah i q).compContinuousLinearMap (ccF P Y q) m = lam P Y.ah i q ![ccF P Y q (m 0)] := by
    show lam P Y.ah i q (fun j => ccF P Y q (m j)) = _
    congr 1
    funext j; fin_cases j; rfl
  rw [e, Real.norm_eq_abs, Fin.prod_univ_one, one_mul]
  exact cc_lam_F P Y i q (m 0)

theorem cc_formNorm_phiProd {k : ℕ} (q : CoreCover P Y.ah) (η : Alt k) :
    formNorm (atPoint (phiProd P Y.ah) q) η = ‖η.compContinuousLinearMap (ccF P Y q)‖ := by
  have h1 := ccp_phiProd_eq P Y q
  have h2 : atPoint (phiN Y) q.1 = pullAlt (adaptedMap Y q.1 : E7 →L[ℝ] E7) stdPhi :=
    phiN_eq_pullAlt_adaptedMap Y q.1
  have h3 : atPoint (phiProd P Y.ah) q =
      pullAlt (((ccpM P Y q).trans (adaptedMap Y q.1) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [h1, h2, ← pullAlt_comp]
    rfl
  rw [h3, formNorm_eq]
  rfl

theorem cc_phi1Alt_norm (gs : ℝ) (hgs : 0 ≤ gs) (A1 A2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (Ψ : E7 [⋀^Fin 3]→L[ℝ] ℝ)
    (l0 l1 l2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) :
    ‖cc_phi1Alt gs A1 A2 Ψ l0 l1 l2‖ ≤ 2 * gs ^ 2 * (‖A1‖ * (‖l2‖ * ‖l0‖)) +
      2 * gs ^ 2 * (‖A2‖ * (‖l0‖ * ‖l1‖)) + gs ^ 4 * ‖Ψ‖ := by
  have w12le : ∀ (A b c : E7 [⋀^Fin 1]→L[ℝ] ℝ), ‖w12 A (w11 b c)‖ ≤ ‖A‖ * (‖b‖ * ‖c‖) := by
    intro A b c
    refine (ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm A _).trans ?_
    gcongr
    exact ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm b c
  unfold cc_phi1Alt
  have e1 : ‖(-2 * gs ^ 2) • w12 A1 (w11 l2 l0)‖ = 2 * gs ^ 2 * ‖w12 A1 (w11 l2 l0)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg gs])]; ring
  have e2 : ‖(-2 * gs ^ 2) • w12 A2 (w11 l0 l1)‖ = 2 * gs ^ 2 * ‖w12 A2 (w11 l0 l1)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg gs])]; ring
  have e3 : ‖gs ^ 4 • Ψ‖ = gs ^ 4 * ‖Ψ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (norm_add₃_le).trans ?_
  rw [e1, e2, e3]
  have := w12le A1 l2 l0
  have := w12le A2 l0 l1
  have hg2 : 0 ≤ 2 * gs ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (w12le A1 l2 l0) hg2, mul_le_mul_of_nonneg_left (w12le A2 l0 l1) hg2]

end FrameF

end Approx
end EinsteinSmallDiameter
