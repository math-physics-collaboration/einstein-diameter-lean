import EinsteinSmallDiameter.Approx.BulkTorsionFrame

/-!
# Exterior derivatives of the coframe of the bulk cover

At a point `p` of the bulk cover: `dθ̂ = (θ,e)^*frameExp(F)` (`bt_dtheta`, from `dθ = π^*F`), and
`dê^i = (θ,e)^*(de^i)_std` (`bt_d_eC`, from the structure equations of `H` and `m̃ = L_T/(2L₂L₃)`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem bt_eta_wedge (y : H) (i j : Fin 6) (w0 w1 : E6) :
    ((TauCeti.RoughForm.wedge (eta i) (eta j)) y) ![w0, w1] =
      etaLin y i w0 * etaLin y j w1 - etaLin y i w1 * etaLin y j w0 := by
  have h := TauCeti.RoughForm.wedge_apply_one_one (eta i) (eta j) y w0 w1
  refine h.trans ?_
  rfl

theorem bt_mextDeriv_coframe0 (P : Params) (y : H) (w0 w1 : E6) :
    (TauCeti.mextDeriv (coframe P 0) y) ![w0, w1] =
      P.LT * (-(etaLin y 1 w0 * etaLin y 2 w1 - etaLin y 1 w1 * etaLin y 2 w0) -
        (etaLin y 3 w0 * etaLin y 4 w1 - etaLin y 3 w1 * etaLin y 4 w0)) := by
  have h1 : TauCeti.mextDeriv (coframe P 0) = P.LT • TauCeti.mextDeriv (eta 0) := by
    unfold coframe; exact TauCeti.mextDeriv_smul _ _
  have h2 := congrFun eta_structure_one y
  have h3 : (TauCeti.mextDeriv (coframe P 0) y) = P.LT • (TauCeti.mextDeriv (eta 0) y) := by
    rw [h1]; rfl
  rw [h3, h2]
  simp only [Pi.sub_apply, Pi.neg_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  rw [bt_eta_wedge, bt_eta_wedge]


theorem bt_mextDeriv_coframe5 (P : Params) (y : H) (w0 w1 : E6) :
    (TauCeti.mextDeriv (coframe P 5) y) ![w0, w1] =
      P.LT * (-(etaLin y 1 w0 * etaLin y 4 w1 - etaLin y 1 w1 * etaLin y 4 w0) -
        (etaLin y 2 w0 * etaLin y 3 w1 - etaLin y 2 w1 * etaLin y 3 w0)) := by
  have h1 : TauCeti.mextDeriv (coframe P 5) = P.LT • TauCeti.mextDeriv (eta 5) := by
    unfold coframe; exact TauCeti.mextDeriv_smul _ _
  have h2 := congrFun eta_structure_six y
  have h3 : (TauCeti.mextDeriv (coframe P 5) y) = P.LT • (TauCeti.mextDeriv (eta 5) y) := by
    rw [h1]; rfl
  rw [h3, h2]
  simp only [Pi.sub_apply, Pi.neg_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  rw [bt_eta_wedge, bt_eta_wedge]

theorem bt_mextDeriv_coframe_mid (P : Params) (y : H) (i : Fin 6) (h0 : i ≠ 0) (h5 : i ≠ 5) (w0 w1 : E6) :
    (TauCeti.mextDeriv (coframe P i) y) ![w0, w1] = 0 := by
  have h1 : TauCeti.mextDeriv (coframe P i) = (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) • TauCeti.mextDeriv (eta i) := by
    unfold coframe; exact TauCeti.mextDeriv_smul _ _
  have h2 := congrFun (eta_structure_base i h0 h5) y
  have h3 : (TauCeti.mextDeriv (coframe P i) y) =
      (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) • (TauCeti.mextDeriv (eta i) y) := by
    rw [h1]; rfl
  rw [h3, h2]
  simp


theorem bt_Fval_eq (I : ConstructionInput) (p : BulkCover I.D) :
    Fval I (bulkProj I.D p) = I.F.val (I.D.proj p.1) := by
  unfold Fval
  have hm : bulkProj I.D p ∈ (HcircOpens : Set H) := (I.D.proj p.1).2
  simp only [hm, ↓reduceDIte]
  rfl

theorem bt_dtheta (I : ConstructionInput) (p : BulkCover I.D) :
    (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) p : Alt 2) =
      pullAlt (cofr I p) (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [bt_pull_frameExp, bt_Fval_eq]
  have h1 := TauCeti.SmoothForm.mextDeriv_mpullback_apply_two (Subtype.val : BulkCover I.D → I.D.P)
    contMDiff_subtypeVal I.D.θ p (v 0) (v 1)
  have h2 := congrArg (fun A => A.val p.1 ![v 0, v 1]) I.D.dθ
  simp only [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.mpullback_apply] at h2
  have h3 : ∀ w : E7, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val : BulkCover I.D → I.D.P) p w = w :=
    fun w => TauCeti.Manifold.mfderiv_subtype_val_apply p w
  have e0 : (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) p : Alt 2) v =
      (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) p : Alt 2) ![v 0, v 1] := congrArg _ hv
  rw [e0]
  refine h1.trans ?_
  simp only [h3]
  refine h2.trans ?_
  congr 1
  funext i
  fin_cases i
  · exact (bt_mfderiv_bulkProj I.D p (v 0)).symm
  · exact (bt_mfderiv_bulkProj I.D p (v 1)).symm


theorem bt_d_eC (I : ConstructionInput) (p : BulkCover I.D) (i : Fin 6) :
    (atPoint (TauCeti.mextDeriv (coframeCover I.D i)) p : Alt 2) =
      pullAlt (cofr I p) (dstd (Scales.mt I.P) i) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  have hf : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) 2 (bulkProj I.D) p :=
    (bt_bulkProj_smooth I.D).contMDiffAt.of_le (by simp)
  have hcf : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (coframe I.P i) := (eta_smooth i).smul _
  have hφ : ContMDiffAt 𝓘(ℝ, E6) (𝓘(ℝ, E6).prod 𝓘(ℝ, E6 [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => Bundle.TotalSpace.mk' (E6 [⋀^Fin 1]→L[ℝ] ℝ) y (coframe I.P i y)) (bulkProj I.D p) :=
    (((TauCeti.isSmoothForm_def ∞ _).mp hcf) _).of_le (by simp)
  have hnat := TauCeti.mpullback_mextDeriv_at hf hφ
  have e0 : (atPoint (TauCeti.mextDeriv (coframeCover I.D i)) p : Alt 2) v =
      (atPoint (TauCeti.mextDeriv (coframeCover I.D i)) p : Alt 2) ![v 0, v 1] := congrArg _ hv
  have h1 : (atPoint (TauCeti.mextDeriv (coframeCover I.D i)) p : Alt 2) =
      TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) (coframe I.P i)) p := rfl
  rw [e0, h1, ← hnat]
  refine (TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E6)) (bulkProj I.D)
    (TauCeti.mextDeriv (coframe I.P i)) p ![v 0, v 1]).trans ?_
  have hw : (fun j : Fin (1 + 1) => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p (![v 0, v 1] j)) =
      ![projD I p (v 0), projD I p (v 1)] := by funext j; fin_cases j <;> rfl
  have hw' : (TauCeti.mextDeriv (coframe I.P i) (bulkProj I.D p))
      (fun j : Fin (1 + 1) => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p (![v 0, v 1] j)) =
      (TauCeti.mextDeriv (coframe I.P i) (bulkProj I.D p)) ![projD I p (v 0), projD I p (v 1)] := congrArg _ hw
  refine hw'.trans ?_
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have hLT := I.P.LT_pos
  have c2 : ∀ w, covAlt I p 2 ![w] = eLin I.P (bulkProj I.D p) 1 (projD I p w) := fun w => covAlt_succ I p 1 w
  have c3 : ∀ w, covAlt I p 3 ![w] = eLin I.P (bulkProj I.D p) 2 (projD I p w) := fun w => covAlt_succ I p 2 w
  have c4 : ∀ w, covAlt I p 4 ![w] = eLin I.P (bulkProj I.D p) 3 (projD I p w) := fun w => covAlt_succ I p 3 w
  have c5 : ∀ w, covAlt I p 5 ![w] = eLin I.P (bulkProj I.D p) 4 (projD I p w) := fun w => covAlt_succ I p 4 w
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine (bt_mextDeriv_coframe0 I.P _ _ _).trans ?_
    simp only [dstd, Matrix.cons_val_zero, pullAlt_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, bt_e2s_ev, coord_cofr, c2, c3, c4, c5]
    simp [eLin, Scales.mt]
    field_simp
    ring
  · refine (bt_mextDeriv_coframe_mid I.P _ 1 (by decide) (by decide) _ _).trans ?_
    simp [dstd, pullAlt_apply]
  · refine (bt_mextDeriv_coframe_mid I.P _ 2 (by decide) (by decide) _ _).trans ?_
    simp [dstd, pullAlt_apply]
  · refine (bt_mextDeriv_coframe_mid I.P _ 3 (by decide) (by decide) _ _).trans ?_
    simp [dstd, pullAlt_apply]
  · refine (bt_mextDeriv_coframe_mid I.P _ 4 (by decide) (by decide) _ _).trans ?_
    simp [dstd, pullAlt_apply]
  · refine (bt_mextDeriv_coframe5 I.P _ _ _).trans ?_
    simp only [dstd, Matrix.cons_val, Matrix.cons_val_zero, pullAlt_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, bt_e2s_ev, coord_cofr, c2, c3, c4, c5]
    simp [eLin, Scales.mt]
    field_simp
    ring

end BulkTorsion
end Approx
end EinsteinSmallDiameter
