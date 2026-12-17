import EinsteinSmallDiameter.Approx.BulkTorsionCoframe
import EinsteinSmallDiameter.Approx.BulkTorsionAlg2

/-!
# The frame expansion of 2-forms on `H` and its pull-back to the bulk cover

`frameExp P y ω = Σ_{a<b} ω(E_a,E_b) e^{a+1,b+1}` is the standard-frame form of a 2-form `ω` on `T_yH`;
`bt_pull_frameExp`: its pull-back by the coframe map is `ω ∘ (dπ ⊗ dπ)`. Also `projD` (`dπ`), the dual-frame
expansion of covectors, and the frame expansion of `F₀`, `⋆^F_⊥du` and of the curvature `F`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

/-- frame components of a 2-form on `E6`, in the standard frame `Σ_{a<b} om(E_a,E_b) e^{a+1,b+1}`
(`betaStd` is this for `β`). -/
noncomputable def frameExp (P : Params) (y : H) (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) : Alt 2 :=
  ∑ a : Fin 6, ∑ b : Fin 6, if a < b then om ![frameVec P y a, frameVec P y b] • e2s a.succ b.succ else 0

theorem betaStd_eq (I : ConstructionInput) (y : H) : betaStd I y = frameExp I.P y (betaAt I y) := rfl

/-- the differential of the bulk projection -/
noncomputable def projD (I : ConstructionInput) (p : BulkCover I.D) : E7 →L[ℝ] E6 :=
  show E7 →L[ℝ] E6 from mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p

theorem covAlt_succ (I : ConstructionInput) (p : BulkCover I.D) (i : Fin 6) (w : E7) :
    covAlt I p i.succ ![w] = eLin I.P (bulkProj I.D p) i (projD I p w) := by
  have h : covAlt I p i.succ ![w] = eC i p ![w] := rfl
  rw [h, bt_eC_apply, eLin, smul_apply, smul_eq_mul]
  congr 2
  exact (bt_mfderiv_bulkProj I.D p w).symm

theorem bt_eLin_inj (P : Params) (y : H) (w : E6) (h : ∀ i, eLin P y i w = 0) : w = 0 := by
  refine bt_etaLin_inj y w (fun i => ?_)
  have h1 := h i
  have hp : (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) ≠ 0 := by
    have := P.LT_pos
    have := P.L2_pos
    have := P.L3_pos
    fin_cases i <;> simp <;> positivity
  rw [eLin] at h1
  simp only [smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hp

theorem bt_frame_expand (P : Params) (y : H) (w : E6) :
    w = ∑ a : Fin 6, eLin P y a w • frameVec P y a := by
  have h : w - ∑ a : Fin 6, eLin P y a w • frameVec P y a = 0 := by
    refine bt_eLin_inj P y _ (fun i => ?_)
    simp only [map_sub, map_sum, map_smul, eLin_frameVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
  exact sub_eq_zero.1 h

theorem bt_alt2_diag (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) (x : E6) : om ![x, x] = 0 := by
  have := om.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  exact this

theorem bt_alt2_bilin (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) (f : Fin 6 → E6) (x y : Fin 6 → ℝ) :
    om ![∑ a, x a • f a, ∑ b, y b • f b] = ∑ a, ∑ b, x a * y b * om ![f a, f b] := by
  have h := om.map_sum (fun (i : Fin 2) (j : Fin 6) => (![x, y] i j) • f j)
  have e1 : (fun i : Fin 2 => ∑ j : Fin 6, (![x, y] i j) • f j) = ![∑ a, x a • f a, ∑ b, y b • f b] := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h
  rw [h]
  have hterm : ∀ r : Fin 2 → Fin 6, om (fun i => (![x, y] i (r i)) • f (r i)) =
      x (r 0) * y (r 1) * om ![f (r 0), f (r 1)] := by
    intro r
    rw [om.map_smul_univ]
    have e2 : (fun i : Fin 2 => f (r i)) = ![f (r 0), f (r 1)] := by funext i; fin_cases i <;> rfl
    simp only [Fin.prod_univ_two, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, e2]
  simp only [hterm]
  rw [← (piFinTwoEquiv (fun _ : Fin 2 => Fin 6)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem bt_pull_frameExp (I : ConstructionInput) (p : BulkCover I.D) (om : E6 [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 2 → E7) :
    pullAlt (cofr I p) (frameExp I.P (bulkProj I.D p) om) v = om ![projD I p (v 0), projD I p (v 1)] := by
  set X : Fin 2 → Fin 6 → ℝ := fun i a => eLin I.P (bulkProj I.D p) a (projD I p (v i)) with hX
  have hw : ∀ i : Fin 2, projD I p (v i) = ∑ a, X i a • frameVec I.P (bulkProj I.D p) a := fun i => bt_frame_expand I.P (bulkProj I.D p) _
  have hL : pullAlt (cofr I p) (frameExp I.P (bulkProj I.D p) om) v = ∑ a : Fin 6, ∑ b : Fin 6,
      if a < b then om ![frameVec I.P (bulkProj I.D p) a, frameVec I.P (bulkProj I.D p) b] * (X 0 a * X 1 b - X 1 a * X 0 b) else 0 := by
    unfold frameExp
    rw [pullAlt_apply]
    simp only [ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, bt_e2s_ev, coord_cofr, covAlt_succ, hX]
    · rfl
  rw [hL, hw 0, hw 1, bt_alt2_bilin]
  have s01 := alt2_swap om (frameVec I.P (bulkProj I.D p) 0) (frameVec I.P (bulkProj I.D p) 1)
  have s02 := alt2_swap om (frameVec I.P (bulkProj I.D p) 0) (frameVec I.P (bulkProj I.D p) 2)
  have s03 := alt2_swap om (frameVec I.P (bulkProj I.D p) 0) (frameVec I.P (bulkProj I.D p) 3)
  have s04 := alt2_swap om (frameVec I.P (bulkProj I.D p) 0) (frameVec I.P (bulkProj I.D p) 4)
  have s05 := alt2_swap om (frameVec I.P (bulkProj I.D p) 0) (frameVec I.P (bulkProj I.D p) 5)
  have s12 := alt2_swap om (frameVec I.P (bulkProj I.D p) 1) (frameVec I.P (bulkProj I.D p) 2)
  have s13 := alt2_swap om (frameVec I.P (bulkProj I.D p) 1) (frameVec I.P (bulkProj I.D p) 3)
  have s14 := alt2_swap om (frameVec I.P (bulkProj I.D p) 1) (frameVec I.P (bulkProj I.D p) 4)
  have s15 := alt2_swap om (frameVec I.P (bulkProj I.D p) 1) (frameVec I.P (bulkProj I.D p) 5)
  have s23 := alt2_swap om (frameVec I.P (bulkProj I.D p) 2) (frameVec I.P (bulkProj I.D p) 3)
  have s24 := alt2_swap om (frameVec I.P (bulkProj I.D p) 2) (frameVec I.P (bulkProj I.D p) 4)
  have s25 := alt2_swap om (frameVec I.P (bulkProj I.D p) 2) (frameVec I.P (bulkProj I.D p) 5)
  have s34 := alt2_swap om (frameVec I.P (bulkProj I.D p) 3) (frameVec I.P (bulkProj I.D p) 4)
  have s35 := alt2_swap om (frameVec I.P (bulkProj I.D p) 3) (frameVec I.P (bulkProj I.D p) 5)
  have s45 := alt2_swap om (frameVec I.P (bulkProj I.D p) 4) (frameVec I.P (bulkProj I.D p) 5)
  have d0 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 0)
  have d1 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 1)
  have d2 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 2)
  have d3 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 3)
  have d4 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 4)
  have d5 := bt_alt2_diag om (frameVec I.P (bulkProj I.D p) 5)
  simp only [Fin.sum_univ_six]
  simp [s01, s02, s03, s04, s05, s12, s13, s14, s15, s23, s24, s25, s34, s35, s45, d0, d1, d2, d3, d4, d5]
  ring


theorem bt_pullAlt_cofr_inj (I : ConstructionInput) (p : BulkCover I.D) {k : ℕ} {x y : Alt k}
    (h : pullAlt (cofr I p) x = pullAlt (cofr I p) y) : x = y := by
  obtain ⟨B, hB⟩ := bt_cofr_iso_aux I p
  have h1 : ∀ z : Alt k, pullAlt (B.symm : E7 →L[ℝ] E7) (pullAlt (cofr I p) z) = z := by
    intro z
    rw [← hB, ← pullAlt_comp]
    have : (B : E7 →L[ℝ] E7).comp (B.symm : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  rw [← h1 x, ← h1 y, h]

theorem bt_frameExp_add (P : Params) (y : H) (a b : E6 [⋀^Fin 2]→L[ℝ] ℝ) :
    frameExp P y (a + b) = frameExp P y a + frameExp P y b := by
  unfold frameExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [add_smul]

theorem bt_frameExp_smul (P : Params) (y : H) (c : ℝ) (a : E6 [⋀^Fin 2]→L[ℝ] ℝ) :
    frameExp P y (c • a) = c • frameExp P y a := by
  unfold frameExp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_smul]

theorem bt_frameExp_neg (P : Params) (y : H) (a : E6 [⋀^Fin 2]→L[ℝ] ℝ) :
    frameExp P y (-a) = - frameExp P y a := by
  unfold frameExp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs
  · rw [ContinuousAlternatingMap.neg_apply]
    ext v
    simp
  · simp

theorem bt_frameExp_sub (P : Params) (y : H) (a b : E6 [⋀^Fin 2]→L[ℝ] ℝ) :
    frameExp P y (a - b) = frameExp P y a - frameExp P y b := by
  rw [sub_eq_add_neg, bt_frameExp_add, bt_frameExp_neg, ← sub_eq_add_neg]

theorem bt_e2_apply (P : Params) (y : H) (a b : Fin 6) (w : Fin 2 → E6) :
    e2 P y a b w = eLin P y a (w 0) * eLin P y b (w 1) - eLin P y a (w 1) * eLin P y b (w 0) := by
  have hv : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hv, e2, wedge2, ContinuousAlternatingMap.wedge_apply_one_one]
  simp [al1]

theorem bt_frameExp_e2 (I : ConstructionInput) (p : BulkCover I.D) (a b : Fin 6) :
    frameExp I.P (bulkProj I.D p) (e2 I.P (bulkProj I.D p) a b) = e2s a.succ b.succ := by
  refine bt_pullAlt_cofr_inj I p ?_
  ext v
  rw [bt_pull_frameExp, bt_e2_apply, pullAlt_apply, bt_e2s_ev, coord_cofr, coord_cofr, coord_cofr, coord_cofr,
    covAlt_succ, covAlt_succ, covAlt_succ, covAlt_succ]
  simp

theorem bt_frameExp_F0 (I : ConstructionInput) (p : BulkCover I.D) :
    frameExp I.P (bulkProj I.D p) (F0 I.P (bulkProj I.D p)) = F0s (Scales.mt I.P) := by
  unfold F0 F0s
  rw [bt_frameExp_smul, bt_frameExp_add, bt_frameExp_sub, bt_frameExp_smul, bt_frameExp_smul, bt_frameExp_smul,
    bt_frameExp_e2, bt_frameExp_e2, bt_frameExp_e2]
  rfl

theorem bt_frameExp_star (I : ConstructionInput) (p : BulkCover I.D) (F : Fin 4) (u : E6 →L[ℝ] ℝ) :
    frameExp I.P (bulkProj I.D p) (starPerpF I.P F (bulkProj I.D p) u) =
      starS F (fun a => u (frameVec I.P (bulkProj I.D p) a)) := by
  unfold starPerpF starS
  rw [bt_frameExp_smul, bt_frameExp_add, bt_frameExp_add, bt_frameExp_smul, bt_frameExp_smul, bt_frameExp_smul,
    bt_frameExp_e2, bt_frameExp_e2, bt_frameExp_e2]

theorem bt_frameExp_Fval (I : ConstructionInput) (p : BulkCover I.D) :
    frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)) =
      F0s (Scales.mt I.P) + betaStd I (bulkProj I.D p) -
        ∑ F : Fin 4, starS F (fun a => dH (hFi I.P F) (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a)) := by
  have h : Fval I (bulkProj I.D p) = betaAt I (bulkProj I.D p) + F0 I.P (bulkProj I.D p) -
      ∑ F : Fin 4, starPerpF I.P F (bulkProj I.D p) (dH (hFi I.P F) (bulkProj I.D p)) := by
    unfold betaAt; abel
  rw [h, bt_frameExp_sub, bt_frameExp_add, bt_frameExp_F0, ← betaStd_eq]
  have hs : ∀ s : Finset (Fin 4), frameExp I.P (bulkProj I.D p)
      (∑ F ∈ s, starPerpF I.P F (bulkProj I.D p) (dH (hFi I.P F) (bulkProj I.D p))) =
      ∑ F ∈ s, starS F (fun a => dH (hFi I.P F) (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := bt_frameExp_smul I.P (bulkProj I.D p) 0 (0 : E6 [⋀^Fin 2]→L[ℝ] ℝ)
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bt_frameExp_add, ih, bt_frameExp_star]
  rw [hs]
  abel
end BulkTorsion
end Approx
end EinsteinSmallDiameter
