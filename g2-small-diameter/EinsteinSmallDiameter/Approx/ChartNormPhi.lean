import EinsteinSmallDiameter.Approx.BulkTorsionCoframe
import EinsteinSmallDiameter.Approx.BulkTorsionAlg
import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Existence.CorePhiNAlgebra
import EinsteinSmallDiameter.Existence.ModelAmendments

/-!
# `ChartNormPhi`: `φ_add = (θ,e)^*φ(c)` (copy of `BulkTorsion.bt_phiAdd_std` and its algebra, so that the
`ChartNorm*` chain does not import `BulkTorsion.lean`, which will import it)
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

theorem cnp_elemForm3_eq_wedge (a b c : Fin 7) :
    (elemForm ![a, b, c] : Alt 3) = ContinuousAlternatingMap.wedge
      (ContinuousAlternatingMap.wedge (e1s a) (e1s b) : Alt 2) (e1s c) := by
  ext v
  rw [elemForm_apply3, Existence.wedge3_apply]
  simp only [e1s, elemForm_one', Matrix.cons_val_zero]
  ring

theorem cnp_bt_wedge_assoc (a b c : Alt 1) :
    (ContinuousAlternatingMap.wedge a (ContinuousAlternatingMap.wedge b c : Alt 2) : Alt 3) =
      ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge a b : Alt 2) c := by
  ext v
  rw [wedge12_apply, wedge111_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.wedge_apply_one_one, ContinuousAlternatingMap.wedge_apply_one_one]

theorem cnp_pullAlt_cofr_e3 (I : ConstructionInput) (p : BulkCover I.D) (a b c : Fin 7) :
    pullAlt (cofr I p) (e3s a b c) = ContinuousAlternatingMap.wedge (covAlt I p a)
      (ContinuousAlternatingMap.wedge (covAlt I p b) (covAlt I p c) : Alt 2) := by
  unfold e3s
  rw [cnp_elemForm3_eq_wedge, bt_pullAlt_wedge, bt_pullAlt_wedge, pullAlt_cofr_e1s, pullAlt_cofr_e1s,
    pullAlt_cofr_e1s, cnp_bt_wedge_assoc]

theorem cnp_stdPhi_eq_e3s : stdPhi = -e3s 0 1 6 - e3s 0 2 4 + e3s 0 3 5 + e3s 1 2 3 + e3s 1 4 5 + e3s 3 4 6 + e3s 2 5 6 := rfl

theorem cnp_bt_wedge_neg_right {k l : ℕ} (φ : Alt k) (ψ : Alt l) :
    (ContinuousAlternatingMap.wedge φ (-ψ) : Alt (k + l)) = -ContinuousAlternatingMap.wedge φ ψ := by
  have h := ContinuousAlternatingMap.wedge_add_right φ ψ (-ψ)
  rw [add_neg_cancel, ContinuousAlternatingMap.wedge_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem cnp_bt_wedge_sub_right {k l : ℕ} (φ : Alt k) (ψ ψ' : Alt l) :
    (ContinuousAlternatingMap.wedge φ (ψ - ψ') : Alt (k + l)) =
      ContinuousAlternatingMap.wedge φ ψ - ContinuousAlternatingMap.wedge φ ψ' := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, cnp_bt_wedge_neg_right, ← sub_eq_add_neg]

/-- **Algebra.** `φ_add = (θ,e)^*φ(c)`: `θ∧J₀ + Σ_F c_F V_F` is the pull-back of the standard
form with coefficients `c_F(π p)` by the coframe map (pull-back commutes with `∧` — `wedge_compContinuousLinearMap`;
`elemForm ![a,b,c]` is the wedge of the coordinate forms). -/
theorem cnp_bt_phiAdd_std (I : ConstructionInput) (p : BulkCover I.D) :
    atPoint (phiAdd I) p = pullAlt (cofr I p) (stdForm (cvec I.P (bulkProj I.D p))) := by
  have h3 := cnp_pullAlt_cofr_e3 I p
  have hc : ∀ i : Fin 6, coframeCover I.D i p = covAlt I p i.succ := fun i ↦ rfl
  have ht : ((thetaCover I.D).val p : Alt 1) = covAlt I p 0 := rfl
  unfold stdForm Vs
  rw [cnp_stdPhi_eq_e3s]
  simp only [bt_pullAlt_add, bt_pullAlt_smul, bt_pullAlt_neg, bt_pullAlt_sub, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3, cvec, famOf]
  unfold phiAdd
  simp only [atPoint, e3, w12, w11, eC]
  simp only [hc, ht]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e1 : ((3 : Fin 6).succ : Fin 7) = 4 := rfl
  have e2 : ((4 : Fin 6).succ : Fin 7) = 5 := rfl
  have e3' : ((5 : Fin 6).succ : Fin 7) = 6 := rfl
  have e4 : ((2 : Fin 6).succ : Fin 7) = 3 := rfl
  simp only [e1, e2, e3', e4]
  simp only [ContinuousAlternatingMap.wedge_add_right, cnp_bt_wedge_neg_right, cnp_bt_wedge_sub_right]
  module


end ChartNorm
end Approx
end EinsteinSmallDiameter
