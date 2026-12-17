import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Loc
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux1

/-!
# JC2b, piece 1: jets of the base potential `Hb ∘ x(X)` in the array coordinates (orders `≤ 6`)

`‖D^k_X (Hb ∘ xOf)‖ ≤ C ε (1 + |log(L₂/2L_T)|) (2L₂)^{−k}`, `k ≤ 6` (order-6 copy of `Hb_iter_bound` from `PotAux1`, then the
affine change of variables `X ↦ λ + (X¹,X²)/(2L₂)` of operator norm `1/(2L₂)`).
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2b

open Construction Nil Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion
open CoefAux2a

theorem Hb_iter_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), ∀ k ≤ 6, ∀ x : Assembly.Potentials.E2,
    ‖iteratedFDeriv ℝ k (Hb P) x‖ ≤ C * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) := by
  obtain ⟨C0, hC00, hC0⟩ := PotAux1.greenR1_Ssum_six_aux
  refine ⟨2 * (C0 + C0), by positivity, fun P k hk x => ?_⟩
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set ℓ := Real.log (P.L2 / (2 * P.LT)) with hℓ
  have e : Hb P = (2 * Scales.ε P) • (greenR1 - ℓ • Ssum) := by
    funext x; simp [Hb, ℓ]
  have hg : ContDiffAt ℝ k greenR1 x := (contDiffAt_greenR1 x).of_le (by exact_mod_cast le_top)
  have hS : ContDiffAt ℝ k Ssum x := (contDiffAt_Ssum x).of_le (by exact_mod_cast le_top)
  have hSs : ContDiffAt ℝ k (ℓ • Ssum) x := hS.const_smul ℓ
  have hdiff : ContDiffAt ℝ k (greenR1 - ℓ • Ssum) x := hg.sub hSs
  rw [e, iteratedFDeriv_const_smul_apply hdiff, iteratedFDeriv_sub_apply hg hSs,
    iteratedFDeriv_const_smul_apply hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := (hC0 k hk x).1
  have h2 := (hC0 k hk x).2
  have h3 : ‖iteratedFDeriv ℝ k greenR1 x - ℓ • iteratedFDeriv ℝ k Ssum x‖ ≤ (C0 + C0) * (1 + |ℓ|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg ℓ, mul_le_mul_of_nonneg_left h2 (abs_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * Scales.ε P)]

/-- The linear part `X ↦ (X¹, X²)/(2L₂)` of `xOf`. -/
noncomputable def xLin (P : Params) : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E2 :=
  (1 / (2 * P.L2)) • LinearMap.toContinuousLinearMap
    { toFun := fun X => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp
      map_smul' := fun c X => by ext i; fin_cases i <;> simp }

theorem xOf_eq (P : Params) (mn0 : ℤ × ℤ) : xOf P mn0 = fun X => latPt mn0 + xLin P X := by
  funext X
  simp [xOf, xLin]

theorem xLin_norm_le (P : Params) : ‖xLin P‖ ≤ 1 / (2 * P.L2) := by
  have hL2 := P.L2_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  simp only [xLin, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  show ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]‖ ≤ ‖X‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]) 0 = X 0 := rfl
  have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]) 1 = X 1 := rfl
  rw [this, h1]
  nlinarith [sq_nonneg (X 2)]

theorem Hbx_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (mn0 : ℤ × ℤ) (X : Assembly.Potentials.E3) (k : ℕ), k ≤ 6 →
    ‖iteratedFDeriv ℝ k (fun X => Hb P (xOf P mn0 X)) X‖ ≤
      C * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ k := by
  obtain ⟨C, hC0, hC⟩ := Hb_iter_bound6
  refine ⟨C, hC0, fun P mn0 X k hk => ?_⟩
  have hL2 := P.L2_pos
  have hHb : ContDiff ℝ ∞ (Hb P) := contDiff_iff_contDiffAt.2 (fun x => Hb_contDiffAt P x)
  have hHb' : ContDiff ℝ ∞ (fun y : Assembly.Potentials.E2 => Hb P (latPt mn0 + y)) :=
    hHb.comp (contDiff_const.add contDiff_id)
  have e1 : (fun X => Hb P (xOf P mn0 X)) = (fun y : Assembly.Potentials.E2 => Hb P (latPt mn0 + y)) ∘ (xLin P) := by
    funext X; simp [xOf_eq]
  rw [e1, (xLin P).iteratedFDeriv_comp_right hHb' X (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := hC P k hk (latPt mn0 + xLin P X)
  have h2 : ‖xLin P‖ ^ k ≤ (1 / (2 * P.L2)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (xLin_norm_le P) k
  exact mul_le_mul h1 h2 (by positivity) (by
    have := (norm_nonneg (iteratedFDeriv ℝ k (Hb P) (latPt mn0 + xLin P X))).trans h1
    exact this)

end CoefAux2b
end GaugeExtX
end Approx
end EinsteinSmallDiameter
