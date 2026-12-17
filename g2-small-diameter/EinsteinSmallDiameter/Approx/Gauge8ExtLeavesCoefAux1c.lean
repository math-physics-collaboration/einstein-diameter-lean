import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1b

/-!
# Own-family coefficient along the chart: the identity `ownCoef ∘ Ψ̂ = ± Q(X)`

For `v ∈ E⁶` with `y = toE⁻¹ v` the frame components of the smooth own-family term `Rb0 − Sg0S` at the base plane are
an explicit function `Qown P a b (X)` of `X = Xarr P 0 0 y` only (the transverse coordinates):
`−⋆_⊥ d h̄ + 2m̃ h̄ κ − ⋆_X d𝔥̂` with `h̄ = Hb (Bm X)`, `d_k = D Hb (Bm X)(w_k)`, `g_c = ∂_c 𝔥̂ (X)`, `w = wArr`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1c

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b

/-- The coordinate projection `X ↦ (X⁴, X⁵)` as a linear map `E³ → E²`. -/
noncomputable def Qp : E3a →L[ℝ] Assembly.Potentials.E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem Qp_apply (X : E3a) : Qp X = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1] := rfl

theorem norm_Qp_le : ‖Qp‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
  rw [one_mul, Qp_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [sq_nonneg (X 2)]

/-- `X ↦ (X⁴, X⁵)/(2L₂)`: the base point `x = (y⁴, y⁵)/2` as a function of the transverse coordinates. -/
noncomputable def Bm (P : Params) : E3a →L[ℝ] Assembly.Potentials.E2 := (1 / (2 * P.L2)) • Qp

theorem norm_Bm_le (P : Params) : ‖Bm P‖ ≤ 1 / (2 * P.L2) := by
  have h := P.L2_pos
  unfold Bm
  refine (norm_smul_le (1 / (2 * P.L2)) Qp).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / (2 * P.L2) * ‖Qp‖ ≤ 1 / (2 * P.L2) * 1 := by gcongr; exact norm_Qp_le
    _ = _ := mul_one _

theorem baseUnit_eq (P : Params) (y : H) : baseUnit P y = Bm P (Xarr P 0 0 y) := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  ext i
  fin_cases i
  · simp [baseUnit, Bm, Qp_apply, fa_Xarr0, fa_Xarr1]
    field_simp
  · simp [baseUnit, Bm, Qp_apply, fa_Xarr0, fa_Xarr1]
    field_simp

theorem hbarReg_eq_X (P : Params) (y : H) : hbarReg P y = Hb P (Bm P (Xarr P 0 0 y)) := by
  rw [hbarReg_eq_Hb, baseUnit_eq]

theorem dH_hbarReg_frame (P : Params) (y : H) (k : Fin 6) :
    dH (hbarReg P) y (frameVec P y k) =
      fderiv ℝ (Hb P) (baseUnit P y) (wBase P k (baseUnit P y)) := by
  have hdz : DifferentiableAt ℝ (Hb P) (baseUnit P (toE6.symm (toE6 y))) :=
    (Hb_contDiffAt P _).differentiableAt (by simp)
  unfold dH
  have e : (hbarReg P ∘ toE6.symm) = (Hb P) ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := rfl
  rw [e]
  have hc := fderiv_comp (toE6 y) (g := Hb P) (f := fun w : E6 => baseUnit P (toE6.symm w)) hdz
    (((contDiff_baseUnit P).differentiable (by simp)) _)
  rw [hc]
  have hf := fderiv_base_frame P k (toE6 y)
  have ex : Xf P k (toE6 y) = frameVec P y k := by simp [Xf]
  rw [ContinuousLinearMap.comp_apply, ← ex, hf]
  simp

/-- The frame components of `Rb0 − Sg0S` at the base plane, as a function of the transverse coordinates `X`. -/
noncomputable def Qown (P : Params) (a b : Fin 6) (X : E3a) : ℝ :=
  -(fderiv ℝ (Hb P) (Bm P X) (wBase P 3 (Bm P X)) * evp 4 5 a b +
      fderiv ℝ (Hb P) (Bm P X) (wBase P 4 (Bm P X)) * evp 5 3 a b +
      fderiv ℝ (Hb P) (Bm P X) (wBase P 5 (Bm P X)) * evp 3 4 a b) +
    2 * Scales.mt P * Hb P (Bm P X) * (evp 1 3 a b - evp 2 4 a b) -
    (fderiv ℝ (hreg P) X (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) *
        (wArr P a X 1 * wArr P b X 2 - wArr P b X 1 * wArr P a X 2) +
      fderiv ℝ (hreg P) X (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) *
        (wArr P a X 2 * wArr P b X 0 - wArr P b X 2 * wArr P a X 0) +
      fderiv ℝ (hreg P) X (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) *
        (wArr P a X 0 * wArr P b X 1 - wArr P b X 0 * wArr P a X 1))

theorem own_frame_eq (P : Params) (Fm : Fam) (a b : Fin 6) (v : E6) :
    (Rb0 P v - Sg0S P (basePlane Fm) v) ![BulkTorsion.Xf P a v, BulkTorsion.Xf P b v] =
      Qown P a b (Xarr P 0 0 (toE6.symm v)) := by
  have hmn : mnP (basePlane Fm) = (0, 0) := by simp [mnP, basePlane]
  have hsh : shiftP P (basePlane Fm) = 0 := by simp [shiftP, basePlane]
  have hXf : ∀ k : Fin 6, BulkTorsion.Xf P k v = frameVec P (toE6.symm v) k := fun k => rfl
  rw [hXf, hXf]
  unfold Rb0 Sg0S starXg Qown
  simp only [hmn, hsh, sub_zero, mul_zero]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, kappa_eval, starPerp_eval,
    CD.wedge2_apply, dH_Xc_frame, smul_eq_mul, dH_hbarReg_frame, hbarReg_eq_X, baseUnit_eq]
  simp only [mul_zero]

end CoefAux1c
end GaugeExtX
end Approx
end EinsteinSmallDiameter
