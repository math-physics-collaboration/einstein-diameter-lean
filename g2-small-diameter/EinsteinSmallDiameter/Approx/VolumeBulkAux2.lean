import EinsteinSmallDiameter.Approx.VolumeBulkAux1
import EinsteinSmallDiameter.Approx.BulkTorsionCoframe
import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Approx.ShellBoundsDiam
import EinsteinSmallDiameter.Construction.PrequantumEngineAFormAuxTheta
import EinsteinSmallDiameter.G2.HodgeSetup

/-!
# Helpers for `VolumeBulk`: the coframe Jacobian `bulk_cofr_det`
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The first six coordinates of a vector of `ℝ⁷`. -/
noncomputable def first6' (x : E7) : E6 := WithLp.toLp 2 (fun i : Fin 6 ↦ E7.coord i.castSucc x)

/-- `first6'` as a continuous linear map. -/
noncomputable def first6L : E7 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := first6'
      map_add' := fun v w ↦ by ext i; simp [first6']
      map_smul' := fun c v ↦ by ext i; simp [first6'] }

theorem first6L_apply (v : E7) : first6L v = first6' v := rfl

theorem vbx_eta_det (y : H) :
    (Matrix.of fun k l : Fin 6 => etaLin y k (EuclideanSpace.single l (1:ℝ))).det = 1 := by
  have : (Matrix.of fun k l : Fin 6 => etaLin y k (EuclideanSpace.single l (1:ℝ))) =
    !![1, 0, -y.y2, 0, -y.y4, 0;
       0, 1, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0;
       0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 1, 0;
       0, 0, 0, -y.y3, -y.y2, 1] := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [etaLin, dy, Pi.single_apply]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem vbx_coord_eb (v : E7) (i : Fin 7) : G2.eb.toBasis.repr v i = E7.coord i v := rfl

/-- Determinant of a map with `θ`-row arbitrary, last column `(gs,0,…,0)` and lower-left block `c·η`. -/
theorem vbx_det_block (M : E7 →L[ℝ] E7) (y : H) (c : Fin 6 → ℝ) (gs : ℝ)
    (h0 : E7.coord 0 (M (E7.e 6)) = gs)
    (h2 : ∀ i : Fin 6, ∀ v, E7.coord i.succ (M v) = c i * etaLin y i (first6' v)) :
    M.det = gs * ∏ i, c i := by
  have hA : ∀ i j, LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7) i j =
      E7.coord i (M (E7.e j)) := by
    intro i j
    rw [LinearMap.toMatrix_apply, vbx_coord_eb, OrthonormalBasis.coe_toBasis, G2.eb_apply]
    rfl
  have hdet : M.det = (LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7)).det := by
    rw [LinearMap.det_toMatrix]
  have he6 : first6' (E7.e 6) = 0 := by
    ext i; simp [first6']
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hz : ∀ i : Fin 6, E7.coord i.succ (M (E7.e 6)) = 0 := fun i => by
    rw [h2, he6]; simp
  have hsing : ∀ l : Fin 6, first6' (E7.e l.castSucc) = EuclideanSpace.single l (1:ℝ) := by
    intro l; ext i
    simp [first6']
  rw [hdet, Matrix.det_succ_column _ (Fin.last 6), Fin.sum_univ_succ]
  have hz' : ∀ i : Fin 6, (LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7)) i.succ (Fin.last 6) = 0 := fun i => by
    rw [hA]; exact hz i
  simp only [hz', mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hsub : (LinearMap.toMatrix G2.eb.toBasis G2.eb.toBasis (M : E7 →ₗ[ℝ] E7)).submatrix
      (Fin.succAbove 0) (Fin.succAbove (Fin.last 6)) =
      Matrix.of (fun k l : Fin 6 => c k * etaLin y k (EuclideanSpace.single l (1:ℝ))) := by
    ext k l
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, Fin.succAbove_last]
    rw [hA, h2, ← hsing]
  have hd : (Matrix.of (fun k l : Fin 6 => c k * etaLin y k (EuclideanSpace.single l (1:ℝ)))).det = (∏ i, c i) * 1 :=
    (Matrix.det_mul_column c (Matrix.of fun k l : Fin 6 => etaLin y k (EuclideanSpace.single l (1:ℝ)))).trans
      (by rw [vbx_eta_det])
  rw [hsub, hd, hA, show E7.e (Fin.last 6) = E7.e 6 from rfl, h0]
  simp
  left; norm_num

/-- The Jacobian of a parametrisation in the bulk coframe (statement of `VolumeBulk.bulk_cofr_det`). -/
theorem vbx_cofr_det (I : ConstructionInput) (f : E7 → BulkCover I.D) (x : E7)
    (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f x)
    (hproj : ∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f y)) = first6' y)
    (hθ : atPoint (thetaCover I.D).val (f x) ![mfderiv 𝓘₇ 𝓘₇ f x (E7.e 6)] = I.P.gs) :
    |((cofr I (f x)).comp (mfderiv 𝓘₇ 𝓘₇ f x)).det| =
      I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2 := by
  have hb : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) (f x) :=
    ((bt_bulkProj_smooth I.D).mdifferentiableAt (by simp))
  have hs : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6.symm : E6 → H) (first6' x) :=
    (contMDiff_toE6_symm.mdifferentiableAt (by simp))
  have hevt : (bulkProj I.D ∘ f) =ᶠ[𝓝 x] ((toE6.symm : E6 → H) ∘ first6') := by
    filter_upwards [hproj] with y hy
    simp only [Function.comp_apply]
    rw [← hy]; simp
  have hc1 : HasMFDerivAt 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D ∘ f) x first6L := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6.symm : E6 → H) (first6' x)
        (ContinuousLinearMap.id ℝ E6) := by
      have := hs.hasMFDerivAt
      rwa [PrequantumCert.engineA_mfderiv_toE6_symm] at this
    have h2 : HasMFDerivAt 𝓘₇ 𝓘(ℝ, E6) (first6L : E7 → E6) x first6L := first6L.hasMFDerivAt
    have h3 := HasMFDerivAt.comp x h1 h2
    exact h3.congr_of_eventuallyEq hevt
  have hcomp : (mfderiv 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) (f x)).comp (mfderiv 𝓘₇ 𝓘₇ f x) = first6L := by
    rw [← mfderiv_comp x hb hf]; exact hc1.mfderiv
  set d : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ f x with hd
  have hrow : ∀ (i : Fin 6) (v : E7), E7.coord i.succ (((cofr I (f x)).comp d) v) =
      (![I.P.LT, I.P.L2, I.P.L3, I.P.L2, I.P.L3, I.P.LT] i) *
        etaLin (bulkProj I.D (f x)) i (first6' v) := by
    intro i v
    change E7.coord i.succ (cofr I (f x) (d v)) = _
    rw [coord_cofr]
    show eC i (f x) ![d v] = _
    rw [bt_eC_apply, ← bt_mfderiv_bulkProj]
    have hcv : mfderiv 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) (f x) (show TangentSpace 𝓘₇ (f x) from d v) = first6' v :=
      congrArg (fun L => L v) hcomp
    rw [hcv]
  have h0 : E7.coord 0 (((cofr I (f x)).comp d) (E7.e 6)) = I.P.gs := by
    change E7.coord 0 (cofr I (f x) (d (E7.e 6))) = _
    rw [coord_cofr]
    exact hθ
  have hdet := vbx_det_block ((cofr I (f x)).comp d) _ _ _ h0 hrow
  have hgs := I.P.gs_pos
  have hLT := I.P.LT_pos
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have key : |((cofr I (f x)).comp d).det| = I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2 := by
    rw [hdet]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp
    rw [abs_of_pos hgs]
    simp only [abs_of_pos hLT, abs_of_pos hL2, abs_of_pos hL3]
    ring
  exact key

end Approx
end EinsteinSmallDiameter
