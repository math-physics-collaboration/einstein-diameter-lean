import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.ShellReduceAux4

/-!
# The metric of a positive 3-form as a smooth function of the form (helper for `ShellReduce.lean`, S1)

Outer functions `w ↦ g_w(e_i, e_j)` and `w ↦ ⟨e_i, (g_w)⁻¹ e_j⟩` (with `g_w` as an operator), smooth on the
open set of positive forms, and the algebra relating them.
-/

open scoped ContDiff RealInnerProductSpace
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux5

open Existence Assembly ShellReduceAux

/-- A pull-back of a form `W` that is positive forces the linear map to be injective. -/
theorem pullAlt_pos_inj {T : E7 →L[ℝ] E7} {W : Alt 3} (h : IsPositive (pullAlt T W)) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  obtain ⟨A, hA⟩ := h
  have hAv : A v ≠ 0 := fun h0 ↦ hv0 (A.map_eq_zero_iff.1 h0)
  have hr : 0 < ‖A v‖ := norm_pos_iff.2 hAv
  obtain ⟨η, ζ, -, -, h1⟩ := Existence.AtlasPartsAux5.apa5_unit_triple (‖A v‖⁻¹ • A v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  have h2 := congrArg (fun (w0 : Alt 3) ↦ w0 ![v, A.symm η, A.symm ζ]) hA
  simp only [pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2
  have h3 : W (⇑T ∘ ![v, A.symm η, A.symm ζ]) = 0 := by
    refine ContinuousAlternatingMap.map_coord_zero W (i := 0) ?_
    simpa using hv
  rw [h3] at h2
  have h4 : stdPhi (⇑(A : E7 →L[ℝ] E7) ∘ ![v, A.symm η, A.symm ζ]) = ‖A v‖ := by
    have e1 : (⇑(A : E7 →L[ℝ] E7) ∘ ![v, A.symm η, A.symm ζ]) = ![A v, η, ζ] := by
      ext i; fin_cases i <;> simp
    rw [e1]
    have e2 : (![A v, η, ζ] : Fin 3 → E7) = Matrix.vecCons (‖A v‖ • (‖A v‖⁻¹ • A v)) ![η, ζ] := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [e2, ← ContinuousAlternatingMap.curryLeft_apply_apply, map_smul]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
    have : (Matrix.vecCons (‖A v‖⁻¹ • A v) ![η, ζ] : Fin 3 → E7) = ![‖A v‖⁻¹ • A v, η, ζ] := rfl
    rw [this, h1, mul_one]
  rw [h4] at h2
  exact hr.ne' h2.symm


/-- Riesz map `E7* → E7` as a continuous linear map. -/
noncomputable def Rz : (E7 →L[ℝ] ℝ) →L[ℝ] E7 :=
  ((InnerProductSpace.toDual ℝ E7).symm : (E7 →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E7).toContinuousLinearEquiv.toContinuousLinearMap

theorem inner_Rz (l : E7 →L[ℝ] ℝ) (v : E7) : ⟪Rz l, v⟫ = l v := by simp [Rz]

/-- The metric `g_w` as an operator: `⟪mOp w u, v⟫ = g_w(u,v)`. -/
noncomputable def mOp (w : Alt 3) : E7 →L[ℝ] E7 := Rz.comp (formInner w)

theorem inner_mOp (w : Alt 3) (u v : E7) : ⟪mOp w u, v⟫ = formInner w u v := by
  simp [mOp, inner_Rz]

theorem isUnit_mOp (w : Alt 3) : IsUnit (mOp w) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (mOp w) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have h1 := formInner_pos w u hu0
    rw [← inner_mOp, hu] at h1
    simp at h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The scalar outer function `w ↦ g_w(u,v)`. -/
noncomputable def gO (u v : E7) (w : Alt 3) : ℝ := formInner w u v

theorem contDiffAt_gO (u v : E7) {w : Alt 3} (hw : IsPositive w) : ContDiffAt ℝ ∞ (gO u v) w :=
  ((contDiffAt_formInner hw).clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-- The scalar outer function `w ↦ ⟪u, (g_w)⁻¹ v⟫`. -/
noncomputable def nO (u v : E7) (w : Alt 3) : ℝ := ⟪u, Ring.inverse (mOp w) v⟫

theorem contDiffAt_mOp {w : Alt 3} (hw : IsPositive w) : ContDiffAt ℝ ∞ mOp w :=
  contDiffAt_const.clm_comp (contDiffAt_formInner hw)

theorem contDiffAt_nO (u v : E7) {w : Alt 3} (hw : IsPositive w) : ContDiffAt ℝ ∞ (nO u v) w := by
  obtain ⟨U0, hU0⟩ := (isUnit_mOp w)
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (mOp w) := by
    rw [← hU0]; exact contDiffAt_ringInverse ℝ U0
  have h2 : ContDiffAt ℝ ∞ (fun w' ↦ Ring.inverse (mOp w')) w := h1.comp w (contDiffAt_mOp hw)
  exact contDiffAt_const.inner ℝ (h2.clm_apply contDiffAt_const)

/-- `g_w` is symmetric. -/
theorem gO_symm (u v : E7) (w : Alt 3) : gO u v w = gO v u w := formInner_symm w u v

/-- `(g_w)(g_w)⁻¹ = 1` in an orthonormal basis. -/
theorem sum_gO_nO {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E7) (w : Alt 3) (j l : ι) [DecidableEq ι] :
    ∑ m, gO (b j) (b m) w * nO (b m) (b l) w = if j = l then 1 else 0 := by
  obtain ⟨U0, hU0⟩ := (isUnit_mOp w)
  have hMN : mOp w * Ring.inverse (mOp w) = 1 := by
    rw [← hU0]; exact Ring.mul_inverse_cancel _ U0.isUnit
  have hself : ∀ u v : E7, ⟪mOp w u, v⟫ = ⟪u, mOp w v⟫ := by
    intro u v
    rw [inner_mOp, real_inner_comm, inner_mOp, formInner_symm]
  have key : ∀ m, gO (b j) (b m) w = ⟪mOp w (b j), b m⟫ := fun m ↦ (inner_mOp w _ _).symm
  simp_rw [key, nO]
  have := b.sum_inner_mul_inner (mOp w (b j)) (Ring.inverse (mOp w) (b l))
  rw [show (∑ m, ⟪mOp w (b j), b m⟫ * ⟪b m, Ring.inverse (mOp w) (b l)⟫) =
    ⟪mOp w (b j), Ring.inverse (mOp w) (b l)⟫ from this]
  rw [hself, ← mul_apply_eq_comp, hMN]
  simp [b.inner_eq_ite]

/-- The Gram identity: `g_{T^*W}(u,v) = g_W(Tu, Tv)` for injective `T` and positive `W`. -/
theorem formInner_pull_inj {T : E7 →L[ℝ] E7} {W : Alt 3} (hW : IsPositive W) (hT : Function.Injective T)
    (u v : E7) : formInner (pullAlt T W) u v = formInner W (T u) (T v) := by
  have hb : Function.Bijective T := ⟨hT, LinearMap.injective_iff_surjective.1 hT⟩
  let B : E7 ≃L[ℝ] E7 := (LinearEquiv.ofBijective (T : E7 →ₗ[ℝ] E7) hb).toContinuousLinearEquiv
  have hB : (B : E7 →L[ℝ] E7) = T := by ext v; rfl
  have := formInner_pullAlt hW B u v
  rw [hB] at this
  exact this


/-- A positive form is not zero (copy of `apa_pos_ne_zero`). -/
theorem pos_ne_zero {w : Alt 3} (hw : IsPositive w) : w ≠ 0 := by
  obtain ⟨A, rfl⟩ := hw
  intro h
  have h0 : stdPhi = 0 := by
    have := congrArg (pullAlt (((A.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)) h
    rw [← pullAlt_comp] at this
    have e : ((A : E7 →L[ℝ] E7)).comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [e, pullAlt_id] at this
    rw [this]; ext v; rfl
  have h7 := G2.inner_phi0_phi0
  rw [← stdPhi_eq_phi0, h0] at h7
  simp at h7

open Metric in
/-- Bounded jets of a `C³` reading from its Hölder-norm bound. -/
theorem jb_of_holder {om : E7 → Alt 3} {A : ℝ} (hA : 0 ≤ A) (hcd : ContDiffOn ℝ 3 om (ball (0 : E7) 1))
    (h : holderENormOn 3 0 (ball (0 : E7) 1) om ≤ ENNReal.ofReal A) : JB 3 (ball (0 : E7) 1) om A := by
  refine ⟨hcd, fun i hi x hx ↦ ?_⟩
  have h1 := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) 1) om hi hx).trans h
  rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hA] at h1

theorem le_sum_sum {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ f i j) (i j : ι) :
    f i j ≤ ∑ a, ∑ d, f a d :=
  (Finset.single_le_sum (f := f i) (fun d _ ↦ h0 i d) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ d, f a d) (fun a _ ↦ Finset.sum_nonneg fun d _ ↦ h0 a d)
      (Finset.mem_univ i))

end ShellReduceAux5
end Approx
end EinsteinSmallDiameter
