import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux15
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegW

/-!
# `step3_R_est`, auxiliary file 5: the Lax–Milgram solution operator of `𝒟*𝒟 + 1` on `H¹(Λ³)`

`LM.lm_D`: given the Gårding inequality `DGard O`, there is a bounded `R : L²(Λ³) → H¹(Λ³)` with
`⟪Pu, Pu'⟫ + ⟪dPu, dPu'⟫ + ⟪𝔤*u, 𝔤*u'⟫ + ⟪u, u'⟫ = ⟪w, u'⟫` for `u = Rw`, all `u' ∈ H¹`
(inner products of the `L²_φ` structures of degrees 4, 5, 1, 3).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem nfst {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [InnerProductSpace ℝ A]
    [InnerProductSpace ℝ B] (a : A) (b : B) :
    ‖a‖ ≤ ‖(WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm (a, b)‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by simp only [WithLp.prodContinuousLinearEquiv_symm_apply]; simp)

theorem nsnd {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [InnerProductSpace ℝ A]
    [InnerProductSpace ℝ B] (a : A) (b : B) :
    ‖b‖ ≤ ‖(WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm (a, b)‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by simp only [WithLp.prodContinuousLinearEquiv_symm_apply]; simp)

variable {D : G2Datum}

/-- The inclusion `H¹(Λ³) → L²_φ(Λ³)`. -/
noncomputable def incL2 (D : G2Datum) : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 :=
  (toL2 D 3 : _ →L[ℝ] L2F D 3).comp ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))

set_option maxHeartbeats 1600000 in
theorem lm_D (O : SolvOps D) (hG : DGard O) :
    ∃ R : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 1, ∀ (w : L2F D 3) (u' : HF D.toSevenManifold 3 1),
      ⟪toL2 D 4 (O.P (R w)), toL2 D 4 (O.P u')⟫ + ⟪toL2 D 5 (O.dP (R w)), toL2 D 5 (O.dP u')⟫ +
        ⟪toL2 D 1 (O.gauge (R w)), toL2 D 1 (O.gauge u')⟫ + ⟪incL2 D (R w), incL2 D u'⟫ =
      ⟪w, incL2 D u'⟫ := by
  obtain ⟨C, hC⟩ := hG
  let P4 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 4 := (toL2 D 4 : _ →L[ℝ] L2F D 4).comp O.P
  let P5 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 5 := (toL2 D 5 : _ →L[ℝ] L2F D 5).comp O.dP
  let P1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 1 := (toL2 D 1 : _ →L[ℝ] L2F D 1).comp O.gauge
  let P3 := incL2 D
  let T : HF D.toSevenManifold 3 1 →L[ℝ]
      WithLp 2 (L2F D 4 × WithLp 2 (L2F D 5 × WithLp 2 (L2F D 1 × L2F D 3))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (P4.prod ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        (P5.prod ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
          (P1.prod P3)))))
  have hTx : ∀ u, T u = (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
      (P4 u, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        (P5 u, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (P1 u, P3 u))) := fun u => rfl
  have hTn : ∀ u, ‖P4 u‖ ≤ ‖T u‖ ∧ ‖P5 u‖ ≤ ‖T u‖ ∧ ‖P1 u‖ ≤ ‖T u‖ ∧ ‖P3 u‖ ≤ ‖T u‖ := by
    intro u
    rw [hTx]
    have a1 := nfst (P4 u) ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
      (P5 u, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (P1 u, P3 u)))
    have b1 := nsnd (P4 u) ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
      (P5 u, (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (P1 u, P3 u)))
    have a2 := nfst (P5 u) ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (P1 u, P3 u))
    have b2 := nsnd (P5 u) ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (P1 u, P3 u))
    have a3 := nfst (P1 u) (P3 u)
    have b3 := nsnd (P1 u) (P3 u)
    exact ⟨a1, a2.trans b1, a3.trans (b2.trans b1), b3.trans (b2.trans b1)⟩
  have hTinner : ∀ u u', ⟪T u, T u'⟫ = ⟪P4 u, P4 u'⟫ + ⟪P5 u, P5 u'⟫ + ⟪P1 u, P1 u'⟫ + ⟪P3 u, P3 u'⟫ := by
    intro u u'
    rw [hTx, hTx]
    simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply]
    ring
  let n4 := ‖(toL2 D 4).symm.toContinuousLinearMap‖
  let n5 := ‖(toL2 D 5).symm.toContinuousLinearMap‖
  let n1 := ‖(toL2 D 1).symm.toContinuousLinearMap‖
  let n3 := ‖(toL2 D 3).symm.toContinuousLinearMap‖
  have hb : ∀ u, ‖u‖ ≤ (max C 0 * (n4 + n5 + n1 + n3)) * ‖T u‖ := by
    intro u
    obtain ⟨t4, t5, t1, t3⟩ := hTn u
    have e4 : ‖O.P u‖ ≤ n4 * ‖T u‖ := by
      have := (toL2 D 4).symm.toContinuousLinearMap.le_opNorm (P4 u)
      have h' : (toL2 D 4).symm (P4 u) = O.P u := (toL2 D 4).symm_apply_apply _
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [h'] at this
      exact this.trans (mul_le_mul_of_nonneg_left t4 (ContinuousLinearMap.opNorm_nonneg _))
    have e5 : ‖O.dP u‖ ≤ n5 * ‖T u‖ := by
      have := (toL2 D 5).symm.toContinuousLinearMap.le_opNorm (P5 u)
      have h' : (toL2 D 5).symm (P5 u) = O.dP u := (toL2 D 5).symm_apply_apply _
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [h'] at this
      exact this.trans (mul_le_mul_of_nonneg_left t5 (ContinuousLinearMap.opNorm_nonneg _))
    have e1 : ‖O.gauge u‖ ≤ n1 * ‖T u‖ := by
      have := (toL2 D 1).symm.toContinuousLinearMap.le_opNorm (P1 u)
      have h' : (toL2 D 1).symm (P1 u) = O.gauge u := (toL2 D 1).symm_apply_apply _
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [h'] at this
      exact this.trans (mul_le_mul_of_nonneg_left t1 (ContinuousLinearMap.opNorm_nonneg _))
    have e3 : ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖ ≤ n3 * ‖T u‖ := by
      have := (toL2 D 3).symm.toContinuousLinearMap.le_opNorm (P3 u)
      simp only [ContinuousLinearEquiv.coe_coe] at this
      have h' : (toL2 D 3).symm (P3 u) = (formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) u :=
        (toL2 D 3).symm_apply_apply _
      rw [h'] at this
      exact this.trans (mul_le_mul_of_nonneg_left t3 (ContinuousLinearMap.opNorm_nonneg _))
    have hS : 0 ≤ ‖O.P u‖ + ‖O.dP u‖ + ‖O.gauge u‖ +
        ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖ := by positivity
    calc ‖u‖ ≤ C * (‖O.P u‖ + ‖O.dP u‖ + ‖O.gauge u‖ +
          ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖) := hC u
      _ ≤ max C 0 * (‖O.P u‖ + ‖O.dP u‖ + ‖O.gauge u‖ +
          ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS
      _ ≤ max C 0 * ((n4 + n5 + n1 + n3) * ‖T u‖) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right _ _)
      _ = _ := by ring
  obtain ⟨R, hR⟩ := LM.lm_abstract T P3 _ hb
  exact ⟨R, fun w u' => by
    have := hR w u'
    rw [hTinner] at this
    exact this⟩

end LM
end Existence
end EinsteinSmallDiameter
