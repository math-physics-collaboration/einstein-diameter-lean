import EinsteinSmallDiameter.Existence.SolvInstPiTAux1

/-!
# `exists_PiT`, auxiliary file 2: the extension `TL` of `𝖳` to `L²_φ(Λ³)`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace PiT

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open G2 E7 L2FormsAux SolvOpsAux

/-- Density of smooth classes in `L²_φ`: a closed property true on smooth classes is true everywhere. -/
theorem ggr_dense_L2 (D : G2Datum) (k : ℕ) {P : L2F D k → Prop} (hcl : IsClosed {u | P u})
    (hsm : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w → P (smL D k w)) :
    ∀ u, P u := fun u => by
  have hc : IsClosed {x : HF D.toSevenManifold k 0 | P (toL2 D k x)} :=
    hcl.preimage (toL2 D k).continuous
  have hall := closure_minimal ?_ hc (smH_dense D.toSevenManifold k 0 ((toL2 D k).symm u))
  · simpa using hall
  · rintro _ ⟨w, hw, rfl⟩
    exact hsm w hw

theorem ggr_opTL_apply (D : G2Datum) (x : D.M) (v : FormBundle D.toSevenManifold 3 x) :
    opTL D x v = opTφ (D.φ x) v := rfl

/-- **The extension of `𝖳` to `L²_φ(Λ³)`.** -/
theorem ggrT_exists (D : G2Datum) : ∃ TL : L2F D 3 →L[ℝ] L2F D 3,
    (∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TL (smL D 3 w) = smL D 3 (fun x => opTL D x (w x))) ∧
    (∀ u v, ⟪TL u, v⟫ = ⟪u, TL v⟫) ∧ (∀ u, 2 / 9 * ‖u‖ ^ 2 ≤ ⟪TL u, u⟫) := by
  have hA := smoothHom_form (D := D.toSevenManifold) (opTL D) (isSmoothForm_opTL D)
  obtain ⟨T, hT⟩ := exists_clm_form (D := D.toSevenManifold) (isWeakOp_pt hA) (s := 0) (s' := 0)
    (by norm_num)
  let TL : L2F D 3 →L[ℝ] L2F D 3 :=
    ((toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3).comp T).comp
      ((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0)
  have h1 : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TL (smL D 3 w) = smL D 3 (fun x => opTL D x (w x)) := by
    intro w hw
    show toL2 D 3 (T ((toL2 D 3).symm (toL2 D 3 (smH D.toSevenManifold 3 0 w)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hT w hw]
  have hsm : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from fun x => opTL D x (w x)) :=
    fun w hw => isSmoothForm_opTL D w hw
  have hpair : ∀ w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.IsSmoothForm 𝓘₇ ∞ w' →
      ⟪TL (smL D 3 w), smL D 3 w'⟫ = ⟪smL D 3 w, TL (smL D 3 w')⟫ := by
    intro w w' hw hw'
    rw [h1 w hw, h1 w' hw', inner_smL D _ _ (hsm w hw) hw', inner_smL D _ _ hw (hsm w' hw')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact ggrT_symm _ _ _
  refine ⟨TL, h1, ?_, ?_⟩
  · intro u v
    -- first for smooth `u`, all `v`; then all `u`
    have step : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w → ∀ v,
        ⟪TL (smL D 3 w), v⟫ = ⟪smL D 3 w, TL v⟫ := by
      intro w hw
      refine ggr_dense_L2 D 3 (P := fun v => ⟪TL (smL D 3 w), v⟫ = ⟪smL D 3 w, TL v⟫)
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner TL.continuous))
        (fun w' hw' => hpair w w' hw hw')
    revert v
    refine ggr_dense_L2 D 3 (P := fun u => ∀ v, ⟪TL u, v⟫ = ⟪u, TL v⟫) ?_ (fun w hw v => step w hw v) u
    have : {u : L2F D 3 | ∀ v, ⟪TL u, v⟫ = ⟪u, TL v⟫} = ⋂ v, {u | ⟪TL u, v⟫ = ⟪u, TL v⟫} := by
      ext u; simp
    rw [this]
    exact isClosed_iInter fun v =>
      isClosed_eq (TL.continuous.inner continuous_const) (continuous_id.inner continuous_const)
  · refine ggr_dense_L2 D 3 (P := fun u => 2 / 9 * ‖u‖ ^ 2 ≤ ⟪TL u, u⟫)
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) (TL.continuous.inner continuous_id))
      (fun w hw => ?_)
    rw [h1 w hw, inner_smL D _ _ (hsm w hw) hw, ← real_inner_self_eq_norm_sq,
      inner_smL D _ _ hw hw, ← integral_const_mul]
    refine integral_mono ((pairK_integrable D w w hw hw).const_mul _)
      (pairK_integrable D _ _ (hsm w hw) hw) fun z => ?_
    show 2 / 9 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric) (w z.ofWithMetric) ≤
      innerKφ (D.φ z.ofWithMetric) (opTφ (D.φ z.ofWithMetric) (w z.ofWithMetric)) (w z.ofWithMetric)
    exact (ggrT_coer _ _).trans_eq (innerKφ_comm _ _ _).symm

end PiT
end Existence
end EinsteinSmallDiameter
