import EinsteinSmallDiameter.Existence.SolvInstPiTAux2
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# `exists_PiT`, auxiliary file 3: abstract weighted solution operator and lifting to `H²`

* `ggr_exists_solT`: `T : E → H` with finite-dimensional kernel and closed range, `TL` a symmetric coercive
  operator on `H`; there is a bounded `Sol : H → E` with `⟪TL(ζ - T (Sol ζ)), r⟫ = 0` for all `r ∈ range T`
  (Lax-Milgram on the closed range).
* `ggr_lift_H2`: a bounded `W : X → H¹(TM)` with values of regularity `2` lifts to a bounded map into `H²`.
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

/-- On the range, `Sol₀` is a right inverse of `T`. -/
theorem ggr_sol_range {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (Sol : H →L[ℝ] E)
    (hSol : ∀ ζ : H, ∃ y ∈ T.range, ∃ z ∈ (T.range)ᗮ, ζ = y + z ∧ T (Sol ζ) = y)
    (y : H) (hy : y ∈ T.range) : T (Sol y) = y := by
  obtain ⟨y', hy', z, hz, h1, h2⟩ := hSol y
  have hzr : z ∈ T.range := by
    have : z = y - y' := by rw [h1]; abel
    rw [this]; exact T.range.sub_mem hy hy'
  have hz0 : z = 0 := by
    have h0 : ⟪z, z⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hz z hzr
    exact inner_self_eq_zero.1 h0
  rw [h2, h1, hz0, add_zero]

/-- **Abstract weighted solution operator.** -/
theorem ggr_exists_solT {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (hker : FiniteDimensional ℝ T.ker) (hcl : IsClosed (T.range : Set H))
    (TL : H →L[ℝ] H) (hsymm : ∀ u v, ⟪TL u, v⟫ = ⟪u, TL v⟫) (m : ℝ) (hm : 0 < m)
    (hcoer : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪TL u, u⟫) :
    ∃ Sol : H →L[ℝ] E, ∀ ζ : H, ∀ r ∈ T.range, ⟪TL (ζ - T (Sol ζ)), r⟫ = 0 := by
  obtain ⟨Sol0, hSol0⟩ := grpD_exists_sol T hker hcl
  haveI : CompleteSpace T.range := hcl.completeSpace_coe
  let R : Submodule ℝ H := T.range
  let B : R →L[ℝ] R →L[ℝ] ℝ :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).bilinearComp (TL.comp R.subtypeL) R.subtypeL
  have hB : ∀ u v : R, B u v = ⟪TL (u : H), (v : H)⟫ := fun u v => rfl
  have hcoerc : IsCoercive B := ⟨m, hm, fun u => by
    rw [hB]
    have := hcoer (u : H)
    have h2 : ‖(u : H)‖ = ‖u‖ := rfl
    rw [h2] at this
    nlinarith [this]⟩
  let Eq : R ≃L[ℝ] R := hcoerc.continuousLinearEquivOfBilin
  let f : H →L[ℝ] R := R.orthogonalProjectionOnto.comp TL
  let y : H →L[ℝ] R := (Eq.symm : R →L[ℝ] R).comp f
  refine ⟨Sol0.comp (R.subtypeL.comp y), fun ζ r hr => ?_⟩
  have hTS : T (Sol0 (y ζ : H)) = (y ζ : H) :=
    ggr_sol_range T Sol0 hSol0 _ (y ζ).2
  have hT : T ((Sol0.comp (R.subtypeL.comp y)) ζ) = (y ζ : H) := hTS
  rw [hT, map_sub, inner_sub_left, sub_eq_zero]
  have e1 : ⟪TL (y ζ : H), r⟫ = ⟪(Eq (y ζ) : H), r⟫ := by
    have := hcoerc.continuousLinearEquivOfBilin_apply (y ζ) ⟨r, hr⟩
    rw [hB] at this
    exact this.symm
  have e2 : Eq (y ζ) = f ζ := Eq.apply_symm_apply (f ζ)
  rw [e1, e2]
  have e3 : ⟪TL ζ - (f ζ : H), r⟫ = 0 := R.starProjection_inner_eq_zero (TL ζ) r hr
  rw [inner_sub_left, sub_eq_zero] at e3
  exact e3

/-- **Lifting to `H²`.** -/
theorem ggr_lift_H2 {D : G2Datum} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (W1 : X →L[ℝ] HVF D.toSevenManifold 1) (hreg : ∀ x, RegV 2 (W1 x)) :
    ∃ WT : X →L[ℝ] HVF D.toSevenManifold 2, ∀ x,
      (vecSCP D.toSevenManifold).inclusion (by norm_num) (WT x) = W1 x := by
  choose hle W2 hW2 using hreg
  have hinj := (vecSCP D.toSevenManifold).inclusion_injective (show (1 : ℝ) ≤ 2 by norm_num)
  let L : X →ₗ[ℝ] HVF D.toSevenManifold 2 :=
    { toFun := W2
      map_add' := fun a b => by
        apply hinj
        rw [map_add, hW2, hW2, hW2, map_add]
      map_smul' := fun c a => by
        apply hinj
        rw [map_smul, hW2, hW2, map_smul]; rfl }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph (fun u x y hu hy => ?_)
    apply hinj
    have h1 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) Filter.atTop
        (nhds ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) y)) :=
      (((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num)).continuous.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) Filter.atTop (nhds (W1 x)) := by
      have : (fun n => (vecSCP D.toSevenManifold).inclusion
          (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) = fun n => W1 (u n) := by
        funext n; exact hW2 (u n)
      rw [this]
      exact (W1.continuous.tendsto _).comp hu
    have := tendsto_nhds_unique h1 h2
    rw [this]
    exact (hW2 x).symm
  exact ⟨⟨L, hcont⟩, fun x => hW2 x⟩

end PiT
end Existence
end EinsteinSmallDiameter
