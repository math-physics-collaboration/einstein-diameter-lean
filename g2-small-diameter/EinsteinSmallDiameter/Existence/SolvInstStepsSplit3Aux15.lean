import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# `step3_R_est`, auxiliary file 4: abstract Lax–Milgram for `T*T + ι*ι`

`LM.lm_abstract`: `V` Banach, `H`, `W` Hilbert, `T : V → H` and `ι : V → W` bounded, `‖v‖ ≤ C‖Tv‖` (so `T` has closed
range): there is a bounded `R : W → V` with `⟪T(Rw), Tv⟫ = ⟪w, ιv⟫` for all `w, v`.  (Riesz on the closed
range of `T`; no Hilbert structure on `V` is needed.)
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

theorem lm_abstract {V H W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (T : V →L[ℝ] H) (ι : V →L[ℝ] W) (C : ℝ) (hb : ∀ v, ‖v‖ ≤ C * ‖T v‖) :
    ∃ R : W →L[ℝ] V, ∀ (w : W) (v : V), ⟪T (R w), T v⟫ = ⟪w, ι v⟫ := by
  set K : NNReal := ⟨max C 1, le_trans zero_le_one (le_max_right _ _)⟩ with hK
  have hb' : ∀ v, ‖v‖ ≤ (K : ℝ) * ‖T v‖ := fun v =>
    (hb v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hanti : AntilipschitzWith K T := T.antilipschitz_of_bound hb'
  have hinj : Function.Injective T := hanti.injective
  have hcl : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  have hRg : IsClosed ((LinearMap.range T.toLinearMap : Submodule ℝ H) : Set H) := by
    rw [LinearMap.coe_range]; exact hcl
  haveI : CompleteSpace (LinearMap.range T.toLinearMap) := hRg.completeSpace_coe
  let e := T.equivRange hinj hcl
  let A : (LinearMap.range T.toLinearMap) →L[ℝ] W := ι.comp e.symm.toContinuousLinearMap
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint A), fun w v => ?_⟩
  have h1 : T (e.symm (ContinuousLinearMap.adjoint A w)) = (ContinuousLinearMap.adjoint A w : H) := by
    have := e.apply_symm_apply (ContinuousLinearMap.adjoint A w)
    exact congrArg Subtype.val this
  have h2 : T v = (e v : H) := rfl
  show ⟪T (e.symm (ContinuousLinearMap.adjoint A w)), T v⟫ = _
  rw [h1, h2]
  have h3 : ⟪((ContinuousLinearMap.adjoint A w : LinearMap.range T.toLinearMap) : H), (e v : H)⟫ =
      ⟪ContinuousLinearMap.adjoint A w, e v⟫ := rfl
  rw [h3, ContinuousLinearMap.adjoint_inner_left]
  show ⟪w, ι (e.symm (e v))⟫ = _
  rw [e.symm_apply_apply]

end LM
end Existence
end EinsteinSmallDiameter
