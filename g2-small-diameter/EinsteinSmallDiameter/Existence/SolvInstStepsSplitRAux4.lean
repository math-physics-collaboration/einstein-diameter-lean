import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Helpers 4: abstract bounded solution operator (finite kernel, closed range)

Proofs for `SolvInstStepsSplitR.lean`.
-/

namespace EinsteinSmallDiameter
namespace Existence

/-- Abstract bounded solution operator: `T : E → H` with finite-dimensional kernel and closed range
has a bounded linear `Sol : H → E` with `T (Sol ζ) = proj_{range T} ζ`. -/
theorem grpD_exists_sol {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) (hker : FiniteDimensional ℝ T.ker) (hcl : IsClosed (T.range : Set H)) :
    ∃ Sol : H →L[ℝ] E, ∀ ζ : H, ∃ y ∈ T.range, ∃ z ∈ (T.range)ᗮ, ζ = y + z ∧ T (Sol ζ) = y := by
  haveI : CompleteSpace T.range := hcl.completeSpace_coe
  have hc : (T.ker).ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional _
  let Q : Submodule ℝ E := hc.complement
  have hQ : IsCompl T.ker Q := hc.isCompl_complement
  have hQcl : IsClosed (Q : Set E) := hc.isClosed_complement
  haveI : CompleteSpace Q := hQcl.completeSpace_coe
  let T' : Q →L[ℝ] T.range := (T.comp Q.subtypeL).codRestrict T.range (fun q => ⟨q.1, rfl⟩)
  have hinj : Function.Injective T' := by
    intro a b hab
    have h1 : T a.1 = T b.1 := congrArg Subtype.val hab
    have h2 : a.1 - b.1 ∈ T.ker := by simp [LinearMap.mem_ker, h1]
    have h3 : a.1 - b.1 ∈ Q := Q.sub_mem a.2 b.2
    have h4 : a.1 - b.1 = 0 := by
      have := hQ.disjoint.le_bot ⟨h2, h3⟩
      simpa using this
    exact Subtype.ext (sub_eq_zero.1 h4)
  have hsurj : Function.Surjective T' := by
    rintro ⟨y, x, rfl⟩
    have : x ∈ T.ker ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨k, hk, q, hq, hkq⟩ := Submodule.mem_sup.1 this
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    have : T k = 0 := hk
    show T q = T x
    rw [← hkq, map_add, this, zero_add]
  let e : Q ≃L[ℝ] T.range := ContinuousLinearEquiv.ofBijective T' (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  refine ⟨Q.subtypeL.comp ((e.symm : T.range →L[ℝ] Q).comp (T.range.orthogonalProjectionOnto)), fun ζ => ?_⟩
  refine ⟨(T.range.orthogonalProjectionOnto ζ : H), (T.range.orthogonalProjectionOnto ζ).2,
    ζ - (T.range.orthogonalProjectionOnto ζ : H), ?_, by abel, ?_⟩
  · exact T.range.sub_starProjection_mem_orthogonal ζ
  · have := e.apply_symm_apply (T.range.orthogonalProjectionOnto ζ)
    have h2 := congrArg Subtype.val this
    exact h2

end Existence
end EinsteinSmallDiameter
