import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Fredholm.SemiFredholm
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux17

/-!
# `isFredholm_dirac`, auxiliary file 1: abstract Fredholm criterion (Gårding + regularity of the cokernel)

`DiracFred.fred_of_gard_reg`: `X` Banach, `H` Hilbert, `Q : X → H` bounded with a compact-error estimate
`‖x‖ ≤ C‖Qx‖ + ‖Kx‖` (`K` compact), and a compact injection `J : Y → H` with
`(range Q)ᗮ ⊆ range J`.  Then `Q` is Fredholm.  (Closed range and finite kernel from the estimate; the
orthogonal complement `N` of the range is closed, the closed-graph lift `LM.lift_closed` writes the
inclusion `N → H` as `J ∘ M`, and `id_N = P_N ∘ J ∘ M` is compact, so `N` is finite dimensional.)

`DiracFred.compact_prod`: a pair of compact operators is compact.
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracFred

open ContinuousLinearMap

theorem compact_prod {M₁ M₂ M₃ : Type*} [Zero M₁] [TopologicalSpace M₁] [TopologicalSpace M₂]
    [TopologicalSpace M₃] {f : M₁ → M₂} {g : M₁ → M₃} (hf : IsCompactOperator f)
    (hg : IsCompactOperator g) : IsCompactOperator (fun x => (f x, g x)) := by
  obtain ⟨K, hK, hKf⟩ := hf
  obtain ⟨L, hL, hLg⟩ := hg
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  have : (fun x => (f x, g x)) ⁻¹' (K ×ˢ L) = f ⁻¹' K ∩ g ⁻¹' L := by
    ext x; simp
  rw [this]
  exact Filter.inter_mem hKf hLg

theorem fred_of_gard_reg {X Y G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q : X →L[ℝ] H) (K : X →L[ℝ] G) (hK : IsCompactOperator K) (C : ℝ)
    (hb : ∀ x, ‖x‖ ≤ C * ‖Q x‖ + ‖K x‖)
    (J : Y →L[ℝ] H) (hJi : Function.Injective J) (hJc : IsCompactOperator J)
    (hreg : ∀ w ∈ Q.rangeᗮ, ∃ b, J b = w) : Q.IsFredholm := by
  have hker : FiniteDimensional ℝ Q.ker := Q.finiteDimensional_ker_of_compact_estimate hK hb
  have hrange : IsClosed (Q.range : Set H) := Q.isClosed_range_of_compact_estimate hK hb
  refine IsFredholm.of_finite_ker_of_isClosed_range_of_finite_orthogonal Q hker hrange ?_
  set N : Submodule ℝ H := Q.rangeᗮ with hN
  have hNc : IsClosed (N : Set H) := Submodule.isClosed_orthogonal _
  haveI : CompleteSpace N := hNc.completeSpace_coe
  haveI : N.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace N
  obtain ⟨M, hM⟩ := LM.lift_closed J hJi N.subtypeL (fun x => hreg x.1 x.2)
  have hid : (fun x : N => x) = fun x => N.orthogonalProjection (J (M x)) := by
    funext x
    rw [hM x]
    simp
  have hcomp : IsCompactOperator (fun x : N => x) := by
    rw [hid]
    have h1 : IsCompactOperator (fun y : Y => N.orthogonalProjection (J y)) :=
      hJc.clm_comp N.orthogonalProjection
    exact h1.comp_clm M
  exact FiniteDimensional.of_isCompactOperator_id hcomp

end DiracFred
end Existence
end EinsteinSmallDiameter
