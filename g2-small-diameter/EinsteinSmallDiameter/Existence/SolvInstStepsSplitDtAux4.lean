import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux3
import EinsteinSmallDiameter.Existence.SolvIndex

/-!
# Helpers (4): `dirac1_unique` and `β` (`exists_beta`)
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpC

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

set_option maxHeartbeats 800000 in
/-- Unique solvability of `(𝔻⁽¹⁾, d*)v = (ϑ, 0)`, `∫u = 0`, from Fredholmness,
nonnegative index and injectivity on mean-zero pairs. -/
theorem dirac1_unique_aux (hF : (O.dirac 1).IsFredholm) (hind : 0 ≤ (O.dirac 1).index)
    (hker : ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      O.dirac 1 v = 0 → O.intU v.2 = 0 → v = 0)
    (ϑ : HF D.toSevenManifold 1 0) :
    ∃! v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      O.intU v.2 = 0 ∧ O.dirac 1 v = (ϑ, 0) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (HF D.toSevenManifold 1 0)
    (HF D.toSevenManifold 0 0)).symm
  let Q : (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) →L[ℝ]
      WithLp 2 (HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0) :=
    e.toContinuousLinearMap.comp (O.dirac 1)
  obtain ⟨m0, hm0, hm0V⟩ := exists_int0_aux O
  let m : WithLp 2 (HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0) →L[ℝ] ℝ :=
    m0.comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (HF D.toSevenManifold 1 0)
        (HF D.toSevenManifold 0 0)).toContinuousLinearMap)
  have hmQ : ∀ x, m (Q x) = 0 := by
    intro x
    show m0 (O.dirac 1 x).2 = 0
    rw [GrpC.dirac_snd_aux O 1 x]
    exact hm0V _
  have hm : m ≠ 0 := by
    intro h
    apply hm0
    ext y
    have := congrArg (fun L => L (e (0, y))) h
    simpa [m, e] using this
  have hQF : Q.IsFredholm := hF.equiv_comp _
  have hQi : 0 ≤ Q.index := by
    show 0 ≤ (e.toContinuousLinearMap.comp (O.dirac 1)).index
    rw [(O.dirac 1).index_equiv_comp]; exact hind
  have := Solv.existsUnique_of_index_nonneg hQF hQi
    ((O.intU).comp (ContinuousLinearMap.snd ℝ _ _)) m hm hmQ
    (fun x h1 h2 => hker x (by
      have : e (O.dirac 1 x) = 0 := h2
      simpa using this) h1) (e (ϑ, 0)) (by simp [m, e])
  obtain ⟨v, ⟨hv1, hv2⟩, huniq⟩ := this
  refine ⟨v, ⟨hv1, ?_⟩, fun w ⟨hw1, hw2⟩ => huniq w ⟨hw1, ?_⟩⟩
  · have : e (O.dirac 1 v) = e (ϑ, 0) := hv2
    exact e.injective this
  · show e (O.dirac 1 w) = e (ϑ, 0)
    rw [hw2]

end GrpC
end Existence
end EinsteinSmallDiameter
