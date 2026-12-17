import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux5
import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux7
import EinsteinSmallDiameter.Existence.SolvInstOpsAux6

/-!
# Helpers for `l2_transpose` (part 6): the abstract form of `l2_transpose`

For any Hilbert space `L` with a continuous linear equivalence `e : H⁰(Λᵏ) ≃ L` whose inner product on
smooth forms is the `g_φ`-pairing (the data of `L2Data`), the pairing with the class of a smooth form
`w'` is the evaluation of the distribution at the smooth test `ψ` of `exists_psi`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem l2_transpose_gen (D : G2Datum) (k : ℕ) {L : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] (e : HF D.toSevenManifold k 0 ≃L[ℝ] L)
    (hs : ∀ w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.IsSmoothForm 𝓘₇ ∞ w' →
      ⟪e (smH D.toSevenManifold k 0 w), e (smH D.toSevenManifold k 0 w')⟫ =
        ∫ z, pairK D w w' z ∂Models.normVol D)
    (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    ∃ ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k),
      ∀ u : HF D.toSevenManifold k 0,
        ⟪e u, e (smH D.toSevenManifold k 0 w')⟫ =
          (formSCP D.toSevenManifold k).toDistribution 0 u ψ := by
  obtain ⟨ψ, hψ⟩ := exists_psi D w' hw'
  refine ⟨ψ, fun u => ?_⟩
  have hd : Dense ((smH D.toSevenManifold k 0) '' {w | TauCeti.IsSmoothForm 𝓘₇ ∞ w}) :=
    fun u => smH_dense D.toSevenManifold k 0 u
  have hc1 : Continuous fun u : HF D.toSevenManifold k 0 =>
      ⟪e u, e (smH D.toSevenManifold k 0 w')⟫ :=
    e.continuous.inner continuous_const
  have hc2 : Continuous fun u : HF D.toSevenManifold k 0 =>
      (formSCP D.toSevenManifold k).toDistribution 0 u ψ :=
    (formSCP D.toSevenManifold k).continuous_toDistribution_apply 0 ψ
  refine congrFun (Continuous.ext_on hd hc1 hc2 ?_) u
  rintro _ ⟨w, hw, rfl⟩
  change ⟪e (smH D.toSevenManifold k 0 w), e (smH D.toSevenManifold k 0 w')⟫ = _
  rw [hs w w' hw hw', ← hψ w hw]
  have hm := memSobolev_ofSection D.toSevenManifold w hw 0
  have hloc := SolvOpsAux.smF_locInt (D := D.toSevenManifold) (k := k) _
    ((SolvOpsAux.mem_SmF_iff w).2 hw)
  unfold smH
  beta_reduce
  rw [dif_pos hm, (formSCP D.toSevenManifold k).toDistribution_ofMemSobolev 0 hm]
  exact (BundleDistribution.ofSection_apply hloc ψ).symm

end L2TAux
end Existence
end EinsteinSmallDiameter
