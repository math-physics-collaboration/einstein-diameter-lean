import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg
import EinsteinSmallDiameter.Existence.SolvInstL2Forms

/-!
# `d4_codiff`, helper: the weak `d` of `SolvOps` is the weak `d` by codifferentials

`d4_codiff_aux`: if `O.d4 f = incl5 g` and `(χ, χ')` is a formal codifferential pair
(`⟪dw, χ⟫ = ⟪w, χ'⟫` for smooth `w`), then `⟪g, χ⟫ = ⟪f, χ'⟫`.  Both sides of the claim, written as
functionals of `f`, are continuous and agree on smooth `f` (`l2_transpose` for `χ`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpRWK

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

theorem d4_codiff_aux {D : G2Datum} (O : SolvOps D) (f : HF D.toSevenManifold 4 0)
    (g : HF D.toSevenManifold 5 0) (hfg : O.d4 f = incl5 g)
    (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (4 + 1)) (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ)
    (h : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D (4 + 1) (TauCeti.mextDeriv w), smL D (4 + 1) χ⟫ = ⟪smL D 4 w, smL D 4 χ'⟫) :
    ⟪toL2 D 5 g, smL D 5 χ⟫ = ⟪toL2 D 4 f, smL D 4 χ'⟫ := by
  obtain ⟨ψ, hψ⟩ := l2_transpose D (4 + 1) χ hχ
  let Φ1 : HF D.toSevenManifold 4 0 → ℝ := fun f' =>
    (formSCP D.toSevenManifold 5).toDistribution (-1) (O.d4 f') ψ
  let Φ2 : HF D.toSevenManifold 4 0 → ℝ := fun f' => ⟪toL2 D 4 f', smL D 4 χ'⟫
  have hΦ1 : Continuous Φ1 :=
    ((formSCP D.toSevenManifold 5).continuous_toDistribution_apply (-1) ψ).comp O.d4.continuous
  have hΦ2 : Continuous Φ2 := (toL2 D 4).continuous.inner continuous_const
  have hcl : IsClosed {f' : HF D.toSevenManifold 4 0 | Φ1 f' = Φ2 f'} := isClosed_eq hΦ1 hΦ2
  have hall : ∀ f' : HF D.toSevenManifold 4 0, Φ1 f' = Φ2 f' := fun f' => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 0 f')
    rintro _ ⟨w, hw, rfl⟩
    have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) :=
      SolvOpsAux.isSmoothForm_mextDeriv' hw
    show (formSCP D.toSevenManifold 5).toDistribution (-1) (O.d4 (smH D.toSevenManifold 4 0 w)) ψ =
      ⟪toL2 D 4 (smH D.toSevenManifold 4 0 w), smL D 4 χ'⟫
    rw [O.d4_sm w hw, ← smH_incl (by norm_num : (-1 : ℝ) ≤ 0) _ hdw,
      (formSCP D.toSevenManifold 5).toDistribution_inclusion, ← hψ]
    exact h w hw
  have h1 := hall f
  have h2 : Φ1 f = ⟪toL2 D 5 g, smL D 5 χ⟫ := by
    show (formSCP D.toSevenManifold 5).toDistribution (-1) (O.d4 f) ψ = _
    rw [hfg, hψ]
    exact congrArg (fun T => T ψ)
      ((formSCP D.toSevenManifold 5).toDistribution_inclusion (show (-1 : ℝ) ≤ 0 by norm_num) g)
  exact h2.symm.trans h1

end GrpRWK
end Existence
end EinsteinSmallDiameter
