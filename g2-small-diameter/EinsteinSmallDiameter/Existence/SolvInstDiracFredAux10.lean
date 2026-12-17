import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux8

/-!
# `index_nonneg_dirac1`, auxiliary file 10: pointwise pairings

* `inner_flat_dirac`: `⟨W♭, 𝔻(V,u)⟩_φ = topRatio(ι_Wψ ∧ μ(V,u))` (pointwise);
* `siaI_nF`: `topRatio(n(V,u) ∧ f) = topRatio(ι_Vψ ∧ f) + u topRatio(φ ∧ f)`;
* `innerKφ_zero`: the pairing of `0`-forms is the product of their values.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 200000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

theorem siaI_eq_sdo (κ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (x : D.M) :
    siaI D κ f x = topRatio (D.φ x) (sdoW44 (atPoint (k := 3) κ x) (atPoint (k := 4) f x)) := rfl

theorem siaI_nF (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (u : D.M → ℝ) (p : D.M) :
    siaI D (nF D V u) f p =
      topRatio (D.φ p) (sdoW44 ((Theta (atPoint (k := 3) D.φ p)).curryLeft (V p))
        (atPoint (k := 4) f p)) + u p * siaI D D.φ f p := by
  rw [siaI_eq_sdo, siaI_eq_sdo, nF_apply, sdoW44_add_left, sdoW44_smul_left,
    sdo_topRatio_add (D.φ p), sdo_topRatio_smul (D.φ p)]

theorem inner_flat_dirac (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (W : (x : D.M) → TangentSpace 𝓘₇ x) (p : D.M) :
    innerKφ (D.φ p) (atPoint (k := 1) (flatφ D.φ W) p) (atPoint (k := 1) (diracS D 0 V u) p) =
      topRatio (D.φ p) (sdoW44 ((Theta (atPoint (k := 3) D.φ p)).curryLeft (W p))
        (atPoint (k := 4) (muGen D.φ V u) p)) := by
  have h1 : atPoint (k := 1) (flatφ D.φ W) p = DiracSym.flatW (D.φ p) (W p) := rfl
  have h2 : atPoint (k := 1) (diracS D 0 V u) p =
      SolvOpsAux.sdoP1 D p (atPoint (k := 4) (muGen D.φ V u) p) := by
    have := congrFun (SolvOpsAux.sdo_diracS_eq D 0 V u) p
    refine this.trans ?_
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    first | done | rfl
  rw [h1, innerKφ_flatW (D.φ p) (W p), h2]
  show (sdoRatB44 (D.φ p) (atPoint (k := 4) D.ψ p) (atPoint (k := 4) (muGen D.φ V u) p)) ![W p] = _
  rw [sdoRatB44_apply (D.φ p) (atPoint (k := 4) D.ψ p) (atPoint (k := 4) (muGen D.φ V u) p),
    sdo_basisForm_apply (sdoF44 (D.φ p) (atPoint (k := 4) D.ψ p) (atPoint (k := 4) (muGen D.φ V u) p))
      (sdoF44_add_Z _ _ _) (sdoF44_smul_Z _ _ _)]
  rfl

theorem innerKφ_zero_forms (w : Alt 3) (a b : Alt 0) : innerKφ w a b = a 0 * b 0 := by
  unfold innerKφ altInnerK
  simp [pullAlt]
  exact congrArg₂ (· * ·) (congrArg a (Subsingleton.elim _ _)) (congrArg b (Subsingleton.elim _ _))

end DiracSym
end Existence
end EinsteinSmallDiameter
