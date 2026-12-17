import EinsteinSmallDiameter.MainStatement
import EinsteinSmallDiameter.G2.StandardCoeff
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv

/-!
# Nearly parallel G₂-structures: the hypothesis package

Theorem L1 (Bryant, *Some remarks on G₂-structures*, (4.30)):
a nearly parallel G₂-structure `dφ = τ₀ ⋆φ`, `τ₀ ≠ 0`,
on a Riemannian 7-manifold is Einstein with `Ric = (3/8) τ₀² g`.

Compatibility of `φ` with the metric and the orientation is stated with an orthonormal basis
(a *G₂ frame*) in which `φ` has the coefficients `G2.phiC` of the standard form
`φ₀ = -e⁰¹⁶ - e⁰²⁴ + e⁰³⁵ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶`. The volume form is
`vol = -e⁰¹²³⁴⁵⁶`, so a G₂ frame is positively oriented for it exactly when the
orientation of the frame (as an ordered basis) is the *negative* of the manifold orientation.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace NearlyParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]

variable (M) in
/-- `b` is a G₂ frame of the 3-form `φ` at `x` for the orientation `o`: `b` is an orthonormal
basis of `T_xM`, `φ_x(b_i, b_j, b_k) = phiC i j k` for all indices (the standard form
`φ₀`), and `b` is positively oriented for the volume form `vol = -e⁰¹²³⁴⁵⁶`,
i.e. the orientation of `b` is `-o`. -/
def IsG2Frame (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7))
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) : Prop :=
  b.toBasis.orientation = -(o.orientationAt x) ∧
    ∀ i j k : Fin 7, φ x ![b i, b j, b k] = (G2.phiC i j k : ℝ)

variable (M) in
/-- **A nearly parallel G₂-structure** on the oriented Riemannian 7-manifold `M`
("nearly parallel G₂-structure, `dφ = τ₀ ∗φ`"): a smooth 3-form `φ` which admits a
G₂ frame at every point (so the metric of `M` is the metric of `φ` and `o` its orientation), and
satisfies `dφ = τ₀ ⋆φ` for a real constant `τ₀`. The metric is the one of the ambient
`RiemannianBundle` instance; nothing about the map `φ ↦ g_φ` is used. -/
structure NearlyParallelG2 where
  /-- The orientation of `M` used by the Hodge star. -/
  o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7)
  /-- The G₂ 3-form. -/
  φ : TauCeti.SmoothForm 𝓘(ℝ, E7) M ℝ 3
  /-- The torsion constant `τ₀`. -/
  τ₀ : ℝ
  /-- Pointwise compatibility: a G₂ frame exists at every point. -/
  frame : ∀ x : M, ∃ b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x),
    IsG2Frame M o φ.val x b
  /-- The nearly parallel equation `dφ = τ₀ ⋆φ`. -/
  eqn : TauCeti.mextDeriv φ.val = τ₀ • TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ.val

end NearlyParallel
end EinsteinSmallDiameter
