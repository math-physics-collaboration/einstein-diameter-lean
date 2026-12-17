import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The global input of the construction: an equivariant prequantum circle bundle (generic statement)

The circle bundle
`𝒫 → B` with involution `σ̂`, and a connection `θ` with curvature `F`, `σ̂*θ = −θ`.

This file states, for a general manifold `B` with a closed 2-form `F` and a group `G` acting on `B`
with an orientation character `w : G →* ℤˣ`, what it means to have a principal circle bundle over `B`
with a connection of curvature `F` on which `G` acts by lifts that preserve (`w = 1`) or reverse
(`w = −1`) the fibres and transform the connection by `w`. In the application `B` is
the complement `H°` of the planes (`Construction/Complement.lean`), `G = Π̂`, `w(π) = −1` iff
`π ∈ Π̂ ∖ Π`; the bulk of `M` is `G \ P|_{r > R}`. The application is not stated in this file,
because `H` has no smooth structure at this point of the development.

The *existence* of such a datum for the curvature `F` of the construction (for suitable small constants `x, y`) is the one
non-explicit statement of the construction (together with the generic engine). The
near-plane clause (`Υ_P`) is not included here; it is derived from this datum.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction

/-- **Equivariant prequantum datum** (clauses (i)–(iii)). Over a smooth manifold `B`
(model `IB`) with a 2-form `F`, a group `G` acting on `B` by `act`, an orientation character `w`,
and a fibre length `2π g_s`: a manifold `P` (model `IP`) with a free circle action `rot` (period `2π`)
making `proj : P → B` a principal bundle, a connection form `θ` with `θ(∂_t rot) = g_s`,
`rot_t^* θ = θ`, `dθ = proj^* F`, and lifts of the `G`-action with
`lift g ∘ rot_t = rot_{w(g) t} ∘ lift g` and `(lift g)^* θ = w(g) θ`. -/
structure EqPrequantumDatum {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type) [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    (F : TauCeti.SmoothForm IB B ℝ 2)
    (G : Type) [Group G] (act : G →* Equiv.Perm B) (w : G →* ℤˣ) (gs : ℝ)
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) where
  /-- The total space. -/
  P : Type
  [topologicalSpace : TopologicalSpace P]
  [chartedSpace : ChartedSpace HP P]
  [isManifold : IsManifold IP ∞ P]
  /-- `P` is Hausdorff (true for a principal bundle over a Hausdorff base; included so that
  quotients of `P` are Hausdorff without a separate argument). -/
  [t2Space : T2Space P]
  /-- `P` is second countable (true over a second-countable base with compact fibres). -/
  [secondCountable : SecondCountableTopology P]
  /-- The bundle projection. -/
  proj : P → B
  proj_smooth : ContMDiff IP IB ∞ proj
  proj_surjective : Function.Surjective proj
  /-- The circle action, written as an `ℝ`-action of period `2π`. -/
  rot : ℝ → P → P
  rot_smooth_joint : ContMDiff (𝓘(ℝ, ℝ).prod IP) IP ∞ fun q : ℝ × P ↦ rot q.1 q.2
  rot_smooth : ∀ t, ContMDiff IP IP ∞ (rot t)
  rot_zero : ∀ p, rot 0 p = p
  rot_add : ∀ s t p, rot (s + t) p = rot s (rot t p)
  rot_two_pi : ∀ p, rot (2 * Real.pi) p = p
  /-- The action is free modulo `2πℤ`. -/
  rot_free : ∀ t p, rot t p = p → ∃ n : ℤ, t = 2 * Real.pi * n
  proj_rot : ∀ t p, proj (rot t p) = proj p
  /-- The fibres are the orbits. -/
  fibre_orbit : ∀ p q, proj p = proj q → ∃ t, q = rot t p
  /-- Local smooth sections (local triviality). -/
  local_section : ∀ b : B, ∃ U ∈ nhds b, ∃ s : B → P,
    ContMDiffOn IB IP ∞ s U ∧ ∀ x ∈ U, proj (s x) = x
  /-- The connection form. -/
  θ : TauCeti.SmoothForm IP P ℝ 1
  /-- `θ` takes the value `g_s` on the generator of the circle action (fibres of length `2π g_s`). -/
  θ_generator : ∀ p, θ.val p ![mfderiv 𝓘(ℝ, ℝ) IP (fun t ↦ rot t p) 0 (1 : ℝ)] = gs
  /-- `θ` is invariant under the circle action. -/
  θ_rot : ∀ t, TauCeti.SmoothForm.mpullback (rot t) (rot_smooth t) θ = θ
  /-- The curvature: `dθ = proj^* F`. -/
  dθ : TauCeti.mextDerivₗ IP 1 θ = TauCeti.SmoothForm.mpullback proj proj_smooth F
  /-- The lifted action of `G`. -/
  lift : G → P → P
  lift_smooth : ∀ g, ContMDiff IP IP ∞ (lift g)
  lift_one : ∀ p, lift 1 p = p
  lift_mul : ∀ g h p, lift (g * h) p = lift g (lift h p)
  proj_lift : ∀ g p, proj (lift g p) = act g (proj p)
  /-- Lifts commute with the circle action up to the orientation character. -/
  lift_rot : ∀ g t p, lift g (rot t p) = rot (((w g : ℤ) : ℝ) * t) (lift g p)
  /-- Lifts transform the connection by the orientation character. -/
  lift_θ : ∀ g, TauCeti.SmoothForm.mpullback (lift g) (lift_smooth g) θ = ((w g : ℤ) : ℝ) • θ

attribute [instance] EqPrequantumDatum.topologicalSpace EqPrequantumDatum.chartedSpace
  EqPrequantumDatum.isManifold EqPrequantumDatum.t2Space EqPrequantumDatum.secondCountable

end EinsteinSmallDiameter.Construction
