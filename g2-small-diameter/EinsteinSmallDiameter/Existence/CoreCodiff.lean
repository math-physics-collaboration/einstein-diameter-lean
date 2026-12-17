import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreCodiffAux1
import TauCeti.Geometry.Manifold.Riemannian.Codifferential

/-!
# The codifferential in an orthonormal frame on the Atiyah–Hitchin factor (shared lemma)

One generic lemma, used by
* `CoreVectorAux.hodgeBochner1` (Bochner for 1-forms; degrees 1 and 2),
* `CoreAsd.closed_coclosed_frame` (degree 2),
* `CoreStep2.hodgeLaplacian_wedge_W` (degrees 2 and 3).

Statement: Tau Ceti's Hodge-star codifferential `d* = (-1)^{m(k+2)+1} ⋆ d ⋆` (here `m = 4`, so
`d* = -⋆d⋆` in every degree) equals minus the trace of the Levi-Civita covariant derivative:
`(d*β)(w₁,…,w_k) = -Σₐ (∇_{eₐ}β)(eₐ, w₁,…,w_k)` for any orthonormal basis `e` of `T_xY`.

The flat case fixes all signs and normalisations; the curved identity has no
curvature term since it is first order; both orientations give the same
result because `⋆` occurs twice.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle CovariantDerivative

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreCodiff

open Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- **Lemma (shared).** The codifferential of a smooth `(k+1)`-form on the
Atiyah–Hitchin factor, in an orthonormal basis `b` of `T_xY`:
`(d*β)_x(w) = -Σₐ (∇_{bₐ}β)_x(bₐ, w)` (`∇` = `Form4.covForm`, Levi-Civita).
Valid for every `k` with `k + 1 + l = 4` (degrees 1 to 4); the orientation is irrelevant.

Proof plan.
1. Both sides are independent of the orthonormal basis (`covForm` is tensorial in the direction and
   multilinear; `Σₐ T(bₐ, bₐ)` is the metric trace) — so take `b` with fields `Eₐ` parallel at `x`
   (`Form4.exists_parallelAt` on each `bₐ`), and also extend the `wᵢ` parallel at `x`.
2. `codifferential_apply`: `d*β = -⋆ d ⋆β` (sign `(-1)^(4(k+2)+1) = -1`).
3. `⋆` commutes with `∇` (the Levi-Civita connection preserves the metric and the orientation;
   pointwise `⋆` is built from the metric and `riemannianVolumeForm`). At `x`, with the parallel
   fields: `(∇_v ⋆β)(E…) = v((⋆β)(E…))` by `Form4.covForm_apply_of_parallelAt`, and
   `(⋆β)(E_{J}) = ±β(E_{Jᶜ})` with the constant shuffle sign of `Orientation.formHodgeStar` on an
   orthonormal frame (the fields `Eₐ` are orthonormal at `x` only, but the derivative at `x` of
   `y ↦ ⟪Eₐ y, E_b y⟫` vanishes since they are parallel at `x`; same for the volume form).
4. `d = alt ∇` (`Form4.mextDeriv_eq_alt_covForm`) for `d⋆β`, then `⋆` again; the shuffle signs
   combine to `-Σₐ ∇_{Eₐ}β(Eₐ, …)` exactly as in the flat computation.
Alternative for degree 1 only: `d*β = -div β♯` and Tau Ceti's divergence lemmas
(`TauCeti.Manifold.laplaceBeltrami` = `div grad`). -/
theorem codifferential_frame (AH : AtiyahHitchinData) {k l : ℕ} (hkl : k + 1 + l = 4)
    (β : TauCeti.SmoothForm 𝓘₄ AH.Y ℝ (k + 1)) (x : AH.Y)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (w : Fin k → TangentSpace 𝓘₄ x) :
    (TauCeti.SmoothForm.codifferential AH.orientation hkl β).val x w =
      -∑ a, Form4.covForm β.val x (b a) (Fin.cons (b a) w) :=
  Form4.codifferential_frame_aux AH.orientation hkl β x b w

end CoreCodiff
end Existence
end EinsteinSmallDiameter
