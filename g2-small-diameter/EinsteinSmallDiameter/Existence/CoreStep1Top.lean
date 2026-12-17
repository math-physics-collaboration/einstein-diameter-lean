import EinsteinSmallDiameter.Existence.CoreStep1Harm
import EinsteinSmallDiameter.Existence.CoreStep1U

/-!
# `fN_regular_prodHarmonic'` and `corevector_u_prodHarmonic'` (Step 1 scalar parts)

Proved from `CoreStep1.codiff1_d_eq_neg_prodLaplacian`,
`CoreStep1Harm.fN_codiff_zero'` and `CoreStep1U.u_codiff_zero'`. Used by `CoreLiouville`.
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- `CoreKernel.fN_regular_prodHarmonic`. -/
theorem fN_regular_prodHarmonic' {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η) :
    (Continuous fun q : E3 × Y.ah.Y => CoreKernel.fN Y η (q.1, q.2)) ∧
      (∀ y, ContDiff ℝ 2 (fun x => CoreKernel.fN Y η (x, y))) ∧
      (∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (fun y => CoreKernel.fN Y η (x, y))) ∧
      ∀ x y, prodLaplacian Y (fun x y => CoreKernel.fN Y η (x, y)) x y = 0 := by
  have hs := fN_smooth Y hη
  refine ⟨hs.continuous, fun y => CoreProduct.contDiff_slice_x Y hs y,
    fun x => CoreProduct.contMDiff_slice_y Y hs x, fun x y => ?_⟩
  have h1 := codiff1_d_eq_neg_prodLaplacian Y hs x y
  rw [CoreStep1Harm.fN_codiff_zero' Y hη hker] at h1
  linarith

/-- `CoreVector.corevector_u_prodHarmonic`. -/
theorem corevector_u_prodHarmonic' (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p)
    (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiN Y) V u) :
    ∀ x y, prodLaplacian Y (fun x y => u (x, y)) x y = 0 := by
  intro x y
  have h1 := codiff1_d_eq_neg_prodLaplacian Y hu x y
  rw [CoreStep1U.u_codiff_zero' Y V u hV hu hker] at h1
  linarith

end CoreStep1
end Existence
end EinsteinSmallDiameter
