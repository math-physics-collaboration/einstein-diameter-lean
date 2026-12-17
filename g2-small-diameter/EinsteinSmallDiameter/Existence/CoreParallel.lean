import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux4

/-!
# Parallelism of the hyperkähler triple (`∇Wᵢ = 0`)

Needed by Step 2 of the core Liouville proposition (`CoreKernel.core_step2`: the self-dual parts `⟨νᵢ, Wⱼ⟩` are scalar
solutions because the `Wⱼ` are parallel). Stated with the 4-dimensional form connection
`Form4.covForm` of `CoreRicciFlatAux2.lean` (the `ricciFlat` calculus); the lemma `nabla_W_eq_zero`
is exactly this statement.
-/

open scoped Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreParallel

open Construction

/-- **Hitchin's lemma, first half (see `CoreRicciFlatAux4.W_parallel'`).** The Kähler forms of `Y`
are parallel: `∇Wᵢ = 0` for the Levi-Civita connection.
Proof plan: at `x`, a frame parallel at `x`
(`Form4.exists_parallelAt`); `dWᵢ = 0` gives the cyclic condition (`Form4.mextDeriv_eq_alt_covForm`);
differentiating the quaternion relations `Σₐ Wᵢ(u,eₐ)Wⱼ(eₐ,v) = −δᵢⱼ g(u,v) + C_{ijk} W_k(u,v)` gives
the second; `CoreRicciFlatAux.torsion_zero` (rank 72) gives `∇Wᵢ = 0`. -/
theorem W_parallel (Y : CoreY) (i : Fin 3) (x : Y.ah.Y) (v : TangentSpace 𝓘(ℝ, E4) x) :
    Form4.covForm (Y.ah.W i : TauCeti.RoughForm 𝓘(ℝ, E4) Y.ah.Y ℝ 2) x v = 0 := by
  exact CoreRicciFlatAux4.W_parallel' Y i x v

end CoreParallel
end Existence
end EinsteinSmallDiameter
