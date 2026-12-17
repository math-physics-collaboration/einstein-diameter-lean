import EinsteinSmallDiameter.Existence.CoreModelForm
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux3
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import EinsteinSmallDiameter.Construction.AHRicciFlat

/-!
# Hitchin's lemma for a `CoreY`

The proofs are in `Construction/AHRicciFlat.lean`, for a bare `AH : AtiyahHitchinData`. This
file states them for `Y : CoreY`, as one-line corollaries applied to `Y.ah`:
`W_parallel'` (`∇W_i = 0`), `ricciFlat'` (`Ric = 0`), `quat_facts`, `adapted_frame`, `curv_W`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreRicciFlatAux4
open Construction ContinuousAlternatingMap

/-- Pointwise quaternionic relations for the endomorphisms `I_i` of the hyperkähler triple of `Y`
at every point: skewness, `I₀² = I₁² = -1`, `I₁I₀ = -I₀I₁`, and `I₀I₁ = -I₂`. -/
theorem quat_facts (Y : CoreY) (y : Y.ah.Y) :
    (∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), ⟪Y.ah.I i y u, v⟫_ℝ = -⟪Y.ah.I i y v, u⟫_ℝ) ∧
    (∀ v, Y.ah.I 0 y (Y.ah.I 0 y v) = -v) ∧ (∀ v, Y.ah.I 1 y (Y.ah.I 1 y v) = -v) ∧
    (∀ v, Y.ah.I 1 y (Y.ah.I 0 y v) = -Y.ah.I 0 y (Y.ah.I 1 y v)) ∧
    (∀ v, Y.ah.I 0 y (Y.ah.I 1 y v) = -Y.ah.I 2 y v) :=
  AHRicciFlat.quat_facts Y.ah y

/-- **Adapted frame.** At every point there is an orthonormal basis `F` of the tangent space in which
`W_i(F a, F b) = Jstd i a b` (the matrices of `CoreRicciFlatAux.Jstd`). -/
theorem adapted_frame (Y : CoreY) (x : Y.ah.Y) :
    ∃ F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x),
      ∀ i a b, (Y.ah.W i).val x ![F a, F b] = CoreRicciFlatAux.Jstd i a b :=
  AHRicciFlat.adapted_frame Y.ah x

/-- **Hitchin's lemma, first half: the Kähler forms of `Y` are parallel**, `∇W_i = 0`. Same statement
as `CoreParallel.W_parallel`. -/
theorem W_parallel' (Y : CoreY) (i : Fin 3) (x : Y.ah.Y) (v : TangentSpace 𝓘(ℝ, E4) x) :
    Form4.covForm (Y.ah.W i : TauCeti.RoughForm 𝓘(ℝ, E4) Y.ah.Y ℝ 2) x v = 0 :=
  AHRicciFlat.W_parallel Y.ah i x v

/-- **`R(u,v)` kills `W_i`**: `W_i(R(u,v)p, q) + W_i(p, R(u,v)q) = 0`. -/
theorem curv_W (Y : CoreY) (i : Fin 3) (x : Y.ah.Y) (u v p q : TangentSpace 𝓘(ℝ, E4) x) :
    (Y.ah.W i).val x ![(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) Y.ah.Y).curvatureTensor
        x u v p, q] +
      (Y.ah.W i).val x ![p, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) Y.ah.Y).curvatureTensor
        x u v q] = 0 :=
  AHRicciFlat.curv_W Y.ah i x u v p q

/-- **`ricciFlat'`: Hitchin's lemma** with exactly the statement of `CoreY.ricciFlat`. -/
theorem ricciFlat' (Y : CoreY) (y : Y.ah.Y) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) Y.ah.Y).ricciTensor y = 0 :=
  AHRicciFlat.ricciFlat Y.ah y

end CoreRicciFlatAux4
end Existence
end EinsteinSmallDiameter
