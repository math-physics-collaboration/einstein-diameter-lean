import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxBarrier
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein

/-!
# Coordinate Christoffel symbols and Riemann components (definitions for `curv_le_of_end`)

`dP`, `coordGamma`, `coordRiem`, `coordRm`, `normSqP`: Christoffel symbols and Riemann components of a metric given by its
coefficient functions `P` in the real basis of `ℂ²`.
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- `∂_i P_{ab}` (direction `i` of the real basis). -/
noncomputable def dP (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (i a b : Fin 4) : ℝ :=
  fderiv ℝ (fun w => P w a b) z (basis i)

/-- Christoffel symbols `Γ^k_{ij} = ½ ∑_l g^{kl}(∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def coordGamma (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (k i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ l : Fin 4, (Matrix.of (P z))⁻¹ k l * (dP P z i j l + dP P z j i l - dP P z l i j)

/-- Riemann components: `R(∂_i, ∂_j) ∂_k = ∑_l coordRiem l k i j ∂_l`,
`R^l_{kij} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^l_{im}Γ^m_{jk} - Γ^l_{jm}Γ^m_{ik}`. -/
noncomputable def coordRiem (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (l k i j : Fin 4) : ℝ :=
  fderiv ℝ (fun w => coordGamma P w l j k) z (basis i) - fderiv ℝ (fun w => coordGamma P w l i k) z (basis j) +
    ∑ m : Fin 4, (coordGamma P z l i m * coordGamma P z m j k - coordGamma P z l j m * coordGamma P z m i k)

/-- `R(x,y)w` in coordinates. -/
noncomputable def coordRm (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (x y w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => ∑ i, ∑ j, ∑ k, coordRiem P z l k i j * x i * y j * w k

/-- The squared `P`-norm of a coordinate vector. -/
noncomputable def normSqP (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (x : Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, P z a b * x a * x b

end EinsteinSmallDiameter.Construction.AHEndAux
