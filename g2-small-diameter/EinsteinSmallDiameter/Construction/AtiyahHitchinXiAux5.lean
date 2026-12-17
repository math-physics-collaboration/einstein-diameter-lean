import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux3
import EinsteinSmallDiameter.Construction.AHRicciFlat
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace EinsteinSmallDiameter.Construction.AHXiAux5
open EinsteinSmallDiameter.Construction AHEndModel AHXiAux2 AHXiAux3

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData) (j : Fin 3)

theorem gen_killing : IsKillingField 𝓘₄ (gen AH j) :=
  ((isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘₄)).2
    ⟨xi_smooth' AH j, diag_killing_at AH j⟩

theorem laplace_gen (y : AH.Y) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    laplaceBeltrami 𝓘₄ (fun z ↦ @inner ℝ (TangentSpace 𝓘₄ z) _ (gen AH j z) (gen AH j z)) y =
      2 * ∑ a, ‖leviCivitaConnection 𝓘₄ AH.Y (gen AH j) y (e a)‖ ^ 2 := by
  have hf : (fun z ↦ @inner ℝ (TangentSpace 𝓘₄ z) _ (gen AH j z) (gen AH j z)) =
      fun z ↦ ‖gen AH j z‖ ^ 2 := funext fun z => real_inner_self_eq_norm_sq _
  rw [hf, laplaceBeltrami_eq_sum_hessian 𝓘₄ _ y e]
  have hH := fun a => (isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄).hessian_norm_sq
    (xi_smooth' AH j) y (e a) (e a)
  have hcov := isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄
  have ht := torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘₄
  have hK := gen_killing AH j
  set cov := leviCivitaConnection 𝓘₄ AH.Y with hcovdef
  have hric : ∑ a, inner ℝ (e a) (cov.curvatureTensor y (e a) (gen AH j y) (gen AH j y)) = 0 := by
    rw [← cov.ricciTensor_eq_sum_inner y e, AHRicciFlat.ricciFlat AH y]
    rfl
  have hterm : ∀ a, inner ℝ (cov.secondCovariantDerivative cov (gen AH j) y (e a) (e a)) (gen AH j y) =
      -inner ℝ (e a) (cov.curvatureTensor y (e a) (gen AH j y) (gen AH j y)) := fun a => by
    rw [hK.secondCovariantDerivative_eq_curvatureTensor hcov ht y (e a) (e a)]
    exact hcov.inner_curvatureTensor_eq_neg y _ _ _ _
  have hS : ∑ a, inner ℝ (cov.secondCovariantDerivative cov (gen AH j) y (e a) (e a)) (gen AH j y) = 0 := by
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_neg_distrib, hric, neg_zero]
  rw [Finset.sum_congr rfl fun a _ => hH a, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hS, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_self_eq_norm_sq]

end EinsteinSmallDiameter.Construction.AHXiAux5
