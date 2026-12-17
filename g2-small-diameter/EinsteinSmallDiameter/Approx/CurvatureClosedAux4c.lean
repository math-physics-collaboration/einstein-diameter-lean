import EinsteinSmallDiameter.Approx.CurvatureClosedAux4b
import EinsteinSmallDiameter.Approx.CurvatureClosedAux3a

/-!
# S4: `Σ_F (Φ_F⁻¹)^* e⁴⁵⁶ = ReΩ₀`

Transport of `e⁴⁵⁶` by the polynomial maps `psiE F` (`Φ_F⁻¹` in the chart), evaluated on a triple of vectors.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Curv.CS

lemma psiE_F3_0 (z : E6) : psiE Fam.F3 z 0 = z 0 - z 2 - z 4 + 2 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F3_1 (z : E6) : psiE Fam.F3 z 1 = 1 - z 3 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F3_2 (z : E6) : psiE Fam.F3 z 2 = 1 - z 4 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F3_3 (z : E6) : psiE Fam.F3 z 3 = z 1 - 1 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F3_4 (z : E6) : psiE Fam.F3 z 4 = z 2 - 1 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F3_5 (z : E6) : psiE Fam.F3 z 5 = z 5 + (z 1 - 1) * (1 - z 4) + (z 2 - 1) * (1 - z 3) + (1 - z 3) + (1 - z 4) - 3 := by
  simp [psiE, Phi, phi3_inv_apply, Phi3inv]

lemma psiE_F1_0 (z : E6) : psiE Fam.F1 z 0 = -z 5 + (-z 3) * (1 - z 2) + z 3 := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F1_1 (z : E6) : psiE Fam.F1 z 1 = -z 3 := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F1_2 (z : E6) : psiE Fam.F1 z 2 = 1 - z 2 := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F1_3 (z : E6) : psiE Fam.F1 z 3 = z 1 := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F1_4 (z : E6) : psiE Fam.F1 z 4 = 1 - z 4 := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F1_5 (z : E6) : psiE Fam.F1 z 5 = z 0 + z 1 * (1 - z 2) := by
  simp [psiE, Phi, phi1_inv_apply, Phi1inv]

lemma psiE_F2_0 (z : E6) : psiE Fam.F2 z 0 = (z 3 - 1) * z 2 + z 4 - z 5 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F2_1 (z : E6) : psiE Fam.F2 z 1 = z 1 - 1 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F2_2 (z : E6) : psiE Fam.F2 z 2 = -z 4 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F2_3 (z : E6) : psiE Fam.F2 z 3 = z 3 - 1 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F2_4 (z : E6) : psiE Fam.F2 z 4 = z 2 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F2_5 (z : E6) : psiE Fam.F2 z 5 = z 0 + (z 3 - 1) * (-z 4) - z 2 - z 4 := by
  simp [psiE, Phi, phi2_inv_apply, Phi2inv]

lemma psiE_F0 (z : E6) : psiE Fam.F0 z = z := by simp [psiE, Phi]

lemma fderiv_psiE_comp (F : Fam) (i : Fin 6) (z x : E6) :
    (fderiv ℝ (psiE F) z x) i = fderiv ℝ (fun w : E6 => psiE F w i) z x := by
  have hf : DifferentiableAt ℝ (psiE F) z := ((contDiff_psiE F).differentiable (by simp)) z
  have h := ((EuclideanSpace.proj i : E6 →L[ℝ] ℝ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have h2 : (fderiv ℝ (fun w : E6 => psiE F w i) z) = (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).comp (fderiv ℝ (psiE F) z) := h
  rw [h2]; rfl

lemma pull3_e456_apply (P : Params) (F : Fam) (z u v w : E6) :
    pull3 (⇑(Phi F)⁻¹) (e456' P) (toE6.symm z) ![u, v, w] =
      e3 P (toE6.symm (psiE F z)) 3 4 5
        ![fderiv ℝ (psiE F) z u, fderiv ℝ (psiE F) z v, fderiv ℝ (psiE F) z w] := by
  have hc : (toE6 ∘ ⇑(Phi F)⁻¹ ∘ toE6.symm) = psiE F := rfl
  have hv : (fun i : Fin 3 => fderiv ℝ (psiE F) z (![u, v, w] i)) =
      ![fderiv ℝ (psiE F) z u, fderiv ℝ (psiE F) z v, fderiv ℝ (psiE F) z w] := by
    funext i; fin_cases i <;> rfl
  simp only [pull3, hc, Equiv.apply_symm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, ContinuousLinearMap.coe_coe]
  have e : e456' P ((Phi F)⁻¹ (toE6.symm z)) = e3 P (toE6.symm (psiE F z)) 3 4 5 := by
    simp [e456', psiE]
  rw [e]
  exact congrArg _ hv

/-- **(S4)** `Σ_F (Φ_F⁻¹)^* e⁴⁵⁶ = ReΩ₀` (`Σ_F T_F`, `BulkAlgebra`, transport of the coframe). -/
theorem sum_pull_e456 (P : Params) (y : H) :
    ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam), pull3 (⇑(Phi F)⁻¹) (e456' P) y = reO0 P y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hn : ∀ (a : Fam) (s : Finset Fam), a ∉ s → ∑ F ∈ insert a s, pull3 (⇑(Phi F)⁻¹) (e456' P) (toE6.symm z) =
    pull3 (⇑(Phi a)⁻¹) (e456' P) (toE6.symm z) + ∑ F ∈ s, pull3 (⇑(Phi F)⁻¹) (e456' P) (toE6.symm z) :=
    fun a s h => Finset.sum_insert h
  rw [hn _ _ (by decide), hn _ _ (by decide), hn _ _ (by decide), Finset.sum_singleton]
  simp only [ContinuousAlternatingMap.add_apply, pull3_e456_apply]
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  simp only [reO0, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, D4.e3_apply]
  simp only [D4.eLin_five_apply, D4.eLin_zero_apply, D4.eLin_mid_apply P 1 (by decide) (by decide),
    D4.eLin_mid_apply P 2 (by decide) (by decide), D4.eLin_mid_apply P 3 (by decide) (by decide),
    D4.eLin_mid_apply P 4 (by decide) (by decide), fderiv_psiE_comp]
  simp only [psiE_F0, psiE_F3_0, psiE_F3_1, psiE_F3_2, psiE_F3_3, psiE_F3_4, psiE_F3_5,
    psiE_F1_0, psiE_F1_1, psiE_F1_2, psiE_F1_3, psiE_F1_4, psiE_F1_5,
    psiE_F2_0, psiE_F2_1, psiE_F2_2, psiE_F2_3, psiE_F2_4, psiE_F2_5]
  simp (disch := first | fun_prop | exact c _) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_neg, fderiv_sub_const,
    fderiv_const, fderiv_fun_const, fderiv_const_apply, fderiv_coord,
    add_apply, sub_apply, smul_apply, neg_apply, Pi.zero_apply, zero_apply, smul_eq_mul]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  ring

end CD
end Curv
end Approx
end EinsteinSmallDiameter
