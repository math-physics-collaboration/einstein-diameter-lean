import EinsteinSmallDiameter.Approx.RminLip2
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux1

/-!
# `d(f ∘ π)` in the coframe, single plane region, `cutoff'` bound

* `rml_mfderiv_frame`: for `f : H → ℝ` smooth in the chart near `π p`, `d(f ∘ π)_p = (Σ_a (E_a f) coord_{a+1}) ∘ cofr_p`.
* `rml_covec_norm`: `‖Σ_a c_a coord_{a+1}‖ ≤ M` if `Σ c_a² ≤ M²`.
* `rml_single`: on `{rmin < L_T/4}` exactly one plane is within `L_T/4` and `rmin = rPlane q` on its tube
  (`tubes_disjoint`).
* `rml_cutoff_deriv_bound`: `|cutoff'| ≤ K`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

/-- The covector `Σ_a c_a coord_{a+1}` on `E7`. -/
noncomputable def rmlCov (c : Fin 6 → ℝ) : E7 →L[ℝ] ℝ := ∑ a : Fin 6, c a • E7.coord a.succ

theorem rml_cov_apply (c : Fin 6 → ℝ) (v : E7) : rmlCov c v = ∑ a : Fin 6, c a * E7.coord a.succ v := by
  simp [rmlCov, ContinuousLinearMap.sum_apply]

theorem rml_covec_norm (c : Fin 6 → ℝ) (M : ℝ) (hM : 0 ≤ M) (hc : ∑ a, c a ^ 2 ≤ M ^ 2) : ‖rmlCov c‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun v => ?_)
  rw [rml_cov_apply, Real.norm_eq_abs]
  set g : Fin 6 → ℝ := fun a => E7.coord a.succ v with hg
  have hnv : ‖v‖ ^ 2 = ∑ j : Fin 7, ‖(show EuclideanSpace ℝ (Fin 7) from v) j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (show EuclideanSpace ℝ (Fin 7) from v)
  have hsplit : ∑ j : Fin 7, ‖(show EuclideanSpace ℝ (Fin 7) from v) j‖ ^ 2 =
      ‖(show EuclideanSpace ℝ (Fin 7) from v) 0‖ ^ 2 + ∑ a : Fin 6, ‖(show EuclideanSpace ℝ (Fin 7) from v) a.succ‖ ^ 2 :=
    Fin.sum_univ_succ (fun j : Fin 7 => ‖(show EuclideanSpace ℝ (Fin 7) from v) j‖ ^ 2)
  have hgeq : ∀ a : Fin 6, g a ^ 2 = ‖(show EuclideanSpace ℝ (Fin 7) from v) a.succ‖ ^ 2 := by
    intro a
    have : g a = (show EuclideanSpace ℝ (Fin 7) from v) a.succ := rfl
    rw [this, Real.norm_eq_abs, sq_abs]
  have hv : ∑ a : Fin 6, g a ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hnv, hsplit]
    have h0 : 0 ≤ ‖(show EuclideanSpace ℝ (Fin 7) from v) 0‖ ^ 2 := sq_nonneg _
    simp only [hgeq]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c g
  have hg0 : 0 ≤ ∑ a : Fin 6, g a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ a, c a * g a) ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    calc (∑ a, c a * g a) ^ 2 ≤ (∑ a, c a ^ 2) * ∑ a, g a ^ 2 := hcs
      _ ≤ M ^ 2 * ‖v‖ ^ 2 := mul_le_mul hc hv hg0 (sq_nonneg M)
      _ = (M * ‖v‖) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h1 (mul_nonneg hM (norm_nonneg v))

/-- `d(f∘π)_p = (Σ_a (E_a f)(π p) coord_{a+1}) ∘ cofr_p`. -/
theorem rml_mfderiv_frame (I : ConstructionInput) (p : BulkCover I.D) (f : H → ℝ)
    (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) (toE6 (bulkProj I.D p))) :
    (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => f (bulkProj I.D q)) p : E7 →L[ℝ] ℝ) =
      (rmlCov (fun a => dH f (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a))).comp (cofr I p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨hmd, hmf⟩ := bt_mdiff_flat f _ hf
  have hπ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p :=
    (bt_bulkProj_smooth I.D).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, ℝ)) p hmd hπ
  have hcomp' : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => f (bulkProj I.D q)) p) v =
      (mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) f (bulkProj I.D p)) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p v) :=
    congrArg (fun L => L v) hcomp
  refine hcomp'.trans ((hmf _).trans ?_)
  show (dH f (bulkProj I.D p)) (projD I p v) =
    rmlCov (fun a => dH f (bulkProj I.D p) (frameVec I.P (bulkProj I.D p) a)) (cofr I p v)
  rw [rml_cov_apply]
  refine (bt_lam_expand I.P (bulkProj I.D p) (dH f (bulkProj I.D p)) (projD I p v)).trans ?_
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h2 : E7.coord a.succ (cofr I p v) = eLin I.P (bulkProj I.D p) a (projD I p v) :=
    (coord_cofr I p a.succ v).trans (covAlt_succ I p a v)
  rw [h2]
  ring

end EinsteinSmallDiameter.Approx.RminLip
