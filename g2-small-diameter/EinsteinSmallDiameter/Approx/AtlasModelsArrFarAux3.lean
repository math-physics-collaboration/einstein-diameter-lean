import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux1

/-!
# Array readings, far part, part 3: the isometry `afVec F` and jets under it

* `arrF_afVec_norm`: `afVec F` is an isometry; `arrF_afEq F : E7 ≃ₗᵢ[ℝ] E7` the associated linear isometry equivalence.
* `arrF_pull_phi`: `(afVec F)^*φ₀ = φ₀` (evaluation of the seven monomials, a polynomial identity in the coordinates).
* `arrF_pullL`: `ω ↦ A^*ω` as a continuous linear map of norm `≤ 1` for a linear isometry `A`.
* `arrF_jets_transfer`: jets of `q ↦ L(h(A(q − v)))` at `p` are bounded by those of `h` at `A(p − v)`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- `afVec F` is an isometry (copy of `tra_afVec_norm`). -/
theorem arrF_afVec_norm (F : Fam) (y : E7) : ‖afVec F y‖ = ‖y‖ := by
  have h : ‖afVec F y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [E7.norm_sq_eq, E7.norm_sq_eq]
    cases F <;> simp [afVec, Fin.sum_univ_succ] <;> ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `afVec F` as a linear isometry equivalence. -/
noncomputable def arrF_afEq (F : Fam) : E7 ≃ₗᵢ[ℝ] E7 :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (arrAfL F : E7 →L[ℝ] E7).toLinearMap
      norm_map' := arrF_afVec_norm F } rfl

theorem arrF_afEq_apply (F : Fam) (y : E7) : arrF_afEq F y = afVec F y := rfl

theorem arrF_pull_phi (F : Fam) : pullAlt (arrAfL F) stdPhi = stdPhi := by
  ext v
  simp only [pullAlt, stdPhi, elemForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  cases F <;>
  simp [afVec, arrS_afL_apply, coordTuple, Matrix.det_fin_three] <;> ring

/-- `ω ↦ A^*ω` as a continuous linear map on `Alt k`. -/
noncomputable def arrF_pullL {k : ℕ} (A : E7 →L[ℝ] E7) : Alt k →L[ℝ] Alt k :=
  LinearMap.mkContinuous
    { toFun := fun w => pullAlt A w
      map_add' := fun w η => by ext v; simp [pullAlt]
      map_smul' := fun c w => by ext v; simp [pullAlt] }
    (‖A‖ ^ k) (fun w => by
      have := ContinuousAlternatingMap.norm_compContinuousLinearMap_le w A
      simpa [pullAlt, mul_comm] using this)

theorem arrF_pullL_apply {k : ℕ} (A : E7 →L[ℝ] E7) (w : Alt k) : arrF_pullL A w = pullAlt A w := rfl

theorem arrF_pullL_norm_le {k : ℕ} (A : E7 →L[ℝ] E7) (hA : ‖A‖ ≤ 1) : ‖(arrF_pullL A : Alt k →L[ℝ] Alt k)‖ ≤ 1 := by
  refine (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans ?_
  exact pow_le_one₀ (norm_nonneg _) hA

theorem arrF_afL_norm_le (F : Fam) : ‖arrAfL F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [arrS_afL_apply, one_mul, arrF_afVec_norm]

/-- Jets under `q ↦ L (h (A (q - v)))`. -/
theorem arrF_jets_transfer (Aeq : E7 ≃ₗᵢ[ℝ] E7) (L : Alt 3 →L[ℝ] Alt 3) (hL : ‖L‖ ≤ 1) (h : E7 → Alt 3) (v p : E7)
    {j : ℕ} (hh : ContDiffAt ℝ j h (Aeq (p - v))) :
    ‖iteratedFDeriv ℝ j (fun q => L (h (Aeq (q - v)))) p‖ ≤ ‖iteratedFDeriv ℝ j h (Aeq (p - v))‖ := by
  have hG : ContDiffAt ℝ j (fun q => h (Aeq (q - v))) p := by
    have : ContDiffAt ℝ j (fun q : E7 => Aeq (q - v)) p :=
      (Aeq.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact hh.comp p this
  have h1 := L.norm_iteratedFDeriv_comp_left (f := fun q => h (Aeq (q - v))) (x := p) (n := j) hG
    (by exact_mod_cast le_rfl)
  have e : iteratedFDeriv ℝ j (fun q => h (Aeq (q - v))) p = iteratedFDeriv ℝ j (h ∘ Aeq) (p + -v) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-v) p (f := h ∘ Aeq)
    simpa [sub_eq_add_neg] using this
  have e2 : ‖iteratedFDeriv ℝ j (h ∘ Aeq) (p + -v)‖ = ‖iteratedFDeriv ℝ j h (Aeq (p - v))‖ := by
    rw [Aeq.norm_iteratedFDeriv_comp_right h (p + -v) j, ← sub_eq_add_neg]
  have e3 : (L ∘ fun q => h (Aeq (q - v))) = fun q => L (h (Aeq (q - v))) := rfl
  rw [e3] at h1
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun q => h (Aeq (q - v))) p‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fun q => h (Aeq (q - v))) p‖ := by gcongr
    _ = _ := by rw [one_mul, e, e2]

end Approx
end EinsteinSmallDiameter
