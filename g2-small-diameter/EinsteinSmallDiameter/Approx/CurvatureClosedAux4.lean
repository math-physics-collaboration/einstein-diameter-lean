import EinsteinSmallDiameter.Approx.CurvatureClosedAux
import Mathlib.GroupTheory.Perm.Fin

/-!
# Helper algebra for the closedness sub-lemmas: evaluation of `(1,2)` and `(2,1)` wedges on
triples of `E6` (copied from `Existence/CorePhiNAlgebra.lean`, which is for `E7`).
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace D4
open Construction Nil ContinuousAlternatingMap

theorem sum_perm3 (F : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • F (σ 0) (σ 1) (σ 2) =
      F 0 1 2 - F 0 2 1 - F 1 0 2 + F 1 2 0 + F 2 0 1 - F 2 1 0 := by
  have h : ∀ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) =
      F (σ 0) (σ (Fin.succ 0)) (σ (Fin.succ (Fin.succ 0))) := fun _ => rfl
  simp only [h]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Equiv.toEmbedding_apply, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp (config := {decide := true}) [Equiv.swap_apply_def]
  ring

theorem alt2_swap (b : E6 [⋀^Fin 2]→L[ℝ] ℝ) (x y : E6) : b ![y, x] = - b ![x, y] := by
  have h := b.toAlternatingMap.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have e : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem wedge12_apply (a : E6 [⋀^Fin 1]→L[ℝ] ℝ) (b : E6 [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E6) :
    (wedge a b : E6 [⋀^Fin 3]→L[ℝ] ℝ) ![u, v, w] = a ![u] * b ![v, w]
      - a ![v] * b ![u, w] + a ![w] * b ![u, v] := by
  rw [wedge_def, pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (1 + 2)), (fun i : Fin 1 => ![u, v, w] (σ (Fin.castAdd 2 i))) = ![![u, v, w] (σ 0)] := by
    intro σ; funext i; fin_cases i; rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (1 + 2)),
      (fun j : Fin 2 => ![u, v, w] (σ (Fin.natAdd 1 j))) = ![![u, v, w] (σ 1), ![u, v, w] (σ 2)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm3 (fun i j k => a ![![u, v, w] i] * b ![![u, v, w] j, ![u, v, w] k])
  rw [this]
  have e1 := alt2_swap b v w
  have e2 := alt2_swap b u w
  have e3 := alt2_swap b u v
  simp only [Nat.factorial, smul_eq_mul]
  simp
  rw [e1, e2, e3]
  norm_num
  ring

theorem wedge21_apply (b : E6 [⋀^Fin 2]→L[ℝ] ℝ) (a : E6 [⋀^Fin 1]→L[ℝ] ℝ) (u v w : E6) :
    (wedge b a : E6 [⋀^Fin 3]→L[ℝ] ℝ) ![u, v, w] = b ![u, v] * a ![w]
      - b ![u, w] * a ![v] + b ![v, w] * a ![u] := by
  rw [wedge_def, pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (2 + 1)), (fun i : Fin 2 => ![u, v, w] (σ (Fin.castAdd 1 i))) = ![![u, v, w] (σ 0), ![u, v, w] (σ 1)] := by
    intro σ; funext i; fin_cases i <;> rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (2 + 1)),
      (fun j : Fin 1 => ![u, v, w] (σ (Fin.natAdd 2 j))) = ![![u, v, w] (σ 2)] := by
    intro σ; funext j; fin_cases j; rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm3 (fun i j k => b ![![u, v, w] i, ![u, v, w] j] * a ![![u, v, w] k])
  rw [this]
  have e1 := alt2_swap b v w
  have e2 := alt2_swap b u w
  have e3 := alt2_swap b u v
  simp only [Nat.factorial, smul_eq_mul]
  simp
  rw [e1, e2, e3]
  norm_num
  ring


/-- Pointwise version of `extDeriv_oneForm` (differentiable at the point only). -/
theorem extDeriv_oneForm_at (L : E6 → (E6 →L[ℝ] ℝ)) {z : E6} (hL : DifferentiableAt ℝ L z) (a b : E6) :
    extDeriv (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (L z)) z ![a, b] =
      fderiv ℝ (fun z => L z b) z a - fderiv ℝ (fun z => L z a) z b := by
  have hd : DifferentiableAt ℝ (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (L z)) z :=
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E6) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt).comp z hL :)
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  have h0 : (Fin.removeNth 0 ![a, b]) = ![b] := by
    ext i; fin_cases i; rfl
  have h1 : (Fin.removeNth 1 ![a, b]) = ![a] := by
    ext i; fin_cases i; rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  simp [sub_eq_add_neg]

/-- Leibniz rule for `d(A ∧ B)` of two families of covectors, evaluated on a triple. -/
theorem extDeriv_wedge2_apply (A B : E6 → E6 →L[ℝ] ℝ) (z u v w : E6)
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    extDeriv (fun z => wedge2 (A z) (B z)) z ![u, v, w] =
      ((fderiv ℝ (fun z => A z v) z u - fderiv ℝ (fun z => A z u) z v) * B z w
        - (fderiv ℝ (fun z => A z w) z u - fderiv ℝ (fun z => A z u) z w) * B z v
        + (fderiv ℝ (fun z => A z w) z v - fderiv ℝ (fun z => A z v) z w) * B z u)
      - (A z u * (fderiv ℝ (fun z => B z w) z v - fderiv ℝ (fun z => B z v) z w)
        - A z v * (fderiv ℝ (fun z => B z w) z u - fderiv ℝ (fun z => B z u) z w)
        + A z w * (fderiv ℝ (fun z => B z v) z u - fderiv ℝ (fun z => B z u) z v)) := by
  have hal : ∀ L : E6 → E6 →L[ℝ] ℝ, DifferentiableAt ℝ L z →
      DifferentiableAt ℝ (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (L z)) z :=
    fun L hL => ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E6) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt).comp z hL
  have h := TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (hal A hA) (hal B hB) ![u, v, w]
  have hc1 : (![u, v, w] ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) = ![u, v, w] := by
    funext i; fin_cases i <;> rfl
  have hfun : (fun z => wedge2 (A z) (B z)) = fun z => pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (A z))
      (ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (B z)) := by
    funext z; rw [wedge2, wedge_def]; rfl
  rw [hfun, h]
  simp only [← wedge_def]
  erw [hc1]
  rw [wedge21_apply, wedge12_apply]
  simp only [extDeriv_oneForm_at A hA, extDeriv_oneForm_at B hB,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one]
  ring


end D4
end Curv
end Approx
end EinsteinSmallDiameter
