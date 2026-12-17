import EinsteinSmallDiameter.Approx.ExtGammaMatchAux27

/-!
# `ExtGammaMatchAux28`: the derivative of `ζ_i` along the chart, and `alt(a ⊗ ψ) = a ∧ ψ`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem altU_eq_wedge12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E →L[ℝ] ℝ)
    (ψ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight ψ) : E [⋀^Fin 3]→L[ℝ] ℝ) =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) a) ψ := by
  ext m
  have hm : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
  rw [hm]
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge a ψ ![m 0, m 1, m 2]
  have e : (![m 0, m 1, m 2] ∘ Fin.cast (show 1 + 2 = 2 + 1 by omega)) = ![m 0, m 1, m 2] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

/-- the linear part of `v ↦ X_a(wProj v)`: `(± s/8) · coord`. -/
noncomputable def Lx (s : ℝ) (a : Fin 3) : E7 →L[ℝ] ℝ :=
  (![(1 : ℝ), -1, 1] a * (s / 8)) • (E7.coord (![5, 6, 4] a))

theorem Xa_aff (P : Params) (x₀ : E3) (s : ℝ) (hg : P.gs ≠ 0) (v : E7) (a : Fin 3) :
    Xa P x₀ s (wProj v) a = P.gs * (![x₀ 1, -x₀ 2, x₀ 0] a) + Lx s a v := by
  unfold Xa Lx xw ghκ
  have e1 : ((ghX3 (wProj v)) 0) = E7.coord 4 v := rfl
  have e2 : ((ghX3 (wProj v)) 1) = E7.coord 5 v := rfl
  have e3 : ((ghX3 (wProj v)) 2) = E7.coord 6 v := rfl
  fin_cases a <;> simp [e1, e2, e3] <;> field_simp <;> ring

theorem hasFDerivAt_Xa (P : Params) (x₀ : E3) (s : ℝ) (hg : P.gs ≠ 0) (v : E7) (a : Fin 3) :
    HasFDerivAt (fun v : E7 ↦ Xa P x₀ s (wProj v) a) (Lx s a) v := by
  have : (fun v : E7 ↦ Xa P x₀ s (wProj v) a) = fun v ↦ P.gs * (![x₀ 1, -x₀ 2, x₀ 0] a) + Lx s a v :=
    funext fun v ↦ Xa_aff P x₀ s hg v a
  rw [this]
  exact (Lx s a).hasFDerivAt.const_add _

/-- the covector `d(ζ_i ∘ wProj)` as `s · Σ_j dzc_j coord_j`. -/
noncomputable def dzc (P : Params) (x₀ : E3) (s : ℝ) (i : Fin 3) (v : E7) : Fin 7 → ℝ :=
  match i with
  | 0 => ![0, 0, 0, 0, 0, -(Xa P x₀ s (wProj v) 1) / 8, Xa P x₀ s (wProj v) 0 / 8]
  | 1 => ![0, 0, 0, 0, Xa P x₀ s (wProj v) 1 / 2, 0, -(Xa P x₀ s (wProj v) 2) / 2]
  | 2 => ![0, 0, 0, 0, Xa P x₀ s (wProj v) 0 / 2, Xa P x₀ s (wProj v) 2 / 2, 0]

theorem hasFDerivAt_zetaw (P : Params) (x₀ : E3) (s : ℝ) (hg : P.gs ≠ 0) (v : E7) (i : Fin 3) :
    HasFDerivAt (fun v : E7 ↦ zetaw P x₀ s (wProj v) i)
      (s • ∑ j, dzc P x₀ s i v j • (E7.coord j : E7 →L[ℝ] ℝ)) v := by
  have h0 := hasFDerivAt_Xa P x₀ s hg v 0
  have h1 := hasFDerivAt_Xa P x₀ s hg v 1
  have h2 := hasFDerivAt_Xa P x₀ s hg v 2
  fin_cases i
  · have := (h0.mul h1).neg
    refine this.congr_fderiv ?_
    ext u
    simp [dzc, Lx, Fin.sum_univ_succ, Matrix.cons_val_succ]
    ring
  · have := ((h1.mul h2).const_mul 4)
    refine this.congr_fderiv ?_
    ext u
    simp [dzc, Lx, Fin.sum_univ_succ]
    ring
  · have := ((h0.mul h2).const_mul 4)
    refine this.congr_fderiv ?_
    ext u
    simp [dzc, Lx, Fin.sum_univ_succ]
    ring

end EGM9
end Approx
end EinsteinSmallDiameter
