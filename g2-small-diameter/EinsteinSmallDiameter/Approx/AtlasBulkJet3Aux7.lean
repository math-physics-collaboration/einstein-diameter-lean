import EinsteinSmallDiameter.Approx.ChartNormFC

/-!
# `fc3`: the third frame chain rule on `ℝ⁷` (companion of `fc1`, `fc2` of `ChartNormFC`)

For `Y : ℝ⁷ → ℝ⁶` with `dY_q v = Σ_i (ρΛ_q v)_{i+1} E_i(Y q)` the third derivative of `g ∘ Y` is a sum of products of the
coefficients `c_i(x) = (ρ x)_{i+1}` (at `Λ`, `dΛ`, `d²Λ`) and the frame derivatives `D_i g, D_jD_i g, D_kD_jD_i g`.
-/

open scoped ContDiff Manifold
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace Jet3

open Construction Existence Nil Curv BulkTorsion ChartNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of a coordinate of `ρ • A q v` in `q`. -/
theorem j3_coef_hasFDerivAt {A : E7 → E7 →L[ℝ] E7} {q : E7} (hA : DifferentiableAt ℝ A q) (ρ : ℝ) (i : Fin 7) (v : E7) :
    HasFDerivAt (fun q' => E7.coord i (ρ • A q' v))
      ((ρ • (E7.coord i).comp (ContinuousLinearMap.apply ℝ E7 v)).comp (fderiv ℝ A q)) q := by
  have hL : HasFDerivAt (fun B : E7 →L[ℝ] E7 => (ρ • (E7.coord i).comp (ContinuousLinearMap.apply ℝ E7 v)) B)
      (ρ • (E7.coord i).comp (ContinuousLinearMap.apply ℝ E7 v)) (A q) :=
    (ρ • (E7.coord i).comp (ContinuousLinearMap.apply ℝ E7 v)).hasFDerivAt
  have hc := hL.comp q hA.hasFDerivAt
  have e : (fun q' => E7.coord i (ρ • A q' v)) =
      (fun B : E7 →L[ℝ] E7 => (ρ • (E7.coord i).comp (ContinuousLinearMap.apply ℝ E7 v)) B) ∘ A := by
    funext q'
    simp [E7.coord_smul]
  rw [e]
  exact hc

theorem j3_coef_fderiv {A : E7 → E7 →L[ℝ] E7} {q : E7} (hA : DifferentiableAt ℝ A q) (ρ : ℝ) (i : Fin 7) (v u : E7) :
    fderiv ℝ (fun q' => E7.coord i (ρ • A q' v)) q u = E7.coord i (ρ • fderiv ℝ A q u v) := by
  rw [(j3_coef_hasFDerivAt hA ρ i v).fderiv]
  simp [E7.coord_smul]

/-- Third frame chain rule. -/
theorem fc3 {P : Params} {ρ : ℝ} {Λ : E7 → E7 →L[ℝ] E7} {Y : E7 → E6} {U : Set E7}
    (hrel : FrameRel P ρ Λ Y U) (hU : IsOpen U) (hY : ContDiff ℝ ∞ Y) (hΛ : ContDiff ℝ ∞ Λ)
    {g : E6 → V} (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (Y q)) {q : E7} (hq : q ∈ U) (u w v : E7) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p => g (Y p)))) q u w v =
      ∑ i : Fin 6,
        (E7.coord i.succ (ρ • fderiv ℝ Λ q u v) •
            ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q w) • DIter P [j] (DIter P [i] g) (Y q) +
          E7.coord i.succ (ρ • Λ q v) •
            (∑ j : Fin 6, E7.coord j.succ (ρ • fderiv ℝ Λ q u w) • DIter P [j] (DIter P [i] g) (Y q) +
              ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q w) •
                ∑ k : Fin 6, E7.coord k.succ (ρ • Λ q u) • DIter P [k] (DIter P [j] (DIter P [i] g)) (Y q)) +
          E7.coord i.succ (ρ • fderiv ℝ (fderiv ℝ Λ) q u w v) • DIter P [i] g (Y q) +
          E7.coord i.succ (ρ • fderiv ℝ Λ q w v) •
            ∑ k : Fin 6, E7.coord k.succ (ρ • Λ q u) • DIter P [k] (DIter P [i] g) (Y q)) := by
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hΛd : Differentiable ℝ Λ := hΛ.differentiable (by simp)
  have hΛ' : ContDiff ℝ ∞ (fderiv ℝ Λ) := hΛ.fderiv_right (m := ∞) (by simp)
  have hΛ'd : Differentiable ℝ (fderiv ℝ Λ) := hΛ'.differentiable (by simp)
  have hgY : ∀ q' ∈ U, ContDiffAt ℝ ∞ (fun p => g (Y p)) q' := fun q' hq' =>
    (hg q' hq').comp q' (hY.contDiffAt)
  have hgd : ∀ (l : List (Fin 6)), ∀ z ∈ Y '' U, ContDiffAt ℝ ∞ (DIter P l g) z :=
    DIter_contDiffAt P g (fun z hz => by
      obtain ⟨q', hq', rfl⟩ := hz; exact hg q' hq')
  have hgdU : ∀ (l : List (Fin 6)), ∀ q' ∈ U, ContDiffAt ℝ ∞ (DIter P l g) (Y q') :=
    fun l q' hq' => hgd l (Y q') ⟨q', hq', rfl⟩
  -- the second derivative as a function of `q'` (valid on `U`)
  set F2 : E7 → V := fun q' =>
    ∑ i : Fin 6, (E7.coord i.succ (ρ • Λ q' v) •
        ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q' w) • DIter P [j] (DIter P [i] g) (Y q') +
      E7.coord i.succ (ρ • fderiv ℝ Λ q' w v) • DIter P [i] g (Y q')) with hF2
  have hev : (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w v) =ᶠ[nhds q] F2 := by
    filter_upwards [hU.mem_nhds hq] with q' hq'
    exact fc2 hrel hU hY hΛ hg hq' w v
  -- reduce the third derivative to the derivative of the second
  have hff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun p => g (Y p)))) q := by
    have h1 := (hgY q hq).fderiv_right (m := ∞) (by simp)
    exact (h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hf1 : DifferentiableAt ℝ (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w) q := by
    have := hff.clm_apply (differentiableAt_const w)
    exact this
  have e1 : fderiv ℝ (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w) q u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p => g (Y p)))) q u w := cn_fd_apply hff w u
  have e2 : fderiv ℝ (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w v) q u =
      fderiv ℝ (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w) q u v :=
    cn_fd_apply hf1 v u
  have e3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p => g (Y p)))) q u w v =
      fderiv ℝ (fun q' => fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q' w v) q u := by
    rw [e2, e1]
  rw [e3, hev.fderiv_eq]
  -- differentiate `F2`
  have hcΛ : ∀ (x : E7) (i : Fin 6), HasFDerivAt (fun q' => E7.coord i.succ (ρ • Λ q' x))
      ((ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 x)).comp (fderiv ℝ Λ q)) q :=
    fun x i => j3_coef_hasFDerivAt (hΛd q) ρ i.succ x
  -- the second coefficient: `A2 q' = fderiv Λ q' w`
  let A2 : E7 → E7 →L[ℝ] E7 := fun q' => fderiv ℝ Λ q' w
  have hA2d : DifferentiableAt ℝ A2 q := (hΛ'd q).clm_apply (differentiableAt_const w)
  have hA2e : ∀ u' : E7, fderiv ℝ A2 q u' = fderiv ℝ (fderiv ℝ Λ) q u' w := fun u' =>
    cn_fd_apply (hΛ'd q) w u'
  have hc2 : ∀ i : Fin 6, HasFDerivAt (fun q' => E7.coord i.succ (ρ • A2 q' v)) _ q := fun i =>
    j3_coef_hasFDerivAt hA2d ρ i.succ v
  -- frame derivatives of the `DIter` functions along `Y`
  have hGi : ∀ (l : List (Fin 6)), DifferentiableAt ℝ (fun q' => DIter P l g (Y q')) q := fun l =>
    ((hgdU l q hq).comp q hY.contDiffAt).differentiableAt (by simp)
  have hdG : ∀ (l : List (Fin 6)) (x : E7), fderiv ℝ (fun q' => DIter P l g (Y q')) q x =
      ∑ k : Fin 6, E7.coord k.succ (ρ • Λ q x) • DIter P [k] (DIter P l g) (Y q) := fun l x =>
    fc1 hrel hYd hq ((hgdU l q hq).differentiableAt (by simp)) x
  have hgd1 : ∀ (h : E6 → V), (∀ q' ∈ U, ContDiffAt ℝ ∞ h (Y q')) → ∀ (l : List (Fin 6)),
      DifferentiableAt ℝ (fun q' => DIter P l h (Y q')) q := fun h hh l =>
    (((DIter_contDiffAt P (U := Y '' U) h (fun z hz => by
      obtain ⟨q', hq', rfl⟩ := hz; exact hh q' hq') l (Y q) ⟨q, hq, rfl⟩).comp q hY.contDiffAt)).differentiableAt (by simp)
  have hfc1 : ∀ (h : E6 → V), (∀ q' ∈ U, ContDiffAt ℝ ∞ h (Y q')) → ∀ (x : E7),
      fderiv ℝ (fun q' => h (Y q')) q x =
        ∑ k : Fin 6, E7.coord k.succ (ρ • Λ q x) • DIter P [k] h (Y q) := fun h hh x =>
    fc1 hrel hYd hq ((hh q hq).differentiableAt (by simp)) x
  have hDi : ∀ i : Fin 6, ∀ q' ∈ U, ContDiffAt ℝ ∞ (DIter P [i] g) (Y q') := fun i => hgdU [i]
  have hDji : ∀ i j : Fin 6, ∀ q' ∈ U, ContDiffAt ℝ ∞ (DIter P [j] (DIter P [i] g)) (Y q') := fun i j q' hq' =>
    DIter_contDiffAt P (U := Y '' U) (DIter P [i] g) (fun z hz => by
      obtain ⟨q'', hq'', rfl⟩ := hz; exact hDi i q'' hq'') [j] (Y q') ⟨q', hq', rfl⟩
  -- the pieces
  have hα : ∀ i : Fin 6, HasFDerivAt (fun q' => E7.coord i.succ (ρ • Λ q' v)) _ q := fun i => hcΛ v i
  have hβ : ∀ j : Fin 6, HasFDerivAt (fun q' => E7.coord j.succ (ρ • Λ q' w)) _ q := fun j => hcΛ w j
  have hG1 : ∀ i : Fin 6, HasFDerivAt (fun q' => DIter P [i] g (Y q')) _ q := fun i =>
    (hgd1 g hg [i]).hasFDerivAt
  have hG2 : ∀ i j : Fin 6, HasFDerivAt (fun q' => DIter P [j] (DIter P [i] g) (Y q')) _ q := fun i j =>
    (hgd1 (DIter P [i] g) (hDi i) [j]).hasFDerivAt
  have hS : ∀ i : Fin 6, HasFDerivAt (fun q' => ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q' w) •
      DIter P [j] (DIter P [i] g) (Y q')) _ q := fun i =>
    HasFDerivAt.fun_sum (fun j _ => (hβ j).smul (hG2 i j))
  have hT : ∀ i : Fin 6, HasFDerivAt (fun q' => E7.coord i.succ (ρ • Λ q' v) •
        ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q' w) • DIter P [j] (DIter P [i] g) (Y q') +
      E7.coord i.succ (ρ • A2 q' v) • DIter P [i] g (Y q')) _ q := fun i =>
    ((hα i).smul (hS i)).add ((hc2 i).smul (hG1 i))
  have hF : HasFDerivAt F2 _ q := HasFDerivAt.fun_sum (fun i _ => hT i)
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.apply_apply, hA2e, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hfc1 (DIter P [i] g) (hDi i) u]
  have hj : ∀ j : Fin 6, fderiv ℝ (fun q' => DIter P [j] (DIter P [i] g) (Y q')) q u =
      ∑ k : Fin 6, E7.coord k.succ (ρ • Λ q u) • DIter P [k] (DIter P [j] (DIter P [i] g)) (Y q) := fun j =>
    hfc1 (DIter P [j] (DIter P [i] g)) (hDji i j) u
  simp only [hj, E7.coord_smul, smul_eq_mul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul]
  simp only [A2]
  abel

end Jet3
end Approx
end EinsteinSmallDiameter
