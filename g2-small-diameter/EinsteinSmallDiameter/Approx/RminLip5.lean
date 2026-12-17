import EinsteinSmallDiameter.Approx.RminLip2

/-!
# `r_min` along curves: the Lipschitz estimate for the coframe length

`rml_DY_bound`: `‖D Y (v)‖ ≤ |v|_coframe (1 + 2 m̃ ‖Y‖)` (`Y = rmlY`, the array coordinates of a plane).
`rml_curve_single`: along a smooth curve `γ` of coframe speed `≤ L` on `[0,1]`,
`r_q(γ 1) ≤ r_q(γ 0) + L (1 + 2 m̃ r_q(γ 0)) e^{2 m̃ L}` (Grönwall for `Y ∘ γ`).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

/-- The coframe speed of a chart vector `v` at the chart point `z`: `(Σ_a e^a(v)²)^{1/2}`. -/
noncomputable def rmlSpeed (P : Params) (z v : E6) : ℝ :=
  Real.sqrt (∑ a : Fin 6, (eLin P (toE6.symm z) a v) ^ 2)

theorem rml_norm_V_bound (P : Params) (c : Fin 6 → ℝ) (X : Assembly.Potentials.E3) :
    ‖∑ j : Fin 6, c j • wArr P j X‖ ≤ Real.sqrt (∑ j, c j ^ 2) * (1 + 2 * Scales.mt P * ‖X‖) := by
  set S := Real.sqrt (∑ j, c j ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : ∑ j, c j ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 := by
    simp [Fin.sum_univ_six]
  have hX2 : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have hmt : 0 ≤ Scales.mt P := by
    unfold Scales.mt; have := P.L2_pos; have := P.L3_pos; have := P.LT_pos; positivity
  set δ : ℝ := -2 * Scales.mt P * (c 1 * X 1 + c 2 * X 0) with hδ
  have hV : ∑ j : Fin 6, c j • wArr P j X =
      (EuclideanSpace.single (0 : Fin 3) (c 3) + EuclideanSpace.single (1 : Fin 3) (c 4) +
        EuclideanSpace.single (2 : Fin 3) (c 5)) + EuclideanSpace.single (2 : Fin 3) δ := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_six, wArr, hδ] <;> ring
  rw [hV]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (c 3) + EuclideanSpace.single (1 : Fin 3) (c 4) +
      EuclideanSpace.single (2 : Fin 3) (c 5)‖ ≤ S := by
    rw [hS]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hsum]
    simp
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  have h2 : ‖(EuclideanSpace.single (2 : Fin 3) δ : Assembly.Potentials.E3)‖ ≤ 2 * Scales.mt P * ‖X‖ * S := by
    rw [show ‖(EuclideanSpace.single (2 : Fin 3) δ : Assembly.Potentials.E3)‖ = |δ| by simp, hδ]
    have hcs : |c 1 * X 1 + c 2 * X 0| ≤ S * ‖X‖ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      have : (c 1 * X 1 + c 2 * X 0) ^ 2 ≤ (c 1 ^ 2 + c 2 ^ 2) * (X 1 ^ 2 + X 0 ^ 2) := by
        nlinarith [sq_nonneg (c 1 * X 0 - c 2 * X 1)]
      calc (c 1 * X 1 + c 2 * X 0) ^ 2 ≤ (c 1 ^ 2 + c 2 ^ 2) * (X 1 ^ 2 + X 0 ^ 2) := this
        _ ≤ S ^ 2 * ‖X‖ ^ 2 := by
          rw [hS2, hsum, hX2]
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · nlinarith [sq_nonneg (c 0), sq_nonneg (c 3), sq_nonneg (c 4), sq_nonneg (c 5)]
          · nlinarith [sq_nonneg (X 2)]
        _ = (S * ‖X‖) ^ 2 := by ring
    calc |(-2 * Scales.mt P * (c 1 * X 1 + c 2 * X 0))| = 2 * Scales.mt P * |c 1 * X 1 + c 2 * X 0| := by
          rw [abs_mul, abs_mul]; simp [abs_of_nonneg hmt]
      _ ≤ 2 * Scales.mt P * (S * ‖X‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * Scales.mt P * ‖X‖ * S := by ring
  nlinarith

theorem rml_DY_bound (P : Params) (p : PlaneIdx) (w v : E6) :
    ‖fderiv ℝ (rmlY P p) w v‖ ≤ rmlSpeed P w v * (1 + 2 * Scales.mt P * ‖rmlY P p w‖) := by
  set u : Fin 6 → ℝ := fun a => eLin P (toE6.symm w) a v with hu
  have hv : v = ∑ a, u a • Xf P a w := bt_frame_expand P (toE6.symm w) v
  have hD : fderiv ℝ (rmlY P p) w v =
      ∑ a : Fin 6, (u a * psiSign p.F a) • wArr P (psiPerm p.F a) (rmlY P p w) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_smul, rml_Y_frame, smul_smul]
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective (psiPerm p.F) (rml_psiPerm_bij p.F)
  set c : Fin 6 → ℝ := fun j => u (e.symm j) * psiSign p.F (e.symm j) with hc
  have hD2 : fderiv ℝ (rmlY P p) w v = ∑ j : Fin 6, c j • wArr P j (rmlY P p w) := by
    rw [hD, ← Equiv.sum_comp e (fun j => c j • wArr P j (rmlY P p w))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [hc, e]
  have hcs : ∑ j, c j ^ 2 = ∑ a, u a ^ 2 := by
    rw [← Equiv.sum_comp e.symm (fun a => u a ^ 2)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hc, mul_pow, rml_psiSign_sq, mul_one]
  rw [hD2]
  refine (rml_norm_V_bound P c _).trans ?_
  rw [hcs]
  rfl

end EinsteinSmallDiameter.Approx.RminLip
