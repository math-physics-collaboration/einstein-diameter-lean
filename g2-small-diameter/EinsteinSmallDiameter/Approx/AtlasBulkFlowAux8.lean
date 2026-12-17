import EinsteinSmallDiameter.Approx.ChartNormBounds

/-!
# Bulk atlas, flow auxiliary 8: second frame derivatives of the curvature components `FF`

`cn_FF_jets` (`ChartNormBounds`) gives the orders `0`, `1` of `FF = frame components of F`; here order `2`, from `bt_beta_bound`
(orders `≤ 2`) and `cn_hF_dbound` (orders `≤ 3`) by the same computation. Order `3` of `FF` would need order `3` of `β`
(`bt_beta_bound` stops at `2`) and order `4` of `h_F` (`cn_hF_dbound` stops at `3`): NOT in the library.
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- Second frame derivative of `FF` on `{r_min > 0}`: the same formula as `DIter_FF_one`. -/
theorem DIter_FF_two (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3)
    (i j : Fin 6) (z : E6) (hz : z ∈ posSet I.P) :
    DIter I.P [j] (DIter I.P [i] (FF I)) z =
      DIter I.P [j] (DIter I.P [i] (fun w => betaStd I (toE6.symm w))) z -
        ∑ F : Fin 4, starC F (DIter I.P [j] (DIter I.P [i] (uvec I.P F)) z) := by
  have hβ : ∀ w ∈ posSet I.P, ContDiffAt ℝ ∞ (fun w : E6 => betaStd I (toE6.symm w)) w :=
    fun w hw => betaStd_smooth I hF h23 w hw
  have hu : ∀ F : Fin 4, ∀ w ∈ posSet I.P, ContDiffAt ℝ ∞ (uvec I.P F) w := fun F w hw => uvec_smooth I.P h23 F w hw
  have hev : DIter I.P [i] (FF I) =ᶠ[nhds z] fun w => DIter I.P [i] (fun w => betaStd I (toE6.symm w)) w -
      ∑ F : Fin 4, starC F (DIter I.P [i] (uvec I.P F) w) := by
    filter_upwards [(isOpen_posSet I.P).mem_nhds hz] with w hw
    exact DIter_FF_one I hF h23 i w hw
  show fderiv ℝ (DIter I.P [i] (FF I)) z (Xf I.P j z) = _
  rw [hev.fderiv_eq]
  have hA : DifferentiableAt ℝ (DIter I.P [i] (fun w => betaStd I (toE6.symm w))) z :=
    ((DIter_contDiffAt I.P _ hβ [i] z hz).differentiableAt (by simp))
  have hu' : ∀ F : Fin 4, DifferentiableAt ℝ (DIter I.P [i] (uvec I.P F)) z := fun F =>
    ((DIter_contDiffAt I.P _ (hu F) [i] z hz).differentiableAt (by simp))
  have hd : ∀ F : Fin 4, DifferentiableAt ℝ (fun w => starC F (DIter I.P [i] (uvec I.P F) w)) z := fun F =>
    ((starC F).differentiableAt.comp z (hu' F))
  have hS : DifferentiableAt ℝ (fun w => ∑ F : Fin 4, starC F (DIter I.P [i] (uvec I.P F) w)) z :=
    DifferentiableAt.fun_sum fun F _ => hd F
  rw [fderiv_fun_sub hA hS]
  have h2 : fderiv ℝ (fun w => ∑ F : Fin 4, starC F (DIter I.P [i] (uvec I.P F) w)) z =
      ∑ F : Fin 4, (starC F).comp (fderiv ℝ (DIter I.P [i] (uvec I.P F)) z) := by
    rw [fderiv_fun_sum (fun F _ => hd F)]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    exact ((starC F).hasFDerivAt.comp z (hu' F).hasFDerivAt).fderiv
  rw [h2]
  simp
  rfl

/-- **Second frame derivatives of the curvature components** (orders `2`; companion of `cn_FF_jets`). -/
theorem cn_FF_jets2 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ y : H,
    (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    ∀ i j : Fin 6, ‖DIter (Is N).P [j] (DIter (Is N).P [i] (FF (Is N))) (toE6 y)‖ ≤
      C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ 2 +
        Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (varrho (Is N).P y)⁻¹ ^ 3) := by
  obtain ⟨Cb, Nb, hb⟩ := bt_beta_bound_proved hI hF
  obtain ⟨Ch, hCh0, hh⟩ := cn_hF_dbound hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set Cs : ℝ := ∑ F : Fin 4, ‖starC F‖ with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨|Cb| + Cs * Ch, max Nb Ne, by positivity, fun N hN y hy i j => ?_⟩
  have hNb : Nb ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set ϱ := varrho P y with hϱ
  have hm0 : 0 < m := cn_mt_pos P
  have hLT := P.LT_pos
  have hϱpos : 0 < ϱ := lt_of_lt_of_le (by positivity) (cn_varrho_ge P y hy)
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hz : toE6 y ∈ posSet P := by
    show 0 < rmin _ _ _ (toE6.symm (toE6 y))
    rw [Equiv.symm_apply_apply]
    exact lt_of_lt_of_le (by positivity) hy
  have h23 := hI.L2_eq_L3 N
  have e1 := DIter_FF_two (Is N) (hF N) h23 i j (toE6 y) hz
  rw [e1]
  have hb2 : ‖DIter P [j] (DIter P [i] (fun w => betaStd (Is N) (toE6.symm w))) (toE6 y)‖ ≤
      Cb * m * E * ϱ⁻¹ ^ 2 := by
    have e3 : DIter P [j] (DIter P [i] (fun w => betaStd (Is N) (toE6.symm w))) (toE6 y) =
        efdIter P [j, i] (betaStd (Is N)) y := by
      rw [efdIter_eq_DIter']; rfl
    rw [e3]
    have := hb N hNb y hy [j, i] (by simp)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    exact this
  have hu3 : ∀ F : Fin 4, ‖DIter P [j] (DIter P [i] (uvec P F)) (toE6 y)‖ ≤ Ch * E * ϱ⁻¹ ^ 3 := fun F => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hsm : ∀ w ∈ posSet P, ContDiffAt ℝ ∞ (uvec P F) w := fun w hw => uvec_smooth P h23 F w hw
    have hsm1 : ∀ w ∈ posSet P, ContDiffAt ℝ ∞ (DIter P [i] (uvec P F)) w := DIter_contDiffAt P _ hsm [i]
    have step1 : ∀ w ∈ posSet P, DIter P [i] (fun w => uvec P F w a) w = DIter P [i] (uvec P F) w a := by
      intro w hw
      have := DIter_clm P (isOpen_posSet P) (uvec P F) (ContinuousLinearMap.proj a) hsm [i] w hw
      simpa only [ContinuousLinearMap.proj_apply] using this
    have hev : DIter P [i] (fun w => uvec P F w a) =ᶠ[nhds (toE6 y)] fun w => DIter P [i] (uvec P F) w a := by
      filter_upwards [(isOpen_posSet P).mem_nhds hz] with w hw using step1 w hw
    have step2 : DIter P [j] (DIter P [i] (fun w => uvec P F w a)) (toE6 y) =
        DIter P [j] (DIter P [i] (uvec P F)) (toE6 y) a := by
      have h3 : DIter P [j] (DIter P [i] (fun w => uvec P F w a)) (toE6 y) =
          DIter P [j] (fun w => DIter P [i] (uvec P F) w a) (toE6 y) := by
        show fderiv ℝ (DIter P [i] (fun w => uvec P F w a)) (toE6 y) (Xf P j (toE6 y)) =
          fderiv ℝ (fun w => DIter P [i] (uvec P F) w a) (toE6 y) (Xf P j (toE6 y))
        rw [hev.fderiv_eq]
      rw [h3]
      have := DIter_clm P (isOpen_posSet P) (DIter P [i] (uvec P F)) (ContinuousLinearMap.proj a) hsm1 [j]
        (toE6 y) hz
      simpa only [ContinuousLinearMap.proj_apply] using this
    rw [← step2]
    have e2 : (fun w => uvec P F w a) = DIter P [a] (hFi P F ∘ toE6.symm) := by
      funext w
      exact efdIter_eq_DIter P [a] (hFi P F) w
    rw [e2]
    have e3 : DIter P [j] (DIter P [i] (DIter P [a] (hFi P F ∘ toE6.symm))) (toE6 y) =
        efdIter P [j, i, a] (hFi P F) y := by
      rw [efdIter_eq_DIter']; rfl
    rw [e3, Real.norm_eq_abs]
    have := hh N F y [j, i, a] (by simp) hy
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    exact this
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hb2 (norm_sum_le _ _ |>.trans (Finset.sum_le_sum fun F _ =>
    ((starC F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu3 F) (norm_nonneg _))))).trans ?_
  have hCsum : ∑ F : Fin 4, ‖starC F‖ * (Ch * E * ϱ⁻¹ ^ 3) = Cs * (Ch * E * ϱ⁻¹ ^ 3) := by
    rw [hCs, Finset.sum_mul]
  rw [hCsum]
  have hb0 : Cb * m * E * ϱ⁻¹ ^ 2 ≤ |Cb| * (m * E * ϱ⁻¹ ^ 2) := by
    calc Cb * m * E * ϱ⁻¹ ^ 2 = Cb * (m * E * ϱ⁻¹ ^ 2) := by ring
      _ ≤ |Cb| * (m * E * ϱ⁻¹ ^ 2) := by gcongr; exact le_abs_self _
  have hpos1 : 0 ≤ m * E * ϱ⁻¹ ^ 2 := by positivity
  have hpos2 : 0 ≤ E * ϱ⁻¹ ^ 3 := by positivity
  have e : (|Cb| + Cs * Ch) * (m * E * ϱ⁻¹ ^ 2 + E * ϱ⁻¹ ^ 3) -
      (|Cb| * (m * E * ϱ⁻¹ ^ 2) + Cs * (Ch * E * ϱ⁻¹ ^ 3)) =
      Cs * Ch * (m * E * ϱ⁻¹ ^ 2) + |Cb| * (E * ϱ⁻¹ ^ 3) := by ring
  have e' : 0 ≤ Cs * Ch * (m * E * ϱ⁻¹ ^ 2) + |Cb| * (E * ϱ⁻¹ ^ 3) := by positivity
  linarith [hb0, e, e']

end ChartNorm
end Approx
end EinsteinSmallDiameter
