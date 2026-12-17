import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvPert
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxClose

open scoped ContDiff ComplexConjugate Matrix

/-!
# `coordRiem_close` (helper file for `curv_le_of_end`)

`metric_close_entries2`: the second derivatives of the coefficients of `pullMetric endMap` are exponentially close to those of the
model (`metric_close` at order `2`); `coordRiem_close_aux` is C3 (with `t > T`), from `riem_perturb`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- Derivative of a matrix-valued function, entrywise. -/
theorem pi_fderiv_apply (F : C2 → Fin 4 → Fin 4 → ℝ) (w : C2) (hF : DifferentiableAt ℝ F w) (a b : Fin 4) (v : C2) :
    fderiv ℝ F w v a b = fderiv ℝ (fun u => F u a b) w v := by
  have h1 := hasFDerivAt_pi'.1 hF.hasFDerivAt a
  have h2 := hasFDerivAt_pi'.1 h1 b
  rw [h2.fderiv]
  rfl

variable (AH : AtiyahHitchinData)

/-- Second-order entrywise closeness. -/
theorem metric_close_entries2 (T0 : ℝ) (hR : AH.R₁ ≤ T0) (hT0 : 3 ≤ T0) (i j a b : Fin 4) :
    ExpS AH.c T0 (fun z => ddAf (pullMetric AH.endMap) i j a b z - ddAf GTN i j a b z) := by
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  refine ⟨AH.C 2, 0, fun z hz => ?_⟩
  have hz' : AH.R₁ < sqNorm z := lt_of_le_of_lt hR hz
  have hz2 : 2 < sqNorm z := by linarith
  set Ef : C2 → Fin 4 → Fin 4 → ℝ := fun w => pullMetric AH.endMap w - GTN w with hEf
  have hPc : ∀ w : C2, AH.R₁ < sqNorm w → ∀ a b, ContDiffAt ℝ ∞ (fun v => pullMetric AH.endMap v a b) w :=
    fun w hw a b => (pullMetric_smooth_aux AH a b).contDiffAt (hopen.mem_nhds hw)
  have hEc : ∀ w : C2, AH.R₁ < sqNorm w → ContDiffAt ℝ ∞ Ef w := by
    intro w hw
    have hw2 : 2 < sqNorm w := by linarith [AH.two_lt_R₁]
    refine contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b => ?_
    exact (hPc w hw a b).sub (GTN_contDiffAt w hw2 a b)
  have hdE : DifferentiableAt ℝ (fderiv ℝ Ef) z :=
    ((hEc z hz').fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hEd : ∀ w : C2, AH.R₁ < sqNorm w → DifferentiableAt ℝ Ef w := fun w hw =>
    (hEc w hw).differentiableAt (by simp)
  -- the value as a second derivative of `Ef`
  have hEq : ∀ w : C2, AH.R₁ < sqNorm w → dP (pullMetric AH.endMap) w j a b - dP GTN w j a b =
      fderiv ℝ Ef w (basis j) a b := by
    intro w hw
    have hw2 : 2 < sqNorm w := by linarith [AH.two_lt_R₁]
    rw [pi_fderiv_apply Ef w (hEd w hw) a b (basis j)]
    have e : (fun u => Ef u a b) = fun u => pullMetric AH.endMap u a b - GTN u a b := rfl
    have hs : fderiv ℝ (fun u => pullMetric AH.endMap u a b - GTN u a b) w =
        fderiv ℝ (fun v => pullMetric AH.endMap v a b) w - fderiv ℝ (fun v => GTN v a b) w :=
      (((hPc w hw a b).differentiableAt (by simp)).hasFDerivAt.sub
        ((GTN_contDiffAt w hw2 a b).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [e, hs]
    rfl
  have hd1 : DifferentiableAt ℝ (fun w => dP (pullMetric AH.endMap) w j a b) z :=
    (((hPc z hz' a b).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (basis j))
  have hd2 : DifferentiableAt ℝ (fun w => dP GTN w j a b) z :=
    (((GTN_contDiffAt z hz2 a b).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (basis j))
  have hev : (fun w => dP (pullMetric AH.endMap) w j a b - dP GTN w j a b) =ᶠ[nhds z]
      (fun w => fderiv ℝ Ef w (basis j) a b) := by
    filter_upwards [hopen.mem_nhds hz'] with w hw using hEq w hw
  have hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ Ef w (basis j)) z := hdE.clm_apply (differentiableAt_const _)
  have hf : fderiv ℝ (fun w => dP (pullMetric AH.endMap) w j a b - dP GTN w j a b) z =
      fderiv ℝ (fun w => dP (pullMetric AH.endMap) w j a b) z - fderiv ℝ (fun w => dP GTN w j a b) z :=
    (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
  have hval : ddAf (pullMetric AH.endMap) i j a b z - ddAf GTN i j a b z =
      fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j) a b := by
    unfold ddAf
    calc (fderiv ℝ (fun w => dP (pullMetric AH.endMap) w j a b) z) (basis i) -
          (fderiv ℝ (fun w => dP GTN w j a b) z) (basis i)
        = fderiv ℝ (fun w => dP (pullMetric AH.endMap) w j a b - dP GTN w j a b) z (basis i) := by
          rw [hf]; rfl
      _ = fderiv ℝ (fun w => fderiv ℝ Ef w (basis j) a b) z (basis i) := by rw [hev.fderiv_eq]
      _ = fderiv ℝ (fun w => fderiv ℝ Ef w (basis j)) z (basis i) a b :=
          (pi_fderiv_apply (fun w => fderiv ℝ Ef w (basis j)) z hG2 a b (basis i)).symm
      _ = _ := by rw [TauCeti.fderiv_clm_apply_const_apply hdE]
  have hn2 : ‖fderiv ℝ (fderiv ℝ Ef) z‖ = ‖iteratedFDeriv ℝ 2 Ef z‖ := by
    have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Ef) (x := z) (n := 1)
    have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ Ef) (x := z) (n := 0)
    rw [norm_iteratedFDeriv_zero] at h2
    rw [h2]
    exact h1
  have hcl := AH.metric_close 2 z hz'
  change ‖iteratedFDeriv ℝ 2 Ef z‖ ≤ _ at hcl
  dsimp only
  rw [hval]
  have hb : |fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j) a b| ≤ ‖fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j)‖ :=
    ((norm_le_pi_norm (fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j) a) b).trans
      (norm_le_pi_norm (fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j)) a)) |> fun h => by simpa using h
  calc |fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j) a b|
      ≤ ‖fderiv ℝ (fderiv ℝ Ef) z (basis i) (basis j)‖ := hb
    _ ≤ ‖fderiv ℝ (fderiv ℝ Ef) z (basis i)‖ * ‖basis j‖ := (fderiv ℝ (fderiv ℝ Ef) z (basis i)).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ Ef) z‖ * ‖basis i‖) * ‖basis j‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ Ef) z).le_opNorm _) (norm_nonneg _)
    _ ≤ (‖fderiv ℝ (fderiv ℝ Ef) z‖ * 1) * 1 := by
        gcongr
        · exact norm_basis_le i
        · exact norm_basis_le j
    _ = ‖iteratedFDeriv ℝ 2 Ef z‖ := by rw [mul_one, mul_one, hn2]
    _ ≤ AH.C 2 * Real.exp (-AH.c * sqNorm z) := hcl
    _ = _ := by simp


theorem entry4_le_sum (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (l k i j : Fin 4) :
    |M l k i j| ≤ ∑ l, ∑ k, ∑ i, ∑ j, |M l k i j| := by
  have h1 : |M l k i j| ≤ ∑ j, |M l k i j| :=
    Finset.single_le_sum (f := fun j => |M l k i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, |M l k i j| ≤ ∑ i, ∑ j, |M l k i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |M l k i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 : ∑ i, ∑ j, |M l k i j| ≤ ∑ k, ∑ i, ∑ j, |M l k i j| :=
    Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |M l k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have h4 : ∑ k, ∑ i, ∑ j, |M l k i j| ≤ ∑ l, ∑ k, ∑ i, ∑ j, |M l k i j| :=
    Finset.single_le_sum (f := fun l => ∑ k, ∑ i, ∑ j, |M l k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  linarith

/-- **C3.** Closeness of the Riemann components of the pulled-back metric and of the model for `t > T`. -/
theorem coordRiem_close_aux : ∃ (C : ℝ) (N : ℕ) (T : ℝ), AH.R₁ < T ∧ 4 ≤ T ∧ ∀ z : C2, T < sqNorm z → ∀ l k i j,
    |coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j| ≤
      C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) := by
  have hT03 : (3 : ℝ) ≤ max 4 AH.R₁ := by have := le_max_left 4 AH.R₁; linarith
  have hR : AH.R₁ ≤ max 4 AH.R₁ := le_max_right _ _
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  obtain ⟨-, hE0, hE1⟩ := metric_close_entries AH (max 4 AH.R₁) hT03 hR
  obtain ⟨T1, hT1le, h⟩ := riem_perturb AH.c_pos hT03 (pullMetric AH.endMap)
    (fun z hz a b => ((pullMetric_smooth_aux AH a b).contDiffAt
      (hopen.mem_nhds (lt_of_le_of_lt hR hz))).of_le (by simp))
    hE0 hE1 (fun i j a b => metric_close_entries2 AH _ hR hT03 i j a b)
  have hT1' : (1:ℝ) ≤ T1 := by linarith [le_trans hT03 hT1le]
  have hΦ : ExpS AH.c T1 (fun z => ∑ l, ∑ k, ∑ i, ∑ j,
      |coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j|) :=
    ExpS.sum hT1' _ fun l _ => ExpS.sum hT1' _ fun k _ => ExpS.sum hT1' _ fun i _ =>
      ExpS.sum hT1' _ fun j _ => (h l k i j).abs
  obtain ⟨C, N, hC⟩ := hΦ
  refine ⟨|C|, N, T1 + 1, by linarith [le_max_right 4 AH.R₁], by linarith [le_max_left 4 AH.R₁], fun z hz l k i j => ?_⟩
  have h1 := hC z (by linarith)
  have h2 := entry4_le_sum (fun l k i j => coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j)
    l k i j
  have hΦ0 : 0 ≤ ∑ l, ∑ k, ∑ i, ∑ j, |coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) := by
    have := sqNorm_nonneg' z; positivity
  rw [abs_of_nonneg hΦ0] at h1
  calc _ ≤ _ := h2
    _ ≤ C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) := h1
    _ ≤ |C| * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hp

end EinsteinSmallDiameter.Construction.AHEndAux
