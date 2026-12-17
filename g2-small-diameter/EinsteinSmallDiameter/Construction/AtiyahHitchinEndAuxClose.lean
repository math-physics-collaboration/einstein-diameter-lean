import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxPert
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxSmooth


/-!
# `coordLap_close`: the instance for the Atiyah–Hitchin end (helper file for `barrier_of_end`)

From `metric_close` at orders `0`, `1` (and smoothness of `pullMetric endMap`), the hypotheses of `lap_perturb` hold for
`P = pullMetric endMap` and `f = t^{-β}`.
-/

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem DPoly.rpow_t {T : ℝ} (hT : 1 ≤ T) {e : ℝ} (he : e ≤ 0) : DPoly T (fun z => sqNorm z ^ e) := by
  refine ⟨fun z hz => (hasFDerivAt_rpow_sqNorm e z (by linarith)).differentiableAt,
    ⟨1, 0, fun z hz => ?_⟩, fun i => ⟨2 * |e|, 0, fun z hz => ?_⟩⟩
  · have h1 : 1 ≤ sqNorm z := by linarith
    have := Real.rpow_le_one_of_one_le_of_nonpos h1 he
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    simpa using this
  · have h1 : 1 ≤ sqNorm z := by linarith
    have h0 : 0 < sqNorm z := by linarith
    dsimp only
    rw [fderiv_rpow_basis e z h0 i]
    have hu := ucoord_abs_le i h1
    have hp : 0 ≤ sqNorm z ^ (e - 1) := Real.rpow_nonneg h0.le _
    have hpe : sqNorm z ^ (e - 1) * sqNorm z = sqNorm z ^ e := by
      rw [← Real.rpow_add_one h0.ne']; ring_nf
    have hle : sqNorm z ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 he
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    simp only [pow_zero, mul_one]
    calc |e| * sqNorm z ^ (e - 1) * |2 * ucoord i z| = |e| * (sqNorm z ^ (e - 1) * (2 * |ucoord i z|)) := by
          rw [abs_mul]; simp; ring
      _ ≤ |e| * (sqNorm z ^ (e - 1) * (2 * sqNorm z)) := by
          gcongr
      _ = 2 * |e| * sqNorm z ^ e := by rw [← hpe]; ring
      _ ≤ 2 * |e| := by nlinarith [abs_nonneg e]

theorem DPoly.grad_rpow {T : ℝ} (hT : 1 ≤ T) {β : ℝ} (hβ : 0 ≤ β) (j : Fin 4) :
    DPoly T (fun w => fderiv ℝ (fun w => sqNorm w ^ (-β)) w (basis j)) := by
  have h := ((DPoly.const T (-β)).mul hT (DPoly.rpow_t hT (e := -β - 1) (by linarith))).mul hT
    ((DPoly.const T 2).mul hT (DPoly.coord hT j))
  refine DPoly.congr (fun z hz => ?_) h
  have h0 : 0 < sqNorm z := by linarith
  rw [fderiv_rpow_basis (-β) z h0 j]

theorem norm_basis_le (i : Fin 4) : ‖basis i‖ ≤ 1 := by
  fin_cases i <;> simp [basis]

variable (AH : AtiyahHitchinData)

/-- Entry-wise exponential closeness of the coefficients and their first derivatives. -/
theorem metric_close_entries (T0 : ℝ) (hT0 : 3 ≤ T0) (hR : AH.R₁ ≤ T0) :
    (∀ z, T0 < sqNorm z → ∀ a b, DifferentiableAt ℝ (fun w => pullMetric AH.endMap w a b) z) ∧
    (∀ a b, ExpS AH.c T0 (fun z => pullMetric AH.endMap z a b - GTN z a b)) ∧
    (∀ i a b, ExpS AH.c T0 (fun z => fderiv ℝ (fun w => pullMetric AH.endMap w a b) z (basis i) -
      fderiv ℝ (fun w => GTN w a b) z (basis i))) := by
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hPd : ∀ z, T0 < sqNorm z → ∀ a b, DifferentiableAt ℝ (fun w => pullMetric AH.endMap w a b) z := by
    intro z hz a b
    have hz' : z ∈ {z : C2 | AH.R₁ < sqNorm z} := lt_of_le_of_lt hR hz
    exact ((pullMetric_smooth_aux AH a b).contDiffAt (hopen.mem_nhds hz')).differentiableAt (by simp)
  set Ef : C2 → Fin 4 → Fin 4 → ℝ := fun z => pullMetric AH.endMap z - fun a b => gTN z (basis a) (basis b)
    with hEf
  refine ⟨hPd, fun a b => ⟨AH.C 0, 0, fun z hz => ?_⟩, fun i a b => ⟨AH.C 1, 0, fun z hz => ?_⟩⟩
  · have hz' : AH.R₁ < sqNorm z := lt_of_le_of_lt hR hz
    have h := AH.metric_close 0 z hz'
    rw [norm_iteratedFDeriv_zero] at h
    have h1 : |pullMetric AH.endMap z a b - GTN z a b| ≤ ‖Ef z‖ := by
      have := (norm_le_pi_norm (Ef z a) b).trans (norm_le_pi_norm (Ef z) a)
      simpa [hEf, GTN] using this
    simpa using h1.trans h
  · have hz' : AH.R₁ < sqNorm z := lt_of_le_of_lt hR hz
    have hz0 : T0 < sqNorm z := hz
    have hdE : DifferentiableAt ℝ Ef z := by
      refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
      exact ((hPd z hz0 a b).hasFDerivAt.sub ((DPoly.gtn hT0 a b).1 z hz0).hasFDerivAt).differentiableAt
    have hder : fderiv ℝ (fun w => Ef w a b) z = (ContinuousLinearMap.proj b).comp
        ((ContinuousLinearMap.proj a).comp (fderiv ℝ Ef z)) := by
      have h1 := hasFDerivAt_pi'.1 hdE.hasFDerivAt a
      have h2 := hasFDerivAt_pi'.1 h1 b
      exact h2.fderiv
    have hsub : fderiv ℝ (fun w => Ef w a b) z (basis i) = fderiv ℝ (fun w => pullMetric AH.endMap w a b) z (basis i) -
        fderiv ℝ (fun w => GTN w a b) z (basis i) := by
      have e : (fun w => Ef w a b) = fun w => pullMetric AH.endMap w a b - GTN w a b := by
        funext w; simp [hEf, GTN]
      have hh : HasFDerivAt (fun w => pullMetric AH.endMap w a b - GTN w a b) _ z :=
        (hPd z hz0 a b).hasFDerivAt.sub ((DPoly.gtn hT0 a b).1 z hz0).hasFDerivAt
      rw [e, hh.fderiv]; rfl
    dsimp only
    rw [← hsub, hder]
    have h := AH.metric_close 1 z hz'
    have hn : ‖iteratedFDeriv ℝ 1 Ef z‖ = ‖fderiv ℝ Ef z‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    rw [hn] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    calc |fderiv ℝ Ef z (basis i) a b| ≤ ‖fderiv ℝ Ef z (basis i)‖ :=
          (norm_le_pi_norm (fderiv ℝ Ef z (basis i) a) b).trans (norm_le_pi_norm (fderiv ℝ Ef z (basis i)) a)
              |> fun h' => by simpa using h'
      _ ≤ ‖fderiv ℝ Ef z‖ * ‖basis i‖ := (fderiv ℝ Ef z).le_opNorm _
      _ ≤ ‖fderiv ℝ Ef z‖ * 1 := mul_le_mul_of_nonneg_left (norm_basis_le i) (norm_nonneg _)
      _ ≤ AH.C 1 * Real.exp (-AH.c * sqNorm z) := by rw [mul_one]; exact h
      _ = _ := by simp

/-- **B3.** For `β ≥ 0`, the coordinate Laplacians of `t^{-β}` for the pulled-back metric and for
the model differ by at most `C (2t)^N e^{-ct}` for `t > T`, with `T > R₁`, `T ≥ 4`. -/
theorem coordLap_close_aux (β : ℝ) (hβ : 0 ≤ β) : ∃ (C : ℝ) (N : ℕ) (T : ℝ), AH.R₁ < T ∧ 4 ≤ T ∧
    ∀ z : C2, T < sqNorm z →
      |coordLap (pullMetric AH.endMap) (fun w => sqNorm w ^ (-β)) z -
        coordLap GTN (fun w => sqNorm w ^ (-β)) z| ≤ C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) := by
  set T0 : ℝ := max 4 AH.R₁ with hT0
  have hT03 : (3:ℝ) ≤ T0 := by have := le_max_left 4 AH.R₁; linarith
  have hR : AH.R₁ ≤ T0 := le_max_right _ _
  obtain ⟨hPd, hE0, hE1⟩ := metric_close_entries AH T0 hT03 hR
  obtain ⟨T1, hT1, hex⟩ := lap_perturb AH.c_pos hT03 (pullMetric AH.endMap) (fun w => sqNorm w ^ (-β)) hPd hE0 hE1
    (fun j => DPoly.grad_rpow (by linarith) hβ j)
  obtain ⟨C, N, hCN⟩ := hex
  refine ⟨C, N, T1 + 1, ?_, ?_, fun z hz => hCN z (by linarith)⟩
  · have := le_max_right 4 AH.R₁; linarith [le_max_right 4 AH.R₁]
  · have := le_max_left 4 AH.R₁; linarith

end EinsteinSmallDiameter.Construction.AHEndAux
