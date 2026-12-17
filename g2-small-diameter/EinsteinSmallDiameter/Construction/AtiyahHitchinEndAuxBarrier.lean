import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxJac
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxDist
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLap
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxSmooth
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxClose
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxB1
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Chart

/-!
# Proof structure of `barrier_of_end`  (`Δ r^{-β} ≤ -c r^{-β-2}` far out)

Route (all in the real coordinates of `ℂ²`, through the local diffeomorphism `endMap`):
* `pullMetric_smooth`  : the coefficients of `pullMetric endMap` are `C^∞` on `{t > R₁}` (needed so that
  `iteratedFDeriv` in `metric_close` is the true derivative).
* `lap_endMap_eq_coordLap` : `Δ_Y (r^{-β}) (endMap z) = coordLap (pullMetric endMap) (t^{-β}) z`, with
  `coordLap g f = (√det g)⁻¹ ∑_i ∂_i(√det g ∑_j g^{ij} ∂_j f)` (library-facing; use
  `TauCeti.Manifold.laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian` with the chart `endMap⁻¹`, or the
  naturality `laplaceBeltrami_comp` for a local isometry from `({t>R₁}, pullMetric)`).
* `coordLap_model` (in `AtiyahHitchinEndAuxLap.lean`, together with the definitions `coordLap`, `GTN`) : exact value on the model: `Δ_TN t^{-β} = -V⁻¹ β(1-β) t^{-β-2}`. Hand proof: `g_TN⁻¹ dt =
  ∇t/(4tV)·(…)`, `√det g_TN = 32(t-2)`, so `Δ φ(t) = (2φ' + tφ'')/(t-2)`, `φ = t^{-β}` gives
  `-β(1-β) t^{-β-1}/(t-2)`. (Matrices: `T Tᵀ = diag(4t,4t,4t,16/t)` of `AuxJac`.)
* `coordLap_close` : `|coordLap P f - coordLap G f| ≤ C (2t)^N e^{-ct}` from `metric_close` at orders `0,1,2`
  (derivative of the inverse and of `√det`; `G⁻¹` has entries `≤ t/…`).
* assembly (proved below from the three lemmas): `barrier_of_end`.
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

noncomputable local instance : IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- B0 (in `AtiyahHitchinEndAuxSmooth.lean`). Smoothness of the pulled-back coefficients. -/
theorem pullMetric_smooth (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => pullMetric AH.endMap z a b) {z | AH.R₁ < sqNorm z} :=
  pullMetric_smooth_aux AH a b

/-- B1 (in `AtiyahHitchinEndAuxB1.lean`). The Laplacian of `r^{-β}` at `endMap z` is the coordinate Laplacian of the pulled-back metric. -/
theorem lap_endMap_eq_coordLap (β : ℝ) (z : C2) (hz : AH.R₁ < sqNorm z) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E4) (fun y => AH.r y ^ (-β)) (AH.endMap z) =
      coordLap (pullMetric AH.endMap) (fun w => sqNorm w ^ (-β)) z :=
  lap_endMap_eq_coordLap_aux AH β z hz

/-- B3 (in `AtiyahHitchinEndAuxClose.lean`; for `β ≥ 0`, for `t > T` with `T > R₁`,
`T ≥ 4`; a uniform bound cannot hold near `t = R₁`, where nothing controls `P⁻¹`). Perturbation. -/
theorem coordLap_close (β : ℝ) (hβ : 0 ≤ β) : ∃ (C : ℝ) (N : ℕ) (T : ℝ), AH.R₁ < T ∧ 4 ≤ T ∧
    ∀ z : C2, T < sqNorm z →
      |coordLap (pullMetric AH.endMap) (fun w => sqNorm w ^ (-β)) z -
        coordLap GTN (fun w => sqNorm w ^ (-β)) z| ≤ C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) :=
  coordLap_close_aux AH β hβ

/-- Polynomial times exponential decay. -/
theorem poly_exp_small (c K ε : ℝ) (N : ℕ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * (2 * t) ^ N * t ^ 3 * Real.exp (-c * t) ≤ ε := by
  set M : ℕ := N + 4 with hM
  refine ⟨max 1 (|K| * 2 ^ N * (M.factorial : ℝ) / (ε * c ^ M)), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hT : |K| * 2 ^ N * (M.factorial : ℝ) / (ε * c ^ M) ≤ t := le_trans (le_max_right _ _) ht
  have h1 : (c * t) ^ M / (M.factorial : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) (by positivity) M
  have hfac : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have h2 : |K| * 2 ^ N * (M.factorial : ℝ) ≤ t * (ε * c ^ M) := by
    rwa [div_le_iff₀ (by positivity)] at hT
  have h3 : K * (2 * t) ^ N * t ^ 3 ≤ ε * Real.exp (c * t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hε.le)
    have e1 : K * (2 * t) ^ N * t ^ 3 ≤ |K| * 2 ^ N * t ^ (N + 3) := by
      rw [mul_pow, pow_add]
      have : 0 ≤ (2:ℝ) ^ N * t ^ N * t ^ 3 := by positivity
      calc K * (2 ^ N * t ^ N) * t ^ 3 = K * ((2:ℝ) ^ N * t ^ N * t ^ 3) := by ring
        _ ≤ |K| * ((2:ℝ) ^ N * t ^ N * t ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self K) this
        _ = |K| * 2 ^ N * (t ^ N * t ^ 3) := by ring
    refine e1.trans ?_
    rw [mul_pow, ← mul_div_assoc, le_div_iff₀ hfac]
    have : t ^ (N + 3) * (t * (ε * c ^ M)) = ε * c ^ M * t ^ M := by rw [hM]; ring
    have h4 : 0 ≤ t ^ (N + 3) := by positivity
    calc |K| * 2 ^ N * t ^ (N + 3) * (M.factorial : ℝ)
        = t ^ (N + 3) * (|K| * 2 ^ N * (M.factorial : ℝ)) := by ring
      _ ≤ t ^ (N + 3) * (t * (ε * c ^ M)) := mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by rw [this]; ring
  have h5 : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h5]
  have hpos := Real.exp_pos (c * t)
  calc K * (2 * t) ^ N * t ^ 3 * (Real.exp (c * t))⁻¹ = (K * (2 * t) ^ N * t ^ 3) / Real.exp (c * t) := by ring
    _ ≤ ε := by rw [div_le_iff₀ hpos]; linarith

/-- **`barrier_of_end`** (statement of the lemma), from `B1`, `B2`, `B3`. -/
theorem barrier_end : ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ R c : ℝ, AH.R₁ ≤ R ∧ 0 < c ∧ ∀ y : AH.Y, R ≤ AH.r y →
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E4) (fun z => AH.r z ^ (-β)) y ≤ -c * AH.r y ^ (-β - 2) := by
  intro β hβ
  obtain ⟨C, N, T2, hT2R, hT24, hC⟩ := coordLap_close AH β hβ.1.le
  set κ : ℝ := β * (1 - β) with hκ
  have hκ0 : 0 < κ := mul_pos hβ.1 (by linarith [hβ.2])
  obtain ⟨T, hT1, hT⟩ := poly_exp_small AH.c C (κ / 2) N AH.c_pos (by positivity)
  refine ⟨max T T2 + 1, κ / 2, ?_, by positivity, fun y hy => ?_⟩
  · linarith [le_max_right T T2]
  have hyR : AH.R₁ < AH.r y := by linarith [le_max_right T T2]
  obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hyR
  rw [AH.r_endMap z hz] at hy ⊢
  have hzT : T ≤ sqNorm z := by linarith [le_max_left T T2]
  have hz4 : 4 ≤ sqNorm z := by linarith [le_max_right T T2]
  have ht1 : 1 ≤ sqNorm z := by linarith
  have ht0 : 0 < sqNorm z := by linarith
  have hB1 := lap_endMap_eq_coordLap AH β z hz
  have hB2 := coordLap_model β z hz4
  have hB3 := hC z (by linarith [le_max_right T T2])
  have hq : 0 < sqNorm z ^ (-β - 2) := Real.rpow_pos_of_pos ht0 _
  have hV0 : 0 < Vfun z := by
    unfold Vfun
    have : 2 / sqNorm z ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
    linarith
  have hV1 : Vfun z ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm z := by positivity
    linarith
  have hVi : 1 ≤ (Vfun z)⁻¹ := one_le_inv_iff₀.2 ⟨hV0, hV1⟩
  have hm3 : sqNorm z ^ (-3 : ℝ) ≤ sqNorm z ^ (-β - 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hβ.2])
  have hX := hT (sqNorm z) hzT
  have hX' : C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) ≤ κ / 2 * sqNorm z ^ (-β - 2) := by
    have h3 : sqNorm z ^ (-3 : ℝ) = ((sqNorm z) ^ 3)⁻¹ := by
      rw [Real.rpow_neg ht0.le]; norm_cast
    have hp3 : 0 < sqNorm z ^ 3 := by positivity
    have : C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) ≤ κ / 2 * (sqNorm z ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp3]; linarith
    refine this.trans ?_
    rw [← h3]; exact mul_le_mul_of_nonneg_left hm3 (by positivity)
  have habs := (abs_le.1 hB3).2
  rw [hB1]
  have hmodel : -(Vfun z)⁻¹ * (β * (1 - β)) * sqNorm z ^ (-β - 2) ≤ -κ * sqNorm z ^ (-β - 2) := by
    have : κ ≤ (Vfun z)⁻¹ * κ := le_mul_of_one_le_left hκ0.le hVi
    nlinarith
  linarith

end EinsteinSmallDiameter.Construction.AHEndAux
