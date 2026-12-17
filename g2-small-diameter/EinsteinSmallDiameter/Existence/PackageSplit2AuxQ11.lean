import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ10

/-!
# Helpers of `PackageSplit2.lean`: the `π_K` part of `N η - N η'` and the weak derivative of `Q(η)`

`hq_piK_bound`: `‖π_K(f_η - f_η')‖ ≤ K W_δ (‖η‖+‖η'‖)‖η-η'‖` (`f_η = -τ₀Q_φ(η)`), uniformly in `i`: pointwise
`|f_η - f_η'|_φ ≤ |τ₀| C_q C_s² W_δ E w_δ` (`hq_formNorm_Q`, `ps2_formNorm_le_w`) and `∫ w_δ dμ ≤ K_w` (`hq_wint`).
`hq_weak`: `d(-τ₀ Q_φ(η))` is the weak derivative of `-τ₀ Q_φ(η)` (`C¹` form).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hq_formNorm_smul {k : ℕ} (w : Alt 3) (c : ℝ) (a : Alt k) :
    formNorm w (c • a) = |c| * formNorm w a := by
  unfold formNorm
  have : pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (c • a) =
      c • pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) a := by ext v; rfl
  rw [this, norm_smul, Real.norm_eq_abs]

set_option maxHeartbeats 800000 in
theorem hq_piK_bound (H : L2Hyps D α δ) : ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ (i : ℕ)
    (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η η' : S.X),
      ‖η‖ ≤ r / ((D i).Lb / (D i).gs) ^ |δ| → ‖η'‖ ≤ r / ((D i).Lb / (D i).gs) ^ |δ| →
      ‖(D i).piK4 (H.κ i) ((-(D i).τ₀ • (D i).Q (S.toForm η)) - (-(D i).τ₀ • (D i).Q (S.toForm η')))‖ ≤
        K * ((D i).Lb / (D i).gs) ^ |δ| * ((‖η‖ + ‖η'‖) * ‖η - η'‖) := by
  obtain ⟨rs, hrs, Cq, hCq0, hq⟩ := hq_formNorm_Q
  obtain ⟨Cs, hCs0, hCs⟩ := ps2_formNorm_le_w H
  obtain ⟨Kw, hKw0, hKw⟩ := hq_wint H
  obtain ⟨C₁, hC₁0, hκ1, -, -⟩ := H.kernel.C₁
  have hc₀ := H.G.c₀_pos
  set K0 : ℝ := (max H.G.C₀ 0) ^ (((3 : ℕ) : ℝ) / 2) with hK0
  have hK0n : 0 ≤ K0 := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨rs / (Cs + 1), 7 * (35 * ((K0 * C₁) * (Cq * Cs ^ 2 * Kw))), by positivity, by positivity, ?_⟩
  intro i S η η' hη hη'
  set W : ℝ := ((D i).Lb / (D i).gs) ^ |δ| with hW
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hWpos : 0 < W := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  set E : ℝ := (‖η‖ + ‖η'‖) * ‖η - η'‖ with hE
  have hE0 : 0 ≤ E := by positivity
  have hηr : W * ‖η‖ ≤ rs / (Cs + 1) := by have := (le_div_iff₀ hWpos).1 hη; linarith
  have hη'r : W * ‖η'‖ ≤ rs / (Cs + 1) := by have := (le_div_iff₀ hWpos).1 hη'; linarith
  have hCsr : Cs * (rs / (Cs + 1)) ≤ rs := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hw0 : ∀ x : (D i).M, (D i).w 0 x = 1 := fun x => by simp [G2Datum.w]
  have hκb : ∀ a x, formNorm ((D i).φ x) (H.κ i a x) ≤ K0 * C₁ := by
    intro a x
    have hf : (H.G.atlas i).weightedNorm 1 0 0 (H.κ i a) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hκ1 i a)
    have h := ps2_formNorm_le_wn (H.G.atlas i) hc₀ (H.κ i a) 0 hf x
    rw [hw0, mul_one] at h
    have h2 : ((H.G.atlas i).weightedNorm 1 0 0 (H.κ i a)).toReal ≤ C₁ :=
      ENNReal.toReal_le_of_le_ofReal hC₁0 (hκ1 i a)
    exact h.trans (mul_le_mul_of_nonneg_left h2 hK0n)
  set B : ℝ := |(D i).τ₀| * (Cq * Cs ^ 2 * W * E) with hB
  have hB0 : 0 ≤ B := by positivity
  have hfn : ∀ x : (D i).M, formNorm ((D i).φ x) (((-(D i).τ₀ • (D i).Q (S.toForm η)) - (-(D i).τ₀ • (D i).Q (S.toForm η'))) x) ≤
      B * (D i).w δ x := by
    intro x
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos ((D i).ρ_pos x) hLb) _
    have hwW : (D i).w δ x ≤ W := hd_w_le (D i) H.hδ0.le x
    have hn1 := hCs i S η x
    have hn2 := hCs i S η' x
    have hn3 := hCs i S (η - η') x
    have hz1 : formNorm ((D i).φ x) (S.toForm η x) ≤ Cs * W * ‖η‖ :=
      hn1.trans (by
        calc Cs * (D i).w δ x * ‖η‖ ≤ Cs * W * ‖η‖ := by gcongr)
    have hz2 : formNorm ((D i).φ x) (S.toForm η' x) ≤ Cs * W * ‖η'‖ :=
      hn2.trans (by
        calc Cs * (D i).w δ x * ‖η'‖ ≤ Cs * W * ‖η'‖ := by gcongr)
    have hrs1 : formNorm ((D i).φ x) (S.toForm η x) ≤ rs :=
      hz1.trans (by nlinarith [mul_le_mul_of_nonneg_left hηr hCs0])
    have hrs2 : formNorm ((D i).φ x) (S.toForm η' x) ≤ rs :=
      hz2.trans (by nlinarith [mul_le_mul_of_nonneg_left hη'r hCs0])
    have hqq := (hq ((D i).φ x) (S.toForm η x) (S.toForm η' x) ((D i).positive x) hrs1 hrs2).2
    have hdd : S.toForm (η - η') x = S.toForm η x - S.toForm η' x := by
      rw [map_sub]; rfl
    rw [hdd] at hn3
    have hxe : (((-(D i).τ₀ • (D i).Q (S.toForm η)) - (-(D i).τ₀ • (D i).Q (S.toForm η'))) x) =
        (-(D i).τ₀) • (thetaRem ((D i).φ x) (S.toForm η x) - thetaRem ((D i).φ x) (S.toForm η' x)) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [smul_sub]; rfl
    rw [hxe]
    refine le_trans (le_of_eq (hq_formNorm_smul _ _ _)) ?_
    rw [abs_neg]
    refine (mul_le_mul_of_nonneg_left hqq (abs_nonneg _)).trans ?_
    have hsum : formNorm ((D i).φ x) (S.toForm η x) + formNorm ((D i).φ x) (S.toForm η' x) ≤
        Cs * W * (‖η‖ + ‖η'‖) := by nlinarith
    have h4 : Cq * (formNorm ((D i).φ x) (S.toForm η x) + formNorm ((D i).φ x) (S.toForm η' x)) *
        formNorm ((D i).φ x) (S.toForm η x - S.toForm η' x) ≤
        Cq * (Cs * W * (‖η‖ + ‖η'‖)) * (Cs * (D i).w δ x * ‖η - η'‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum hCq0) hn3
        (show 0 ≤ formNorm ((D i).φ x) (S.toForm η x - S.toForm η' x) from norm_nonneg _) (by positivity)
    calc |(D i).τ₀| * (Cq * (formNorm ((D i).φ x) (S.toForm η x) + formNorm ((D i).φ x) (S.toForm η' x)) *
          formNorm ((D i).φ x) (S.toForm η x - S.toForm η' x)) ≤
        |(D i).τ₀| * (Cq * (Cs * W * (‖η‖ + ‖η'‖)) * (Cs * (D i).w δ x * ‖η - η'‖)) :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      _ = B * (D i).w δ x := by simp only [hB, hE]; ring
  have hpa : ∀ a : Fin 7, |(((D i).piK4 (H.κ i)) ((-(D i).τ₀ • (D i).Q (S.toForm η)) -
      (-(D i).τ₀ • (D i).Q (S.toForm η')))) a| ≤ 35 * ((K0 * C₁) * (Cq * Cs ^ 2 * Kw)) * (W * E) := by
    intro a
    have h := hq_piK_w (D i) (H.κ i) ((-(D i).τ₀ • (D i).Q (S.toForm η)) - (-(D i).τ₀ • (D i).Q (S.toForm η'))) a δ (K0 * C₁) B Kw
      (by positivity) hB0 hKw0 (hκb a) hfn (hKw i)
    refine h.trans (le_of_eq ?_)
    have hτ : |(D i).τ₀| ≠ 0 := abs_ne_zero.2 (D i).τ₀_ne
    simp only [hB]
    field_simp
  refine (sia_norm_le_sum _).trans ?_
  calc ∑ a : Fin 7, |(((D i).piK4 (H.κ i)) ((-(D i).τ₀ • (D i).Q (S.toForm η)) - (-(D i).τ₀ • (D i).Q (S.toForm η')))) a| ≤
      ∑ _a : Fin 7, 35 * ((K0 * C₁) * (Cq * Cs ^ 2 * Kw)) * (W * E) := Finset.sum_le_sum fun a _ => hpa a
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

theorem hq_weak (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η : S.X)
    (hpos : ∀ x, IsPositive ((D i).φ x + S.toForm η x)) :
    (H.G.atlas i).HasWeakExtDeriv (-(D i).τ₀ • (D i).Q (S.toForm η))
      (TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q (S.toForm η))) := by
  have hT1 : TauCeti.IsSmoothForm 𝓘₇ 1 (-(D i).τ₀ • (D i).Q (S.toForm η)) :=
    (hq_isSmooth1_Q (D i) (S.toForm η) (S.c1X η) hpos).smul _
  intro x
  have e' : chartReading ((H.G.atlas i).chart x) (TauCeti.mextDeriv (-(D i).τ₀ • (D i).Q (S.toForm η))) =
      extDeriv (chartReading ((H.G.atlas i).chart x) (-(D i).τ₀ • (D i).Q (S.toForm η))) :=
    funext fun p => chartReading_mextDeriv ((H.G.atlas i).chart x)
      (((H.G.atlas i).smooth x).of_le (by simp)) _ hT1 p
  rw [e']
  exact hasWeakExtDerivOn_extDeriv isOpen_ball
    (contDiff_chartReading ((H.G.atlas i).chart x) ((H.G.atlas i).smooth x) _ hT1).contDiffOn

end Existence
end EinsteinSmallDiameter
