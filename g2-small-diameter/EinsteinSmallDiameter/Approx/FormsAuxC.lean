import EinsteinSmallDiameter.Approx.FormsAux
import EinsteinSmallDiameter.Assembly.PotentialDecay

/-!
# Analytic helpers for `cF_near_one` (pure estimates on the Green function and the array potential)

Prefix `fcC_`. Nothing here mentions the potentials of `Forms.lean`.
-/

open EinsteinSmallDiameter.Assembly.Potentials Metric
open EinsteinSmallDiameter.Approx.FormsAuxGreen

namespace EinsteinSmallDiameter.Approx

/-- `G` is bounded away from the lattice (compactness of a fundamental square minus the balls). -/
theorem fcC_G_far {G g : E2 → ℝ} (h : GProps G g) :
    ∃ M : ℝ, ∀ v : E2, (∀ m n : ℤ, 1 / 16 ≤ (v 0 - m) ^ 2 + (v 1 - n) ^ 2) → |G v| ≤ M := by
  set K : Set E2 := {v | |v 0| ≤ 1 / 2 ∧ |v 1| ≤ 1 / 2 ∧ 1 / 16 ≤ v 0 ^ 2 + v 1 ^ 2} with hK
  have hc0 : Continuous fun v : E2 => v 0 := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun v : E2 => v 1 := (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  have hcl : IsClosed K := by
    refine IsClosed.inter (isClosed_le hc0.abs continuous_const) (IsClosed.inter
      (isClosed_le hc1.abs continuous_const)
      (isClosed_le continuous_const ((hc0.pow 2).add (hc1.pow 2))))
  have hbd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 1)).subset ?_
    rintro v ⟨a, b, -⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_one]
    have := abs_le.1 a; have := abs_le.1 b
    nlinarith
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hsub : K ⊆ (rectLattice 1 1)ᶜ := by
    rintro v ⟨a, b, c⟩ ⟨m, n, h0, h1⟩
    have a' := abs_le.1 a; have b' := abs_le.1 b
    rw [h0] at a' c; rw [h1] at b' c
    have hm : (m : ℝ) = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith [a'.2]
      have h2 : (-1 : ℝ) < m := by linarith [a'.1]
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      have : m = 0 := by omega
      simp [this]
    have hn : (n : ℝ) = 0 := by
      have h1 : (n : ℝ) < 1 := by linarith [b'.2]
      have h2 : (-1 : ℝ) < n := by linarith [b'.1]
      have : n < 1 := by exact_mod_cast h1
      have : -1 < n := by exact_mod_cast h2
      have : n = 0 := by omega
      simp [this]
    rw [hm, hn] at c
    norm_num at c
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    ((h.smooth.continuousOn).mono hsub)
  refine ⟨M, fun v hv => ?_⟩
  set m : ℤ := round (v 0)
  set n : ℤ := round (v 1)
  have hmem : v - lv m n ∈ K := by
    refine ⟨?_, ?_, ?_⟩
    · have := abs_sub_round (v 0)
      simpa [lv, m] using this.trans (le_refl _) |>.trans (by norm_num)
    · have := abs_sub_round (v 1)
      simpa [lv, n] using this.trans (le_refl _) |>.trans (by norm_num)
    · have := hv m n
      simpa [lv] using this
  have e : G v = G (v - lv m n) := by
    have := h.per_lat (v - lv m n) (lv m n) (lv_mem m n)
    rw [sub_add_cancel] at this
    exact this
  rw [e]
  simpa using hM _ hmem


/-- `arrayPot` is bounded near the axis away from the charges (reduce mod `2 e_z`, then
`arrSum_bound` on the ball of radius `3/2`). -/
theorem fcC_arrayPot_bd :
    ∃ M : ℝ, ∀ Y : E3, rhoAx Y ≤ 1 / 2 → (∀ j : ℤ, 1 / 8 ≤ ‖Y - (2 * (j : ℝ)) • ez‖) →
      |arrayPot Y| ≤ M := by
  refine ⟨2 * (8 + ∑' j : ℕ, 20 / ((j : ℝ) + 1) ^ 2), fun Y hρ hd => ?_⟩
  set k : ℤ := round (Y 2 / 2) with hk
  set Y' : E3 := Y - (2 * (k : ℝ)) • ez with hY'
  have e1 : arrayPot Y' = arrayPot Y := by
    have := FormsAuxArr.arrayPot_shift_int Y' k
    rw [hY', sub_add_cancel] at this
    rw [hY']; exact this.symm
  have hlow : 1 / 8 ≤ ‖Y'‖ := hd k
  have hnorm : ‖Y'‖ = Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + (Y 2 - 2 * k) ^ 2) := FormsAuxArr.norm_shift Y _
  have hr2 : Y 0 ^ 2 + Y 1 ^ 2 ≤ 1 / 4 := by
    have := rho_sq Y
    have h0 : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
    nlinarith
  have hz : (Y 2 - 2 * k) ^ 2 ≤ 1 := by
    have := abs_sub_round (Y 2 / 2)
    rw [← hk] at this
    have := abs_le.1 this
    nlinarith [this.1, this.2]
  have hup : ‖Y'‖ ≤ 3 / 2 := by
    rw [hnorm]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hS := arrSum_bound Y' hup
  rw [← e1, arrayPot_eq]
  have hinv : 1 / ‖Y'‖ ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hinv0 : 0 ≤ 1 / ‖Y'‖ := by positivity
  rw [abs_mul]
  have : |1 / ‖Y'‖ + ∑' j : ℕ, arrTerm j Y'| ≤ 8 + ∑' j : ℕ, 20 / ((j : ℝ) + 1) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hinv0]
    have := Real.norm_eq_abs (∑' j : ℕ, arrTerm j Y')
    linarith
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  linarith

/-- The oscillating part of the array potential is bounded for `ρ ≥ 1/2`. -/
theorem fcC_osc_bd :
    ∃ C : ℝ, ∀ Y : E3, 1 / 2 ≤ rhoAx Y →
      |arrayPot Y - (2 * Real.log (rhoAx Y / 4) + 2 * Real.eulerMascheroniConstant)| ≤ C := by
  obtain ⟨C, hC⟩ := arrayPot_osc_decay
  refine ⟨|C|, fun Y hY => ?_⟩
  have := hC 0 (by norm_num) Y hY
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  refine this.trans ?_
  have h1 : Real.exp (-Real.pi * rhoAx Y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
    nlinarith [Real.pi_pos]
  calc C * Real.exp (-Real.pi * rhoAx Y) ≤ |C| * Real.exp (-Real.pi * rhoAx Y) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = |C| := mul_one _

theorem fcC_rho_smul (c : ℝ) (hc : 0 ≤ c) (X : E3) : rhoAx (c • X) = c * rhoAx X := by
  unfold rhoAx
  have : (c • X) 0 ^ 2 + (c • X) 1 ^ 2 = c ^ 2 * (X 0 ^ 2 + X 1 ^ 2) := by simp; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem fcC_log (L LT ε : ℝ) (hLT : 0 < LT) (hL : 4 * LT ≤ L) (hε : 0 < ε)
    (hrel : ε * L ^ 2 = 5 / (2 * Real.pi) * LT ^ 2) :
    Real.log 2 ≤ Real.log (1 / ε) ∧ 0 ≤ Real.log (L / (2 * LT)) ∧
    2 * Real.log (L / (2 * LT)) ≤ Real.log (1 / ε) ∧ 2 * Real.log (4 * L / LT) ≤ 5 * Real.log (1 / ε) := by
  have hpi := Real.pi_gt_three
  have hL0 : 0 < L := by linarith
  have h1 : ε * (4 * LT) ^ 2 ≤ ε * L ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    nlinarith
  have hq : 5 / (2 * Real.pi) ≤ 5 / 6 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hε2 : 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    have : 5 / (2 * Real.pi) * LT ^ 2 ≤ 5 / 6 * LT ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    nlinarith [sq_nonneg LT, hLT]
  have hℓ : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hε2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hℓ, ?_, ?_, ?_⟩
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]; linarith
  · have e : 2 * Real.log (L / (2 * LT)) = Real.log ((L / (2 * LT)) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hε]
    have : (L / (2 * LT)) ^ 2 * ε = 5 / (8 * Real.pi) := by
      calc (L / (2 * LT)) ^ 2 * ε = (ε * L ^ 2) / (2 * LT) ^ 2 := by ring
        _ = 5 / (8 * Real.pi) := by rw [hrel]; field_simp; ring
    rw [this, div_le_one (by positivity)]; linarith
  · have e : 2 * Real.log (4 * L / LT) = Real.log ((4 * L / LT) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    have hy : (4 * L / LT) ^ 2 ≤ 2 ^ 4 * (1 / ε) := by
      rw [show (2:ℝ) ^ 4 * (1 / ε) = 2 ^ 4 / ε by ring, le_div_iff₀ hε]
      have : (4 * L / LT) ^ 2 * ε = 40 / Real.pi := by
        calc (4 * L / LT) ^ 2 * ε = 16 * (ε * L ^ 2) / LT ^ 2 := by ring
          _ = 40 / Real.pi := by rw [hrel]; field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]; nlinarith
    calc Real.log ((4 * L / LT) ^ 2) ≤ Real.log (2 ^ 4 * (1 / ε)) := Real.log_le_log (by positivity) hy
      _ = 4 * Real.log 2 + Real.log (1 / ε) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ _ := by linarith

theorem fcC_near {G g : E2 → ℝ} (h : GProps G g) (Cg : ℝ)
    (hg : ∀ x ∈ ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ 0 g x‖ ≤ Cg) :
    ∃ K : ℝ, ∀ (L LT ε : ℝ) (χ : ℝ → ℝ), 0 < LT → 4 * LT ≤ L → 0 < ε →
      ε * L ^ 2 = 5 / (2 * Real.pi) * LT ^ 2 → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) →
      (∀ t, t ≤ 1 → χ t = 1) →
      ∀ (v' : E2) (Y : E3) (ρ0 : ℝ), ‖v'‖ < 1 / 4 → rhoAx Y = 2 * L * ‖v'‖ / LT →
        ρ0 = LT * rhoAx Y → (∀ j : ℤ, 1 / 8 ≤ ‖Y - (2 * (j : ℝ)) • ez‖) →
        |2 * ε * G v' + χ (ρ0 / (L / 4)) * (ε * (arrayPot Y -
          (2 * Real.log (rhoAx Y / 4) + 2 * Real.eulerMascheroniConstant)))| ≤
          ε * (K + 5 * Real.log (1 / ε)) := by
  obtain ⟨Ma, hMa⟩ := fcC_arrayPot_bd
  obtain ⟨Co, hCo⟩ := fcC_osc_bd
  set γ := Real.eulerMascheroniConstant with hγ
  refine ⟨2 * |G 0| + |Ma| + 2 * |γ| + 2 * |Cg| + |Co|, ?_⟩
  intro L LT ε χ hLT hL hε hrel hχ hχ1 v' Y ρ0 hs hY hρ0 hd
  obtain ⟨hl2, hΛ0, hΛ1, hΛ2⟩ := fcC_log L LT ε hLT hL hε hrel
  have hL0 : 0 < L := by linarith
  have hlpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / ε) with hℓ
  have hs0 : 0 ≤ ‖v'‖ := norm_nonneg _
  have hρY0 : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
  have hgb : |g v'| ≤ |Cg| := by
    have := hg v' (by rw [mem_ball_zero_iff]; linarith)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hχa : |χ (ρ0 / (L / 4))| ≤ 1 := by
    rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2
  -- final comparison
  have fin : ∀ B : ℝ, B ≤ 2 * |G 0| + |Ma| + 2 * |γ| + 2 * |Cg| + |Co| + 5 * ℓ → 
      0 ≤ ε → ε * B ≤ ε * (2 * |G 0| + |Ma| + 2 * |γ| + 2 * |Cg| + |Co| + 5 * ℓ) :=
    fun B hB hε' => mul_le_mul_of_nonneg_left hB hε'
  by_cases hs00 : ‖v'‖ = 0
  · have hv0 : v' = 0 := norm_eq_zero.1 hs00
    have hρ : rhoAx Y = 0 := by rw [hY, hs00]; simp
    have hap := hMa Y (by rw [hρ]; norm_num) hd
    subst hv0
    rw [hρ]
    simp only [zero_div, Real.log_zero, mul_zero, zero_add]
    refine (abs_add_le _ _).trans ?_
    have h1 : |2 * ε * G 0| = 2 * ε * |G 0| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
    have h2 : |χ (ρ0 / (L / 4)) * (ε * (arrayPot Y - 2 * γ))| ≤ ε * (|Ma| + 2 * |γ|) := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have : |arrayPot Y - 2 * γ| ≤ |Ma| + 2 * |γ| := by
        refine (abs_sub _ _).trans ?_
        have : |2 * γ| = 2 * |γ| := by rw [abs_mul]; norm_num
        rw [this]; linarith [hap, le_abs_self Ma]
      calc |χ (ρ0 / (L / 4))| * (ε * |arrayPot Y - 2 * γ|) ≤ 1 * (ε * (|Ma| + 2 * |γ|)) := by
            apply mul_le_mul hχa (mul_le_mul_of_nonneg_left this hε.le) (by positivity) zero_le_one
        _ = _ := one_mul _
    have := fin (2 * |G 0| + (|Ma| + 2 * |γ|)) (by linarith [abs_nonneg Cg, abs_nonneg Co, hlpos, hl2]) hε.le
    nlinarith [this, h1, h2]
  have hspos : 0 < ‖v'‖ := lt_of_le_of_ne hs0 (Ne.symm hs00)
  have hv0 : v' ≠ 0 := fun h0 => hs00 (by rw [h0]; simp)
  have hGv : G v' = Real.log ‖v'‖ + g v' := h.expand v' (by rw [mem_ball_zero_iff]; linarith) hv0
  have hρYe : rhoAx Y = 2 * L / LT * ‖v'‖ := by rw [hY]; ring
  by_cases hρ : rhoAx Y < 1 / 2
  · have hχ1' : χ (ρ0 / (L / 4)) = 1 := by
      apply hχ1
      rw [div_le_one (by positivity), hρ0]
      nlinarith
    have hlog : Real.log (rhoAx Y / 4) = Real.log (L / (2 * LT)) + Real.log ‖v'‖ := by
      rw [← Real.log_mul (by positivity) hspos.ne']
      congr 1
      rw [hρYe]; field_simp; ring
    have hap := hMa Y hρ.le hd
    rw [hχ1', hGv, hlog]
    have e : 2 * ε * (Real.log ‖v'‖ + g v') + 1 * (ε * (arrayPot Y -
        (2 * (Real.log (L / (2 * LT)) + Real.log ‖v'‖) + 2 * γ))) =
        2 * ε * g v' + ε * arrayPot Y - 2 * ε * Real.log (L / (2 * LT)) - 2 * ε * γ := by ring
    rw [e]
    have b1 : |2 * ε * g v' + ε * arrayPot Y - 2 * ε * Real.log (L / (2 * LT)) - 2 * ε * γ| ≤
        2 * ε * |g v'| + ε * |arrayPot Y| + 2 * ε * Real.log (L / (2 * LT)) + 2 * ε * |γ| := by
      have t1 : |2 * ε * g v'| = 2 * ε * |g v'| := by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
      have t2 : |ε * arrayPot Y| = ε * |arrayPot Y| := by rw [abs_mul, abs_of_pos hε]
      have t3 : |2 * ε * Real.log (L / (2 * LT))| = 2 * ε * Real.log (L / (2 * LT)) := by
        rw [abs_of_nonneg (by positivity)]
      have t4 : |2 * ε * γ| = 2 * ε * |γ| := by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
      calc _ ≤ |2 * ε * g v'| + |ε * arrayPot Y| + |2 * ε * Real.log (L / (2 * LT))| + |2 * ε * γ| := by
            refine (abs_sub _ _).trans ?_
            refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
            exact add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [t1, t2, t3, t4]
    have := fin (2 * |Cg| + |Ma| + 2 * |γ| + Real.log (L / (2 * LT)) * 2) (by
      nlinarith [abs_nonneg Cg, abs_nonneg Co, abs_nonneg (G 0), abs_nonneg Ma, abs_nonneg γ]) hε.le
    nlinarith [this, b1, mul_le_mul_of_nonneg_left hgb (by positivity : (0:ℝ) ≤ 2 * ε),
      mul_le_mul_of_nonneg_left (hap.trans (le_abs_self Ma)) hε.le,  abs_nonneg Cg]
  · rw [not_lt] at hρ
    have hosc := hCo Y hρ
    have hsl : Real.log ‖v'‖ ≤ 0 := Real.log_nonpos hs0 (by linarith)
    have hsge : LT / (4 * L) ≤ ‖v'‖ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 2 * LT ≤ rhoAx Y * LT := by nlinarith
      rw [hρYe] at this
      field_simp at this
      nlinarith
    have hlogs : -Real.log (4 * L / LT) ≤ Real.log ‖v'‖ := by
      have : Real.log (LT / (4 * L)) ≤ Real.log ‖v'‖ := Real.log_le_log (by positivity) hsge
      rw [show LT / (4 * L) = (4 * L / LT)⁻¹ by rw [inv_div], Real.log_inv] at this
      exact this
    have hG : |G v'| ≤ Real.log (4 * L / LT) + |Cg| := by
      rw [hGv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonpos hsl]
      linarith
    have b1 : |2 * ε * G v'| ≤ 2 * ε * (Real.log (4 * L / LT) + |Cg|) := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    have b2 : |χ (ρ0 / (L / 4)) * (ε * (arrayPot Y -
        (2 * Real.log (rhoAx Y / 4) + 2 * γ)))| ≤ ε * |Co| := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      calc |χ (ρ0 / (L / 4))| * (ε * |arrayPot Y - (2 * Real.log (rhoAx Y / 4) + 2 * γ)|)
          ≤ 1 * (ε * |Co|) := by
            apply mul_le_mul hχa (mul_le_mul_of_nonneg_left (hosc.trans (le_abs_self _)) hε.le)
              (by positivity) zero_le_one
        _ = _ := one_mul _
    refine (abs_add_le _ _).trans ?_
    have := fin (2 * |Cg| + |Co| + (Real.log (4 * L / LT)) * 2) (by
      nlinarith [abs_nonneg Cg, abs_nonneg Co, abs_nonneg (G 0), abs_nonneg Ma, abs_nonneg γ]) hε.le
    nlinarith [this, b1, b2]

theorem fcC_rho_eq (X : E3) : rhoAx X = Real.sqrt (X 0 ^ 2 + X 1 ^ 2) := rfl

theorem fcC_norm_E2 (w : E2) : ‖w‖ = Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

theorem fcC_main {G g : E2 → ℝ} (h : GProps G g) (Cg : ℝ)
    (hg : ∀ x ∈ ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ 0 g x‖ ≤ Cg) :
    ∃ C : ℝ, ∀ (L LT ε : ℝ) (χ : ℝ → ℝ), 0 < LT → 4 * LT ≤ L → 0 < ε →
      ε * L ^ 2 = 5 / (2 * Real.pi) * LT ^ 2 → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) →
      (∀ t, t ≤ 1 → χ t = 1) → (∀ t, 2 ≤ t → χ t = 0) →
      ∀ (z4 z5 : ℝ) (v : E2) (Xv : ℤ × ℤ → E3), v 0 = z4 / 2 → v 1 = z5 / 2 →
        (∀ mn, Xv mn 0 = L * (z4 - 2 * mn.1)) → (∀ mn, Xv mn 1 = L * (z5 - 2 * mn.2)) →
        (∀ mn (j : ℤ), LT / 8 ≤ ‖Xv mn - (2 * (j : ℝ) * LT) • ez‖) →
        |2 * ε * G v + ∑' mn : ℤ × ℤ, χ (rhoAx (Xv mn) / (L / 4)) *
          (ε * (arrayPot ((1 / LT) • Xv mn) -
            (2 * Real.log (rhoAx ((1 / LT) • Xv mn) / 4) + 2 * Real.eulerMascheroniConstant)))| ≤
          C * ε * Real.log (1 / ε) := by
  obtain ⟨M1, hM1⟩ := fcC_G_far h
  obtain ⟨K, hK⟩ := fcC_near h Cg hg
  refine ⟨(2 * |M1| + |K|) / Real.log 2 + 5, ?_⟩
  intro L LT ε χ hLT hL hε hrel hχ hχ1 hχ2 z4 z5 v Xv hv0 hv1 hX0 hX1 hd
  obtain ⟨hl2, hΛ0, hΛ1, hΛ2⟩ := fcC_log L LT ε hLT hL hε hrel
  have hL0 : 0 < L := by linarith
  have hlpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / ε) with hℓ
  set Ktot := 2 * |M1| + |K| with hKt
  have hKt0 : 0 ≤ Ktot := by positivity
  have final : ∀ B : ℝ, B ≤ ε * (Ktot + 5 * ℓ) → B ≤ ((Ktot) / Real.log 2 + 5) * ε * ℓ := by
    intro B hB
    refine hB.trans ?_
    have : Ktot ≤ Ktot / Real.log 2 * ℓ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlpos]
      exact mul_le_mul_of_nonneg_left hl2 hKt0
    nlinarith
  have hrho : ∀ mn, rhoAx (Xv mn) = Real.sqrt ((L * (z4 - 2 * mn.1)) ^ 2 + (L * (z5 - 2 * mn.2)) ^ 2) := by
    intro mn; rw [fcC_rho_eq, hX0, hX1]
  have hzero : ∀ mn, ¬ (rhoAx (Xv mn) < L / 2) → χ (rhoAx (Xv mn) / (L / 4)) *
      (ε * (arrayPot ((1 / LT) • Xv mn) -
        (2 * Real.log (rhoAx ((1 / LT) • Xv mn) / 4) + 2 * Real.eulerMascheroniConstant))) = 0 := by
    intro mn hmn
    rw [not_lt] at hmn
    rw [hχ2 _ (by rw [le_div_iff₀ (by positivity)]; linarith), zero_mul]
  have hq : ∀ mn, rhoAx (Xv mn) < L / 2 ↔ (z4 - 2 * mn.1) ^ 2 + (z5 - 2 * mn.2) ^ 2 < 1 / 4 := by
    intro mn
    rw [hrho, Real.sqrt_lt' (by positivity)]
    constructor
    · intro hh
      have : L ^ 2 * ((z4 - 2 * mn.1) ^ 2 + (z5 - 2 * mn.2) ^ 2) < L ^ 2 * (1 / 4) := by nlinarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    · intro hh
      have : L ^ 2 * ((z4 - 2 * mn.1) ^ 2 + (z5 - 2 * mn.2) ^ 2) < L ^ 2 * (1 / 4) :=
        mul_lt_mul_of_pos_left hh (by positivity)
      nlinarith
  by_cases hex : ∃ mn, rhoAx (Xv mn) < L / 2
  · obtain ⟨mn0, hn0⟩ := hex
    have uniq : ∀ mn, mn ≠ mn0 → ¬ (rhoAx (Xv mn) < L / 2) := by
      intro mn hne hn
      rw [hq] at hn hn0
      obtain ⟨m, n⟩ := mn
      obtain ⟨m0, n0⟩ := mn0
      simp only at hn hn0
      have h1 : |(m : ℝ) - m0| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (z4 - 2 * m + (z4 - 2 * m0)), sq_nonneg (z5 - 2 * n), sq_nonneg (z5 - 2 * n0)]
      have h2 : |(n : ℝ) - n0| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (z5 - 2 * n + (z5 - 2 * n0)), sq_nonneg (z4 - 2 * m), sq_nonneg (z4 - 2 * m0)]
      have h1' : |m - m0| < 1 := by exact_mod_cast h1
      have h2' : |n - n0| < 1 := by exact_mod_cast h2
      rw [abs_lt] at h1' h2'
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [tsum_eq_single mn0 (fun mn hmn => hzero mn (uniq mn hmn))]
    obtain ⟨m0, n0⟩ := mn0
    set v' : E2 := v - lv m0 n0 with hv'
    have hv'0 : v' 0 = (z4 - 2 * m0) / 2 := by simp [hv', lv, hv0]; ring
    have hv'1 : v' 1 = (z5 - 2 * n0) / 2 := by simp [hv', lv, hv1]; ring
    have hGv : G v = G v' := by
      have := h.per_lat v' (lv m0 n0) (lv_mem m0 n0)
      rw [hv', sub_add_cancel] at this
      exact this
    have hρ0 : rhoAx (Xv (m0, n0)) = 2 * L * ‖v'‖ := by
      rw [hrho, fcC_norm_E2, hv'0, hv'1]
      simp only
      have : (L * (z4 - 2 * m0)) ^ 2 + (L * (z5 - 2 * n0)) ^ 2 =
          (2 * L) ^ 2 * (((z4 - 2 * m0) / 2) ^ 2 + ((z5 - 2 * n0) / 2) ^ 2) := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hs : ‖v'‖ < 1 / 4 := by
      have := hn0
      rw [hρ0] at this
      nlinarith
    have hY : rhoAx ((1 / LT) • Xv (m0, n0)) = 2 * L * ‖v'‖ / LT := by
      rw [fcC_rho_smul _ (by positivity), hρ0]; ring
    have hρ0' : rhoAx (Xv (m0, n0)) = LT * rhoAx ((1 / LT) • Xv (m0, n0)) := by
      rw [hY, hρ0]; field_simp
    have hdY : ∀ j : ℤ, 1 / 8 ≤ ‖(1 / LT) • Xv (m0, n0) - (2 * (j : ℝ)) • ez‖ := by
      intro j
      have e : (1 / LT) • Xv (m0, n0) - (2 * (j : ℝ)) • ez =
          (1 / LT) • (Xv (m0, n0) - (2 * (j : ℝ) * LT) • ez) := by
        rw [smul_sub, smul_smul]; congr 2; field_simp
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := hd (m0, n0) j
      rw [one_div_mul_eq_div, le_div_iff₀ hLT]
      linarith
    rw [hGv]
    have := hK L LT ε χ hLT hL hε hrel hχ hχ1 v' ((1 / LT) • Xv (m0, n0)) (rhoAx (Xv (m0, n0))) hs hY hρ0' hdY
    apply final
    refine this.trans ?_
    have : K ≤ Ktot := by rw [hKt]; linarith [abs_nonneg M1, le_abs_self K]
    nlinarith
  · simp only [not_exists, not_lt] at hex
    replace hex : ∀ mn, L / 2 ≤ rhoAx (Xv mn) := hex
    have hz : ∑' mn : ℤ × ℤ, χ (rhoAx (Xv mn) / (L / 4)) *
          (ε * (arrayPot ((1 / LT) • Xv mn) -
            (2 * Real.log (rhoAx ((1 / LT) • Xv mn) / 4) + 2 * Real.eulerMascheroniConstant))) = 0 := by
      rw [tsum_congr (fun mn => hzero mn ((not_lt.2 (hex mn))))]; exact tsum_zero
    rw [hz, add_zero]
    have hGb : |G v| ≤ M1 := by
      apply hM1
      intro m n
      have := (hq (m, n)).not.1 (not_lt.2 (hex (m, n)))
      rw [not_lt] at this
      simp only at this
      rw [hv0, hv1]
      nlinarith
    apply final
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
    have : K ≤ Ktot := by rw [hKt]; linarith [abs_nonneg M1, le_abs_self K]
    nlinarith [le_abs_self M1, abs_nonneg K, abs_nonneg M1]

end EinsteinSmallDiameter.Approx
