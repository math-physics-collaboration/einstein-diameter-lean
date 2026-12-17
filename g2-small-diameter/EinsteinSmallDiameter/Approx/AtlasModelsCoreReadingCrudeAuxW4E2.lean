import EinsteinSmallDiameter.Approx.AtlasEndRawAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E1

/-!
# AtlasModelsCoreReadingCrudeAuxW4E2: copy of the `GHPtG`-dependent part of `AtlasEndRawAux2` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold

open Set

namespace EinsteinSmallDiameter

namespace Approx

open Construction Existence Nil AHEndModel

open Models

theorem ghF_iteratedFDeriv_leW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ C * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := u1_GscaledG
  refine ⟨16 * C, by positivity, ?_⟩
  intro P AH north x₀ ψ₀ s hi h k hk w hw
  have hR := AH.two_lt_R₁
  have hr : 1 ≤ ‖x₀‖ := by have := h.2.1.1; linarith
  have hκ0 : 0 ≤ ghκ P s := by have := P.gs_pos; have := h.1; unfold ghκ; positivity
  have hd := u1_ball_ptW4 P AH north x₀ ψ₀ s hi h w hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0] at hd
  rw [u1_ghF_eq_ghFgG]
  have := hC north x₀ (by linarith) h.2.2.2.2 ψ₀ (ghκ P s) (ghκ P s) hκ0 hκ0 w hd k hk
  refine this.trans ?_
  have hs := u1_sum_boundG (ghκ P s) ‖x₀‖ hκ0 hr k
  rw [← Real.sqrt_eq_rpow]
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hsq := Real.sqrt_nonneg ‖x₀‖
  calc C * Real.sqrt ‖x₀‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (ghκ P s / 4) ^ i * (ghκ P s / ‖x₀‖) ^ (k - i)
      ≤ C * Real.sqrt ‖x₀‖ * (2 ^ k * ghκ P s ^ k) := by gcongr
    _ ≤ C * Real.sqrt ‖x₀‖ * (16 * ghκ P s ^ k) := by gcongr
    _ = 16 * C * ghκ P s ^ k * Real.sqrt ‖x₀‖ := by ring




theorem ghF_iteratedFDeriv_apply_leW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool)
    (x₀ : E3) (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 → ∀ v : Fin k → E4,
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w v‖ ≤
        C * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ) * ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := u1_GscaledG
  refine ⟨16 * C, by positivity, ?_⟩
  intro P AH north x₀ ψ₀ s hi h k hk w hw v
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1.1; linarith
  set r := ‖x₀‖ with hrdef
  have hr : 0 < r := by linarith
  have hκ0' : 0 ≤ ghκ P s := by have := P.gs_pos; have := h.1; unfold ghκ; positivity
  set κ := ghκ P s with hκdef
  have hκ0 : 0 ≤ κ := hκ0'
  have hd := u1_ball_ptW4 P AH north x₀ ψ₀ s hi h w hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0] at hd
  set T := u1TG r with hT
  set Ti := u1TG r⁻¹ with hTi
  have hTTi : ∀ u, T (Ti u) = u := fun u => by
    rw [hT, hTi, u1T_compG, mul_inv_cancel₀ hr.ne', u1T_oneG]
  set u := Ti w with hu
  set Ft := ghFgG north x₀ ψ₀ κ (κ * r) with hFt
  have hcomp : Ft = ghF P north x₀ ψ₀ s ∘ T := by
    funext u'
    simp only [hFt, Function.comp, ghF, ghFgG, ghZ, hT, u1T_apply0G, u1T_ghX3G, smul_smul]
    rfl
  -- region
  set W : Set E4 := {w' | x₀ + κ • ghX3 w' ∈ u1VG north} with hW
  have hWo : IsOpen W := (u1V_openG north).preimage (continuous_const.add (ghX3.continuous.const_smul κ))
  have hwW : w ∈ W := u1_hcW4 P AH north x₀ s hi h w hw
  have hsm : ContDiffOn ℝ ∞ (ghF P north x₀ ψ₀ s) W := fun w' hw' =>
    (u1_contDiffAt_ghFgG north x₀ ψ₀ κ κ w' hw').contDiffWithinAt
  have hTW : T ⁻¹' W = {u' | x₀ + (κ * r) • ghX3 u' ∈ u1VG north} := by
    ext u'; simp only [hW, mem_preimage, mem_setOf_eq, hT, u1T_ghX3G, smul_smul]
  have hTWo : IsOpen (T ⁻¹' W) := hWo.preimage T.continuous
  have huW : T u ∈ W := by rw [hu, hTTi]; exact hwW
  have hc := T.iteratedFDerivWithin_comp_right (f := ghF P north x₀ ψ₀ s) (s := W) (n := ∞) hsm
    hWo.uniqueDiffOn hTWo.uniqueDiffOn (x := u) huW (i := k) (u1_nat_le_inftyG k)
  rw [iteratedFDerivWithin_of_isOpen k hTWo (show u ∈ T ⁻¹' W from huW), ← hcomp,
    iteratedFDerivWithin_of_isOpen k hWo huW, hu, hTTi] at hc
  -- evaluate
  have hev : iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w v = iteratedFDeriv ℝ k Ft u (fun i => Ti (v i)) := by
    rw [hc]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hTTi]
  rw [hev]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  -- bound on ‖D^k Ft u‖
  have hgu : ‖ghX3 u‖ = r⁻¹ * ‖ghX3 w‖ := by
    rw [hu, hTi, u1T_ghX3G, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hcond : κ * r * ‖ghX3 u‖ ≤ r / 8 := by
    rw [hgu]
    have : κ * r * (r⁻¹ * ‖ghX3 w‖) = κ * ‖ghX3 w‖ := by field_simp
    rw [this]; exact hd
  have hG := hC north x₀ hr h.2.2.2.2 ψ₀ κ (κ * r) hκ0 (by positivity) u hcond k hk
  rw [mul_div_cancel_right₀ _ hr.ne'] at hG
  have hs := u1_sum_boundG κ 1 hκ0 le_rfl k
  simp only [div_one] at hs
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hsq := Real.sqrt_nonneg r
  have hD : ‖iteratedFDeriv ℝ k Ft u‖ ≤ 16 * C * κ ^ k * Real.sqrt r := by
    refine hG.trans ?_
    calc C * Real.sqrt r * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (κ / 4) ^ i * κ ^ (k - i)
        ≤ C * Real.sqrt r * (2 ^ k * κ ^ k) := by gcongr
      _ ≤ C * Real.sqrt r * (16 * κ ^ k) := by gcongr
      _ = 16 * C * κ ^ k * Real.sqrt r := by ring
  have hprod : ∏ i, ‖Ti (v i)‖ ≤ ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / r) := by
    gcongr with i _
    refine (u1T_norm_leG _ _).trans ?_
    rw [abs_of_nonneg (inv_nonneg.2 hr.le), div_eq_inv_mul]
  rw [← Real.sqrt_eq_rpow]
  calc ‖iteratedFDeriv ℝ k Ft u‖ * ∏ i, ‖Ti (v i)‖
      ≤ (16 * C * κ ^ k * Real.sqrt r) * ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / r) := by
        apply mul_le_mul hD hprod (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by positivity)
    _ = _ := by ring



end Approx

end EinsteinSmallDiameter
