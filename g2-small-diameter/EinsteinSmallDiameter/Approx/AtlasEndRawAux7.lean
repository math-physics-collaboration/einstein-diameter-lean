import EinsteinSmallDiameter.Approx.AtlasEndRawAux6

/-!
# Phi1RefReadingEnd6: bounded jets of `V(ghF w)` and `α_i(x(w))` on the unit ball
Universal constants (they depend on nothing: `r⁻¹ x(w) ∈ u1KG`, a compact set of directions).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the rescaled position `y(w) = r⁻¹ (x₀ + κ ghX3 w)` as an affine map of `w`. -/
noncomputable def yChartG (P : Params) (x₀ : E3) (s : ℝ) (w : E4) : E3 :=
  (‖x₀‖⁻¹ • x₀) + ((‖x₀‖⁻¹ * ghκ P s) • ghX3) w

theorem yChart_eqG (P : Params) (x₀ : E3) (s : ℝ) (w : E4) :
    yChartG P x₀ s w = ‖x₀‖⁻¹ • (x₀ + ghκ P s • ghX3 w) := by
  unfold yChartG
  simp only [ContinuousLinearMap.smul_apply, smul_add, smul_smul]

theorem yChart_memG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : yChartG P x₀ s w ∈ u1KG north := by
  have hR := AH.two_lt_R₁
  have hr0 : 0 < ‖x₀‖ := by have := h.2.1; linarith
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h w hw.le
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  rw [yChart_eqG]
  set x := x₀ + ghκ P s • ghX3 w with hx
  have hn : ‖‖x₀‖⁻¹ • x‖ = ‖x₀‖⁻¹ * ‖x‖ := by rw [norm_smul, norm_inv, norm_norm]
  have hc : (‖x₀‖⁻¹ • x) 2 = ‖x₀‖⁻¹ * x 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hn, ← div_eq_inv_mul, le_div_iff₀ hr0]; linarith
  · rw [hn, ← div_eq_inv_mul, div_le_iff₀ hr0]; linarith
  · cases north
    · simp only [Bool.false_eq_true, if_false] at r3 ⊢
      rw [hn, hc, ← mul_sub, ← div_eq_inv_mul, le_div_iff₀ hr0]; linarith
    · simp only [if_true] at r3 ⊢
      rw [hn, hc, ← mul_add, ← div_eq_inv_mul, le_div_iff₀ hr0]; linarith

theorem jb_yChartG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) :
    JB 3 (ball (0 : E4) 1) (yChartG P x₀ s) (9 / 8) := by
  have hR := AH.two_lt_R₁
  have hr0 : 0 < ‖x₀‖ := by have := h.2.1; linarith
  have hκ0 := (ghκ_posG P h.1).le
  have hκ : ghκ P s ≤ ‖x₀‖ / 8 := by
    have hg := P.gs_pos
    have := h.2.2.1
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := jb_affine4G (‖x₀‖⁻¹ • x₀) ((‖x₀‖⁻¹ * ghκ P s) • ghX3)
  refine h1.mono le_rfl ?_
  have ha : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm]; field_simp
  have hL : ‖(‖x₀‖⁻¹ * ghκ P s) • ghX3‖ ≤ 1 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ‖x₀‖⁻¹ * ghκ P s * ‖ghX3‖ ≤ ‖x₀‖⁻¹ * ghκ P s * 1 := by
          gcongr; exact u1_ghX3_opNorm_leG
      _ ≤ ‖x₀‖⁻¹ * (‖x₀‖ / 8) := by rw [mul_one]; gcongr
      _ = 1 / 8 := by field_simp
  rw [ha]; linarith

theorem exists_alpha_boundG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (north : Bool) (i : Fin 3), ∀ y ∈ u1KG north, ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (fun y ↦ alphaFG north y i) y‖ ≤ C := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have : ∀ (north : Bool) (i : Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ u1KG north, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun y ↦ alphaFG north y i) y‖ ≤ C := fun north i ↦
    exists_jet_bound (n := 3) (u1V_openG north) ((alphaF_contDiffOnG north i).of_le h3) (u1K_compactG north)
      (u1K_sub_VG north)
  choose C hC0 hC using this
  refine ⟨∑ n : Bool, ∑ i : Fin 3, C n i, Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ hC0 n i,
    fun north i y hy k hk ↦ (hC north i y hy k hk).trans ?_⟩
  have h1 : C north i ≤ ∑ i : Fin 3, C north i :=
    Finset.single_le_sum (f := fun i ↦ C north i) (fun i _ ↦ hC0 north i) (Finset.mem_univ i)
  have h2 : ∑ i : Fin 3, C north i ≤ ∑ n : Bool, ∑ i : Fin 3, C n i :=
    Finset.single_le_sum (f := fun n ↦ ∑ i : Fin 3, C n i) (fun n _ ↦ Finset.sum_nonneg fun i _ ↦ hC0 n i)
      (Finset.mem_univ north)
  linarith

theorem jb_alphaF_chartG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ i : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ alphaFG north (x₀ + ghκ P s • ghX3 w) i) C := by
  obtain ⟨C, hC0, hC⟩ := exists_alpha_boundG
  refine ⟨6 * C * (max (9 / 8 : ℝ) 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h i ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hcomp := JB.comp (n := 3) isOpen_ball (u1V_openG north) (g := fun y ↦ alphaFG north y i)
    (f := yChartG P x₀ s) (d := 9 / 8) (C := C) ((alphaF_contDiffOnG north i).of_le h3)
    (jb_yChartG P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ u1K_sub_VG north (yChart_memG P AH north x₀ ψ₀ s hi h (by simpa using hw)))
    hC0 (fun w hw k hk ↦ hC north i _ (yChart_memG P AH north x₀ ψ₀ s hi h (by simpa using hw)) k hk)
  have hs := hcomp.smul_const isOpen_ball ‖x₀‖⁻¹
  have hle : |‖x₀‖⁻¹| * ((3 : ℕ).factorial * C * (max (9 / 8 : ℝ) 1) ^ 3) ≤ 6 * C * (max (9 / 8 : ℝ) 1) ^ 3 := by
    rw [abs_of_pos (inv_pos.2 hr0)]
    have : ‖x₀‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have h0 : 0 ≤ (3 : ℕ).factorial * C * (max (9 / 8 : ℝ) 1) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    simp [Nat.factorial] at this ⊢
    nlinarith
  refine (hs.mono le_rfl hle).congr isOpen_ball (fun w hw ↦ ?_)
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hyV := u1K_sub_VG north (yChart_memG P AH north x₀ ψ₀ s hi h hw1)
  have := alphaF_smulG north ‖x₀‖ hr0 hyV i
  rw [yChart_eqG, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul] at this
  rw [yChart_eqG] at *
  simp only [smul_eq_mul]
  rw [this]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
