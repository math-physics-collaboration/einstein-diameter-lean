import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd16

/-!
# Phi1RefReadingEnd17: bounded jets of the model parts `Tmain`, `Xmain` (bound `C|x₀|`)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_mul' {f g : E4 → ℝ} {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hf : JB 3 (ball (0 : E4) 1) f c₁) (hg : JB 3 (ball (0 : E4) 1) g c₂) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ f w * g w) (‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ 3 * c₁ * c₂) :=
  (JB.bilin isOpen_ball h₁ h₂ (ContinuousLinearMap.mul ℝ ℝ) hf hg).congr isOpen_ball
    (fun w _ ↦ by simp [ContinuousLinearMap.mul_apply'])

theorem jb_xcoord (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (m : Fin 3) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ (x₀ + ghκ P s • ghX3 w) m) (2 * ‖x₀‖) := by
  have hκ := ghκ_le P AH north x₀ s hi h
  have hκ0 := (ghκ_pos P h.1).le
  have h1 := (jb_affine4 x₀ (ghκ P s • ghX3)).clm isOpen_ball (EuclideanSpace.proj m : E3 →L[ℝ] ℝ)
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ ?_)
  · have hp : ‖(EuclideanSpace.proj m : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using u1_abs_le v m
    have hL : ‖ghκ P s • ghX3‖ ≤ ‖x₀‖ / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hκ0]
      calc ghκ P s * ‖ghX3‖ ≤ ghκ P s * 1 := by gcongr; exact u1_ghX3_opNorm_le
        _ ≤ ‖x₀‖ / 8 := by linarith
    have h0 : 0 ≤ ‖x₀‖ + ‖ghκ P s • ghX3‖ := by positivity
    calc ‖(EuclideanSpace.proj m : E3 →L[ℝ] ℝ)‖ * (‖x₀‖ + ‖ghκ P s • ghX3‖) ≤ 1 * (‖x₀‖ + ‖ghκ P s • ghX3‖) :=
          mul_le_mul_of_nonneg_right hp h0
      _ ≤ 2 * ‖x₀‖ := by linarith [norm_nonneg x₀]
  · simp

theorem jb_invNorm_chart : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
      JB 3 (ball (0 : E4) 1) (fun w ↦ ‖x₀ + ghκ P s • ghX3 w‖⁻¹) C := by
  obtain ⟨C, hC0, hC⟩ := exists_normInv_bound
  refine ⟨6 * C * (max (9 / 8 : ℝ) 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hsm : ContDiffOn ℝ 3 (fun y : E3 ↦ ‖y‖⁻¹) (u1V north) := fun y hy ↦ by
    have hne : y ≠ 0 := by
      intro h0; have := u1V_pos north hy; rw [h0, norm_zero] at this; exact lt_irrefl _ this
    have hn : ContDiffAt ℝ 3 (fun y : E3 ↦ ‖y‖) y := contDiffAt_norm ℝ hne
    exact (hn.inv (norm_ne_zero_iff.2 hne)).contDiffWithinAt
  have hcomp := JB.comp (n := 3) isOpen_ball (u1V_open north) (g := fun y : E3 ↦ ‖y‖⁻¹)
    (f := yChart P x₀ s) (d := 9 / 8) (C := C) hsm (jb_yChart P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ u1K_sub_V north (yChart_mem P AH north x₀ ψ₀ s hi h (by simpa using hw)))
    hC0 (fun w hw k hk ↦ hC north _ (yChart_mem P AH north x₀ ψ₀ s hi h (by simpa using hw)) k hk)
  have hs := hcomp.smul_const isOpen_ball ‖x₀‖⁻¹
  refine (hs.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · rw [abs_of_pos (inv_pos.2 hr0)]
    have : ‖x₀‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have h0 : 0 ≤ (Nat.factorial 3 : ℝ) * C * (max (9 / 8 : ℝ) 1) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    simp [Nat.factorial] at this ⊢
    nlinarith
  · have hw1 : ‖w‖ < 1 := by simpa using hw
    have hyp : 0 < ‖yChart P x₀ s w‖ := u1V_pos north (u1K_sub_V north (yChart_mem P AH north x₀ ψ₀ s hi h hw1))
    have hn : ‖x₀ + ghκ P s • ghX3 w‖ = ‖x₀‖ * ‖yChart P x₀ s w‖ := by
      rw [yChart_eq, norm_smul, norm_inv, norm_norm]; field_simp
    simp only [smul_eq_mul]
    rw [hn]
    field_simp

theorem jb_rotc (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (m k : Fin 3) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ rotc m k (fun j ↦ (x₀ + ghκ P s • ghX3 w) j)) (2 * ‖x₀‖) := by
  have hr0 : 0 ≤ 2 * ‖x₀‖ := by positivity
  have hx := jb_xcoord P AH north x₀ s hi h
  have hz : JB 3 (ball (0 : E4) 1) (fun _ : E4 ↦ (0 : ℝ)) (2 * ‖x₀‖) := by
    simpa using (JB.const (n := 3) (ball (0 : E4) 1) (0 : ℝ)).mono le_rfl (by simpa using hr0)
  have hn : ∀ l, JB 3 (ball (0 : E4) 1) (fun w ↦ -((x₀ + ghκ P s • ghX3 w) l)) (2 * ‖x₀‖) := fun l ↦ by
    have := (hx l).smul_const isOpen_ball (-1)
    refine (this.mono le_rfl (by simp)).congr isOpen_ball (fun w _ ↦ by simp)
  fin_cases m <;> fin_cases k <;> first
    | exact hz
    | exact hx 0
    | exact hx 1
    | exact hx 2
    | exact hn 0
    | exact hn 1
    | exact hn 2

theorem jb_Vinv_chart : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
      JB 3 (ball (0 : E4) 1) (fun w ↦ (Vfun (ghF P north x₀ ψ₀ s w))⁻¹) C := by
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chart
  have hinv : ContDiffOn ℝ 3 (fun v : ℝ ↦ v⁻¹) {v : ℝ | 1 / 3 < v} :=
    (contDiffOn_inv ℝ).mono (fun v hv ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : 1 / 3 < v := hv
      linarith)
  obtain ⟨Ci, hCi0, hCi⟩ := exists_jet_bound (n := 3) (isOpen_lt continuous_const continuous_id) hinv
    (isCompact_Icc (a := (2 / 5 : ℝ)) (b := 1)) (fun v hv ↦ by
      show 1 / 3 < v
      linarith [hv.1])
  refine ⟨(Nat.factorial 3 : ℝ) * Ci * (max CV 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hmem : ∀ w ∈ ball (0 : E4) 1, Vfun (ghF P north x₀ ψ₀ s w) ∈ Set.Icc (2 / 5 : ℝ) 1 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have ht := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw1.le).1
    have := Vfun_bounds (ghF P north x₀ ψ₀ s w) (by linarith)
    exact ⟨this.1, this.2⟩
  exact JB.comp (n := 3) isOpen_ball (isOpen_lt continuous_const continuous_id) (g := fun v : ℝ ↦ v⁻¹)
    (f := fun w ↦ Vfun (ghF P north x₀ ψ₀ s w)) (d := CV) (C := Ci) hinv (hCV P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ by
      have := (hmem w hw).1
      show (1 : ℝ) / 3 < Vfun (ghF P north x₀ ψ₀ s w)
      linarith) hCi0 (fun w hw k hk ↦ hCi _ (hmem w hw) k hk)

theorem jb_Tmain : ∃ CT : ℝ, 0 ≤ CT ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (k m : Fin 3) (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Tmain P north x₀ ψ₀ s k m a) (CT * ‖x₀‖) := by
  obtain ⟨CI, hCI0, hCI⟩ := jb_invNorm_chart
  obtain ⟨Cth, hCth0, hCth⟩ := jb_thHat_chart
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chart
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  refine ⟨BM * 2 ^ 3 * 4 * CI + BM * 2 ^ 3 * Cth * 2 + BM * 2 ^ 3 * CV * 4, by positivity,
    fun P AH north x₀ ψ₀ s hi h k m a ↦ ?_⟩
  have hr0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  have hx := jb_xcoord P AH north x₀ s hi h m
  have hrot := jb_rotc P AH north x₀ s hi h
  have hδ : ∀ (b : Fin 4) (n : Fin 3), |(if b = n.succ then (1 : ℝ) else 0)| ≤ 1 := fun b n ↦ abs_ite_le _
  -- T1 = (2 x_m |x|⁻¹) δ
  have hA1 : JB 3 (ball (0 : E4) 1) (fun w ↦ 2 * (x₀ + ghκ P s • ghX3 w) m) (4 * ‖x₀‖) :=
    ((hx).smul_const isOpen_ball 2).mono le_rfl (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      |>.congr isOpen_ball (fun w _ ↦ by simp)
  have hA2 := jb_mul' (by positivity) hCI0 hA1 (hCI P AH north x₀ ψ₀ s hi h)
  have hT1 := (hA2.smul_const isOpen_ball (if a = k.succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a k))
  -- B1 = θ̂_a rotc
  have hB1 := jb_mul' hCth0 (by positivity) (hCth P AH north x₀ ψ₀ s hi h a) (hrot m k)
  -- V (rotc δ − δ rotc)
  have hC1 := ((hrot m (k + 1)).smul_const isOpen_ball (if a = (k + 2).succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a (k + 2)))
  have hC2 := ((hrot m (k + 2)).smul_const isOpen_ball (if a = (k + 1).succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a (k + 1)))
  have hC3 := hC1.sub isOpen_ball hC2
  have hV3 := jb_mul' hCV0 (by positivity) (hCV P AH north x₀ ψ₀ s hi h) hC3
  have hall := (hT1.sub isOpen_ball hB1).sub isOpen_ball hV3
  refine (hall.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · apply le_of_eq; ring
  · simp only [Tmain, smul_eq_mul]
    ring

theorem jb_Xmain : ∃ CX : ℝ, 0 ≤ CX ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Xmain P north x₀ ψ₀ s a) (CX * ‖x₀‖) := by
  obtain ⟨CI, hCI0, hCI⟩ := jb_invNorm_chart
  obtain ⟨Cth, hCth0, hCth⟩ := jb_thHat_chart
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chart
  obtain ⟨CVi, hCVi0, hCVi⟩ := jb_Vinv_chart
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  refine ⟨BM * 2 ^ 3 * CV * 6 + BM * 2 ^ 3 * CVi * (BM * 2 ^ 3 * (BM * 2 ^ 3 * 4 * CI) * Cth), by positivity,
    fun P AH north x₀ ψ₀ s hi h a ↦ ?_⟩
  have hr0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  have hx := jb_xcoord P AH north x₀ s hi h 0
  have hrot := jb_rotc P AH north x₀ s hi h 0
  have hδ : ∀ (b : Fin 4) (n : Fin 3), |(if b = n.succ then (1 : ℝ) else 0)| ≤ 1 := fun b n ↦ abs_ite_le _
  have hc0 := ((hrot 0).smul_const isOpen_ball (if a = (0 : Fin 3).succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a 0))
  have hc1 := ((hrot 1).smul_const isOpen_ball (if a = (1 : Fin 3).succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a 1))
  have hc2 := ((hrot 2).smul_const isOpen_ball (if a = (2 : Fin 3).succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left (by positivity) (hδ a 2))
  have hs3 := (hc0.add isOpen_ball hc1).add isOpen_ball hc2
  have hVs := jb_mul' hCV0 (by positivity) (hCV P AH north x₀ ψ₀ s hi h) hs3
  have hA1 : JB 3 (ball (0 : E4) 1) (fun w ↦ 2 * (x₀ + ghκ P s • ghX3 w) 0) (4 * ‖x₀‖) :=
    ((hx).smul_const isOpen_ball 2).mono le_rfl (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      |>.congr isOpen_ball (fun w _ ↦ by simp)
  have hA2 := jb_mul' (by positivity) hCI0 hA1 (hCI P AH north x₀ ψ₀ s hi h)
  have hA3 := jb_mul' (by positivity) hCth0 hA2 (hCth P AH north x₀ ψ₀ s hi h a)
  have hVi := jb_mul' hCVi0 (by positivity) (hCVi P AH north x₀ ψ₀ s hi h) hA3
  have hall := hVs.add isOpen_ball hVi
  refine (hall.mono le_rfl ?_).congr isOpen_ball (fun w hw ↦ ?_)
  · apply le_of_eq; ring
  · simp only [Xmain, smul_eq_mul]
    ring

end Phi1RR2
end Approx
end EinsteinSmallDiameter
