import EinsteinSmallDiameter.Approx.AtlasEndRawAux10
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E9

/-!
# AtlasModelsCoreReadingCrudeAuxW4E10: copy of the `GHPtG`-dependent part of `AtlasEndRawAux10` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_thHat_chartW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ a : Fin 4,
      JB 3 (ball (0 : E4) 1) (fun w ↦ thHatG north (x₀ + ghκ P s • ghX3 w) a) C := by
  obtain ⟨Ca, hCa0, hCa⟩ := jb_alphaF_chartW4
  refine ⟨Ca + 1, by positivity, fun P AH north x₀ ψ₀ s hi h a ↦ ?_⟩
  fin_cases a
  · have := (JB.const (n := 3) (ball (0 : E4) 1) (1 : ℝ)).mono le_rfl (show ‖(1 : ℝ)‖ ≤ Ca + 1 by simp; linarith)
    simpa [thHatG] using this
  · simpa [thHatG] using (hCa P AH north x₀ ψ₀ s hi h 0).mono le_rfl (by linarith)
  · simpa [thHatG] using (hCa P AH north x₀ ψ₀ s hi h 1).mono le_rfl (by linarith)
  · simpa [thHatG] using (hCa P AH north x₀ ψ₀ s hi h 2).mono le_rfl (by linarith)


theorem jb_MainabW4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtW4 P AH north x₀ s hi → ∀ (j : Fin 3) (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (MainabG P north x₀ ψ₀ s j a b) C := by
  obtain ⟨Cth, hCth0, hCth⟩ := jb_thHat_chartW4
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chartW4
  refine ⟨Cth + Cth + CV, by positivity, fun P AH north x₀ ψ₀ s hi h j a b ↦ ?_⟩
  have h1 := ((hCth P AH north x₀ ψ₀ s hi h a).smul_const isOpen_ball (if b = j.succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left hCth0 (abs_ite_leG _) : |(if b = j.succ then (1 : ℝ) else 0)| * Cth ≤ Cth)
  have h2 := ((hCth P AH north x₀ ψ₀ s hi h b).smul_const isOpen_ball (if a = j.succ then (1 : ℝ) else 0)).mono le_rfl
    (mul_le_of_le_one_left hCth0 (abs_ite_leG _) : |(if a = j.succ then (1 : ℝ) else 0)| * Cth ≤ Cth)
  have hK : |((if a = (j + 1).succ then (1 : ℝ) else 0) * (if b = (j + 2).succ then 1 else 0) -
      (if b = (j + 1).succ then 1 else 0) * (if a = (j + 2).succ then 1 else 0))| ≤ 1 := by
    split_ifs <;> simp
  have h3 := ((hCV P AH north x₀ ψ₀ s hi h).smul_const isOpen_ball
    ((if a = (j + 1).succ then (1 : ℝ) else 0) * (if b = (j + 2).succ then 1 else 0) -
      (if b = (j + 1).succ then 1 else 0) * (if a = (j + 2).succ then 1 else 0))).mono le_rfl
    (mul_le_of_le_one_left hCV0 hK)
  have h4 := (h1.sub isOpen_ball h2).sub isOpen_ball h3
  refine h4.congr isOpen_ball (fun w hw ↦ ?_)
  simp only [MainabG, smul_eq_mul]
  ring


theorem jb_fderiv_ghFW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {Cg : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w)
      (Cg * ghκ P s * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) := by
  have hκ := (ghκ_posG P h.1).le
  have hFinf : ContDiffOn ℝ ∞ (ghF P north x₀ ψ₀ s) (ball (0 : E4) 1) := fun w hw ↦
    (u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h w (by simpa using (mem_ball_zero_iff.1 hw).le)).contDiffWithinAt
  refine ⟨hFinf.fderiv_of_isOpen isOpen_ball (m := 3) (by norm_cast), fun k hk w hw ↦ ?_⟩
  have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
  rw [norm_iteratedFDeriv_fderiv]
  refine (hCg (k + 1) (by omega) w hw1).trans ?_
  have hr : 0 ≤ ‖x₀‖ ^ (1 / 2 : ℝ) := by positivity
  have hpow : ghκ P s ^ k ≤ (max 1 (ghκ P s)) ^ 3 := by
    calc ghκ P s ^ k ≤ (max 1 (ghκ P s)) ^ k := by gcongr; exact le_max_right _ _
      _ ≤ (max 1 (ghκ P s)) ^ 3 := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  calc Cg * ghκ P s ^ (k + 1) * ‖x₀‖ ^ (1 / 2 : ℝ) = Cg * ghκ P s * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ) := by ring
    _ ≤ Cg * ghκ P s * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ) := by gcongr


/-- `κ⁻¹ (D ghF e_a)_c` has jets `≤ ‖L‖ C_g M √r`. -/
theorem jb_GcaW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {Cg : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg)
    (c a : Fin 4) :
    JB 3 (ball (0 : E4) 1) (GcaG P north x₀ ψ₀ s c a)
      (‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ * Cg *
        (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) := by
  have hκ := ghκ_posG P h.1
  have h1 := jb_fderiv_ghFW4 P AH north x₀ ψ₀ s hi h hCg hC0
  have h2 := (h1.clm isOpen_ball ((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)))).smul_const
    isOpen_ball (ghκ P s)⁻¹
  refine (h2.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ ?_)
  · rw [abs_of_pos (inv_pos.2 hκ)]
    have : (ghκ P s)⁻¹ * (‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ *
        (Cg * ghκ P s * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ))) =
        ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ * Cg *
          (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ) := by
      field_simp
    exact this.le
  · simp [GcaG, ucoordCLM_apply]


end Phi1RR2

end Approx

end EinsteinSmallDiameter
