import EinsteinSmallDiameter.Approx.ExtGammaMatchAux21

/-!
# `ExtGammaMatchAux22`: `endGammaA_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- `X_a = g_s Xt(x(w))_a`. -/
noncomputable def Xa (P : Params) (x₀ : E3) (s : ℝ) (w : E4) (a : Fin 3) : ℝ :=
  P.gs * (![xw P x₀ s w 1, -(xw P x₀ s w 2), xw P x₀ s w 0] a)

noncomputable def zetaw (P : Params) (x₀ : E3) (s : ℝ) (w : E4) : Fin 3 → ℝ :=
  ![-(Xa P x₀ s w 0 * Xa P x₀ s w 1), 4 * (Xa P x₀ s w 1 * Xa P x₀ s w 2), 4 * (Xa P x₀ s w 0 * Xa P x₀ s w 2)]

theorem endX_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 3) :
    endX P (ghF P north x₀ ψ₀ s w) a = Xa P x₀ s w a := by
  unfold endX Xa Xt
  fin_cases a <;> simp [xh_ghF P AH north x₀ ψ₀ s hi h hw]

theorem zeta_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (i : Fin 3) :
    zeta P (ghF P north x₀ ψ₀ s w) i = zetaw P x₀ s w i := by
  unfold zeta zetaw
  simp only [endX_ghF P AH north x₀ ψ₀ s hi h hw]

theorem jb_Xa : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ a : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ Xa P x₀ s w a) (C * (P.gs * ‖x₀‖)) := by
  obtain ⟨C, hC0, hC⟩ := jb_xw
  refine ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h a ↦ ?_⟩
  have hg := P.gs_pos
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have e : |P.gs| * (C * ‖x₀‖) = C * (P.gs * ‖x₀‖) := by rw [abs_of_pos hg]; ring
  have e' : |-P.gs| * (C * ‖x₀‖) = C * (P.gs * ‖x₀‖) := by rw [abs_neg, abs_of_pos hg]; ring
  fin_cases a
  · have := (hC P AH north x₀ ψ₀ s hi h 1).smul_const isOpen_ball P.gs
    rw [e] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])
  · have := (hC P AH north x₀ ψ₀ s hi h 2).smul_const isOpen_ball (-P.gs)
    rw [e'] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])
  · have := (hC P AH north x₀ ψ₀ s hi h 0).smul_const isOpen_ball P.gs
    rw [e] at this
    exact this.congr isOpen_ball (fun w _ ↦ by simp [Xa])

theorem jb_zetaw : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ i : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ zetaw P x₀ s w i) (C * (P.gs * ‖x₀‖) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := jb_Xa
  refine ⟨4 * (8 * C * C), by positivity, fun P AH north x₀ ψ₀ s hi h i ↦ ?_⟩
  have hg := P.gs_pos
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hr : 0 ≤ P.gs * ‖x₀‖ := by positivity
  have M : ∀ a b : Fin 3, JB 3 (ball (0 : E4) 1) (fun w ↦ Xa P x₀ s w a * Xa P x₀ s w b)
      (8 * (C * (P.gs * ‖x₀‖)) * (C * (P.gs * ‖x₀‖))) := fun a b ↦
    jb_mul3 isOpen_ball (by positivity) (by positivity) (hC P AH north x₀ ψ₀ s hi h a) (hC P AH north x₀ ψ₀ s hi h b)
  have e : 8 * (C * (P.gs * ‖x₀‖)) * (C * (P.gs * ‖x₀‖)) = 8 * C * C * (P.gs * ‖x₀‖) ^ 2 := by ring
  fin_cases i
  · have := (M 0 1).smul_const isOpen_ball (-1 : ℝ)
    rw [e] at this
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [zetaw])
    rw [abs_neg, abs_one]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC0 hC0) (sq_nonneg (P.gs * ‖x₀‖))) (by norm_num : (0:ℝ) ≤ 8)]
  · have := (M 1 2).smul_const isOpen_ball (4 : ℝ)
    rw [e] at this
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [zetaw])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; exact le_of_eq (by ring)
  · have := (M 0 2).smul_const isOpen_ball (4 : ℝ)
    rw [e] at this
    refine (this.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [zetaw])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; exact le_of_eq (by ring)

end EGM9
end Approx
end EinsteinSmallDiameter
