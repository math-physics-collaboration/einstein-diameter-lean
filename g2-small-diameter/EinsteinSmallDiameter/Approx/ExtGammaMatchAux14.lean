import EinsteinSmallDiameter.Approx.ExtGammaMatchAux13

/-!
# `ExtGammaMatchAux14`: jets of the hat coefficients, and the reading of `β_Ψ`
(`endBetaPsi_readU`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem one_le_norm_x0 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) : 1 ≤ ‖x₀‖ := by
  have := h.2.1; have := AH.two_lt_R₁; linarith

theorem jb_thHat_w : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ a : Fin 4,
      JB 3 (ball (0 : E4) 1) (fun w ↦ thHat north (xw P x₀ s w) a) C := by
  obtain ⟨C, hC0, hC⟩ := jb_thHat_chart
  exact ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h a ↦ hC P AH north x₀ ψ₀ s hi h a⟩

theorem jb_dxh (i : Fin 3) (a : Fin 4) : JB 3 (ball (0 : E4) 1) (fun _ ↦ dxh i a) 1 := by
  have := JB.const (n := 3) (ball (0 : E4) 1) (dxh i a)
  refine this.mono le_rfl ?_
  unfold dxh; split_ifs <;> simp

theorem jb_xiHat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (k : Fin 3) (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ xiHat P north x₀ s k w a) (C * ‖x₀‖) := by
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vx
  obtain ⟨CR, hCR0, hCR⟩ := jb_Rx
  obtain ⟨Ck, hCk0, hCk⟩ := jb_kapx
  obtain ⟨Ct, hCt0, hCt⟩ := jb_thHat_w
  refine ⟨8 * CV * (3 * CR) + 8 * Ck * Ct, by positivity, fun P AH north x₀ ψ₀ s hi h k a ↦ ?_⟩
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hx0 : 0 ≤ ‖x₀‖ := by linarith
  have hsum : JB 3 (ball (0 : E4) 1) (fun w ↦ ∑ i, Rx P x₀ s k i w * dxh i a) (3 * CR * ‖x₀‖) := by
    have h1 := JB.sum (n := 3) isOpen_ball (Finset.univ : Finset (Fin 3))
      (f := fun i w ↦ Rx P x₀ s k i w * dxh i a) (c := fun i ↦ |dxh i a| * (CR * ‖x₀‖))
      (fun i _ ↦ by
        have := (hCR P AH north x₀ ψ₀ s hi h k i).smul_const isOpen_ball (dxh i a)
        simpa [mul_comm] using this)
    refine h1.mono le_rfl ?_
    have hCx : 0 ≤ CR * ‖x₀‖ := by positivity
    have : ∀ i : Fin 3, |dxh i a| * (CR * ‖x₀‖) ≤ CR * ‖x₀‖ := fun i ↦
      mul_le_of_le_one_left hCx (by unfold dxh; split_ifs <;> simp)
    calc ∑ i : Fin 3, |dxh i a| * (CR * ‖x₀‖) ≤ ∑ _i : Fin 3, CR * ‖x₀‖ :=
          Finset.sum_le_sum fun i _ ↦ this i
      _ = 3 * CR * ‖x₀‖ := by simp; ring
  have h1 := jb_mul3 isOpen_ball hCV0 (by positivity) (hCV P AH north x₀ ψ₀ s hi h) hsum
  have h2 := jb_mul3 isOpen_ball hCk0 hCt0 (hCk P AH north x₀ ψ₀ s hi h k) (hCt P AH north x₀ ψ₀ s hi h a)
  have h3 := h1.add isOpen_ball h2
  refine h3.mono le_rfl ?_
  have : 8 * Ck * Ct ≤ 8 * Ck * Ct * ‖x₀‖ := le_mul_of_one_le_right (by positivity) hx1
  nlinarith

theorem jb_iwHat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ (a b : Fin 3) (c : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ iwHat P north x₀ s a b w c) (C * ‖x₀‖) := by
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vx
  obtain ⟨CR, hCR0, hCR⟩ := jb_Rx
  obtain ⟨Cτ, hCτ0, hCτ⟩ := jb_taux
  obtain ⟨Ct, hCt0, hCt⟩ := jb_thHat_w
  refine ⟨Cτ + 8 * CR * Ct + 8 * CV * (CR + CR), by positivity, fun P AH north x₀ ψ₀ s hi h a b c ↦ ?_⟩
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hx0 : 0 ≤ ‖x₀‖ := by linarith
  have hd : ∀ i : Fin 3, JB 3 (ball (0 : E4) 1) (fun _ ↦ dxh i c) 1 := fun i ↦ jb_dxh i c
  have t1 := (hCτ P AH north x₀ ψ₀ s hi h a).smul_const isOpen_ball (dxh b c)
  have t1' : JB 3 (ball (0 : E4) 1) (fun w ↦ taux P x₀ s a w * dxh b c) (Cτ * ‖x₀‖) := by
    refine (t1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [mul_comm])
    have : |dxh b c| ≤ 1 := by unfold dxh; split_ifs <;> simp
    have h2 : |dxh b c| * Cτ ≤ Cτ := mul_le_of_le_one_left hCτ0 this
    have h3 : Cτ ≤ Cτ * ‖x₀‖ := le_mul_of_one_le_right hCτ0 hx1
    linarith
  have t2 := jb_mul3 isOpen_ball (by positivity) hCt0 (hCR P AH north x₀ ψ₀ s hi h a b) (hCt P AH north x₀ ψ₀ s hi h c)
  have t3a := (hCR P AH north x₀ ψ₀ s hi h a (b + 1)).smul_const isOpen_ball (dxh (b + 2) c)
  have t3b := (hCR P AH north x₀ ψ₀ s hi h a (b + 2)).smul_const isOpen_ball (dxh (b + 1) c)
  have hdd : ∀ i : Fin 3, |dxh i c| ≤ 1 := fun i ↦ by unfold dxh; split_ifs <;> simp
  have t3a' : JB 3 (ball (0 : E4) 1) (fun w ↦ Rx P x₀ s a (b + 1) w * dxh (b + 2) c) (CR * ‖x₀‖) := by
    refine (t3a.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [mul_comm])
    exact mul_le_of_le_one_left (by positivity) (hdd _)
  have t3b' : JB 3 (ball (0 : E4) 1) (fun w ↦ Rx P x₀ s a (b + 2) w * dxh (b + 1) c) (CR * ‖x₀‖) := by
    refine (t3b.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp [mul_comm])
    exact mul_le_of_le_one_left (by positivity) (hdd _)
  have t3 := jb_mul3 isOpen_ball hCV0 (by positivity) (hCV P AH north x₀ ψ₀ s hi h) (t3a'.sub isOpen_ball t3b')
  have tot := (t1'.sub isOpen_ball t2).sub isOpen_ball t3
  exact (tot.mono le_rfl (le_of_eq (by ring))).congr isOpen_ball (fun w _ ↦ rfl)

end EGM9
end Approx
end EinsteinSmallDiameter
