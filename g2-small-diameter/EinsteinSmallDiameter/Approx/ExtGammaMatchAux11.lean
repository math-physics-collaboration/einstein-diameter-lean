import EinsteinSmallDiameter.Approx.ExtGammaMatchAux10

/-!
# `ExtGammaMatchAux11`: jet bounds of the scalar atoms (`xw`, `V`, `τ`, `κ`, `R`, `α`)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- product of two jets (`n = 3`), constant `8 c₁ c₂`. -/
theorem jb_mul3 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : Set D} (hs : IsOpen s)
    {f g : D → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hf : JB 3 s f c₁) (hg : JB 3 s g c₂) :
    JB 3 s (fun x ↦ f x * g x) (8 * c₁ * c₂) := by
  have h := JB.bilin hs hc₁ hc₂ (ContinuousLinearMap.mul ℝ ℝ) hf hg
  refine (h.mono le_rfl ?_).congr hs (fun x _ ↦ by simp)
  have h1 : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h2 : 0 ≤ (2 : ℝ) ^ 3 * c₁ * c₂ := by positivity
  calc ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * 2 ^ 3 * c₁ * c₂
      = ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (2 ^ 3 * c₁ * c₂) := by ring
    _ ≤ 1 * (2 ^ 3 * c₁ * c₂) := mul_le_mul_of_nonneg_right h1 h2
    _ = 8 * c₁ * c₂ := by ring

theorem jb_xw : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ m : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ xw P x₀ s w m) (C * ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := jb_ycoord
  refine ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h m ↦ ?_⟩
  have h1 := (hC P AH north x₀ ψ₀ s hi h m).smul_const isOpen_ball ‖x₀‖
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ ?_)
  · rw [abs_of_nonneg (norm_nonneg _)]; linarith
  · rw [xw_eq_y P AH north x₀ s hi h w]; simp

theorem jb_Vx : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → JB 3 (ball (0 : E4) 1) (fun w ↦ Vx P x₀ s w) C := by
  obtain ⟨C, hC0, hC⟩ := jb_Vfun_chart
  refine ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  refine (hC P AH north x₀ ψ₀ s hi h).congr isOpen_ball (fun w hw ↦ ?_)
  have hw1 : ‖w‖ < 1 := by simpa using hw
  unfold Vx Vfun
  rw [sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw1]

theorem jb_alx : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ i : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ alx P north x₀ s i w) C := by
  obtain ⟨C, hC0, hC⟩ := jb_alphaF_chart
  exact ⟨C, hC0, fun P AH north x₀ ψ₀ s hi h i ↦ hC P AH north x₀ ψ₀ s hi h i⟩

theorem jb_taux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ k : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ taux P x₀ s k w) C := by
  obtain ⟨CN, hCN0, hCN⟩ := jb_Ninv
  obtain ⟨Cy, hCy0, hCy⟩ := jb_ycoord
  refine ⟨2 * (8 * Cy * CN), by positivity, fun P AH north x₀ ψ₀ s hi h k ↦ ?_⟩
  have h1 := jb_mul3 isOpen_ball hCy0 hCN0 (hCy P AH north x₀ ψ₀ s hi h k) (hCN P AH north x₀ ψ₀ s hi h)
  have h2 := h1.smul_const isOpen_ball (2 : ℝ)
  refine (h2.mono le_rfl (by norm_num)).congr isOpen_ball (fun w _ ↦ ?_)
  have hR := AH.two_lt_R₁
  have hr0 : 0 < ‖x₀‖ := by have := h.2.1; linarith
  unfold taux
  rw [xw_eq_y P AH north x₀ s hi h w]
  simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr0.le]
  have hy : 0 < ‖yChart P x₀ s w‖ ∨ ‖yChart P x₀ s w‖ = 0 := by
    rcases (norm_nonneg (yChart P x₀ s w)).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'.symm
  rcases hy with hy | hy
  · field_simp
  · simp [hy]

theorem jb_Vinv : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → JB 3 (ball (0 : E4) 1) (fun w ↦ (Vx P x₀ s w)⁻¹) C := by
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vx
  have hsm : ContDiffOn ℝ 3 (fun t : ℝ ↦ t⁻¹) (Set.Ioi (1 / 4 : ℝ)) :=
    (contDiffOn_inv ℝ (n := 3)).mono (fun t ht ↦ by
      have : (1 / 4 : ℝ) < t := ht
      exact ne_of_gt (by linarith))
  obtain ⟨C1, hC10, hC1⟩ := exists_jet_bound (U := ℝ) (Θ := fun t : ℝ ↦ t⁻¹) (P := Set.Ioi (1 / 4 : ℝ))
    (K := Set.Icc (3 / 7 : ℝ) 1) isOpen_Ioi hsm isCompact_Icc (fun t ht ↦ by
      have : (3 / 7 : ℝ) ≤ t := ht.1
      show (1 / 4 : ℝ) < t
      linarith)
  refine ⟨(Nat.factorial 3 : ℝ) * C1 * (max CV 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hbd : ∀ w ∈ ball (0 : E4) 1, Vx P x₀ s w ∈ Set.Icc (3 / 7 : ℝ) 1 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have h1 := norm_xw_gt P AH north x₀ ψ₀ s hi h hw1
    have h2 : 2 / ‖xw P x₀ s w‖ < 4 / 7 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ 2 / ‖xw P x₀ s w‖ := by positivity
    unfold Vx
    constructor <;> linarith
  exact JB.comp (n := 3) isOpen_ball isOpen_Ioi (g := fun t : ℝ ↦ t⁻¹) (f := fun w ↦ Vx P x₀ s w) (d := CV)
    (C := C1) hsm (hCV P AH north x₀ ψ₀ s hi h) (fun w hw ↦ Set.mem_Ioi.2 (by
      have := (hbd w hw).1
      linarith)) hC10 (fun w hw i hi ↦ hC1 _ (hbd w hw) i hi)

theorem jb_kapx : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ k : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ kapx P x₀ s k w) C := by
  obtain ⟨Ct, hCt0, hCt⟩ := jb_taux
  obtain ⟨Ci, hCi0, hCi⟩ := jb_Vinv
  refine ⟨8 * Ct * Ci, by positivity, fun P AH north x₀ ψ₀ s hi h k ↦ ?_⟩
  have h1 := jb_mul3 isOpen_ball hCt0 hCi0 (hCt P AH north x₀ ψ₀ s hi h k) (hCi P AH north x₀ ψ₀ s hi h)
  refine h1.congr isOpen_ball (fun w hw ↦ ?_)
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hn := norm_xw_gt P AH north x₀ ψ₀ s hi h hw1
  have hn0 : ‖xw P x₀ s w‖ ≠ 0 := by linarith
  have hn2 : ‖xw P x₀ s w‖ - 2 ≠ 0 := by linarith
  unfold taux kapx Vx
  field_simp

theorem Rm_abs_le (k i m : Fin 3) : |ExtGammaMatch.Rm k i m| ≤ 1 := by
  fin_cases k <;> fin_cases i <;> fin_cases m <;> simp [ExtGammaMatch.Rm]

theorem jb_Rx : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ k i : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ Rx P x₀ s k i w) (C * ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := jb_xw
  refine ⟨3 * C, by positivity, fun P AH north x₀ ψ₀ s hi h k i ↦ ?_⟩
  have h1 := JB.sum (n := 3) isOpen_ball (Finset.univ : Finset (Fin 3))
    (f := fun m w ↦ ExtGammaMatch.Rm k i m * xw P x₀ s w m)
    (c := fun m ↦ |ExtGammaMatch.Rm k i m| * (C * ‖x₀‖))
    (fun m _ ↦ by
      have := (hC P AH north x₀ ψ₀ s hi h m).smul_const isOpen_ball (ExtGammaMatch.Rm k i m)
      simpa using this)
  refine (h1.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ rfl)
  have hx : 0 ≤ C * ‖x₀‖ := by positivity
  have : ∀ m : Fin 3, |ExtGammaMatch.Rm k i m| * (C * ‖x₀‖) ≤ C * ‖x₀‖ := fun m ↦
    mul_le_of_le_one_left hx (Rm_abs_le k i m)
  calc ∑ m : Fin 3, |ExtGammaMatch.Rm k i m| * (C * ‖x₀‖) ≤ ∑ _m : Fin 3, C * ‖x₀‖ :=
        Finset.sum_le_sum fun m _ ↦ this m
    _ = 3 * C * ‖x₀‖ := by simp; ring

end EGM9
end Approx
end EinsteinSmallDiameter
