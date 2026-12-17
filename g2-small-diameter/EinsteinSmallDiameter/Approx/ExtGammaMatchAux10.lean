import EinsteinSmallDiameter.Approx.ExtGammaMatchAux9

/-!
# `ExtGammaMatchAux10`: jets of the scalar atoms of the Taub–NUT forms along `ghF`

With `x(w) = x₀ + κ ghX3 w` (the position along the chart): `x_m(w)` (jets `≲ |x₀|`), `V = 1 − 2/|x|`, `τ_k = 2x_k/|x|`,
`κ_k = 2x_k/(|x| − 2)` (jets `≲ 1`) and `R_{ki} = Σ_m Rm_{kim} x_m` (jets `≲ |x₀|`), all on the unit ball of `E4`,
with absolute constants (the chart is a ball of size `κ ≤ |x₀|/8`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- the position `x(w) = x₀ + κ ghX3 w` along the chart. -/
noncomputable def xw (P : Params) (x₀ : E3) (s : ℝ) (w : E4) : E3 := x₀ + ghκ P s • ghX3 w

theorem xh_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (m : Fin 3) :
    xh (ghF P north x₀ ψ₀ s w) m = xw P x₀ s w m := by
  have := (ghZ_spec_U north _ (ψ₀ + ghκ P s * w.ofLp 0) (ghx_region_X1 P AH north x₀ s hi h w hw)).2
  have h2 := congrArg (fun y : E3 => y m) this
  simp only [ghX0] at h2
  unfold ghF xw
  fin_cases m <;> simpa using h2

theorem sqNorm_ghF' (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    sqNorm (ghF P north x₀ ψ₀ s w) = ‖xw P x₀ s w‖ :=
  sqNorm_ghF P AH north x₀ ψ₀ s hi h hw.le

theorem xw_eq_y (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (w : E4) : xw P x₀ s w = ‖x₀‖ • yChart P x₀ s w := by
  have hR := AH.two_lt_R₁
  have hr0 : 0 < ‖x₀‖ := by have := h.2.1; linarith
  rw [yChart_eq, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  rfl

/-- the atoms as functions of the position (all in terms of `xw`). -/
noncomputable def Vx (P : Params) (x₀ : E3) (s : ℝ) (w : E4) : ℝ := 1 - 2 / ‖xw P x₀ s w‖
noncomputable def taux (P : Params) (x₀ : E3) (s : ℝ) (k : Fin 3) (w : E4) : ℝ := 2 * xw P x₀ s w k / ‖xw P x₀ s w‖
noncomputable def kapx (P : Params) (x₀ : E3) (s : ℝ) (k : Fin 3) (w : E4) : ℝ :=
  2 * xw P x₀ s w k / (‖xw P x₀ s w‖ - 2)
noncomputable def Rx (P : Params) (x₀ : E3) (s : ℝ) (k i : Fin 3) (w : E4) : ℝ :=
  ∑ m, ExtGammaMatch.Rm k i m * xw P x₀ s w m
noncomputable def alx (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (i : Fin 3) (w : E4) : ℝ :=
  alphaF north (xw P x₀ s w) i

theorem norm_xw_ge (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : 7 / 8 * ‖x₀‖ ≤ ‖xw P x₀ s w‖ := by
  have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1
  rwa [sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw] at this

theorem norm_xw_gt (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : 7 / 2 < ‖xw P x₀ s w‖ := by
  have h1 := norm_xw_ge P AH north x₀ ψ₀ s hi h hw
  have h2 := h.2.1
  have h3 := AH.two_lt_R₁
  linarith

theorem norm_xw_le (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : ‖xw P x₀ s w‖ ≤ 9 / 8 * ‖x₀‖ := by
  have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).2
  rwa [sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw] at this

theorem jb_Ninv : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
      JB 3 (ball (0 : E4) 1) (fun w ↦ ‖yChart P x₀ s w‖⁻¹) C := by
  obtain ⟨C, hC0, hC⟩ := exists_normInv_bound
  refine ⟨(Nat.factorial 3 : ℝ) * C * (max (9 / 8 : ℝ) 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hsm : ContDiffOn ℝ 3 (fun y : E3 ↦ ‖y‖⁻¹) (u1V north) := fun y hy ↦ by
    have hne : y ≠ 0 := by
      intro h0; have := u1V_pos north hy; rw [h0, norm_zero] at this; exact lt_irrefl _ this
    have hn : ContDiffAt ℝ 3 (fun y : E3 ↦ ‖y‖) y := contDiffAt_norm ℝ hne
    exact (hn.inv (norm_ne_zero_iff.2 hne)).contDiffWithinAt
  exact JB.comp (n := 3) isOpen_ball (u1V_open north) (g := fun y : E3 ↦ ‖y‖⁻¹)
    (f := yChart P x₀ s) (d := 9 / 8) (C := C) hsm (jb_yChart P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ u1K_sub_V north (yChart_mem P AH north x₀ ψ₀ s hi h (by simpa using hw)))
    hC0 (fun w hw k hk ↦ hC north _ (yChart_mem P AH north x₀ ψ₀ s hi h (by simpa using hw)) k hk)

theorem jb_ycoord : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → ∀ m : Fin 3,
      JB 3 (ball (0 : E4) 1) (fun w ↦ yChart P x₀ s w m) C := by
  refine ⟨9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
      9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ)‖ +
      9 / 8 * ‖(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)‖, by positivity,
    fun P AH north x₀ ψ₀ s hi h m ↦ ?_⟩
  have h1 := (jb_yChart P AH north x₀ ψ₀ s hi h).clm isOpen_ball (EuclideanSpace.proj (𝕜 := ℝ) m : E3 →L[ℝ] ℝ)
  refine h1.mono le_rfl ?_
  have hp : ∀ m' : Fin 3, 0 ≤ ‖(EuclideanSpace.proj (𝕜 := ℝ) m' : E3 →L[ℝ] ℝ)‖ := fun _ => norm_nonneg _
  fin_cases m <;> simp <;> nlinarith [hp 0, hp 1, hp 2]

end EGM9
end Approx
end EinsteinSmallDiameter
