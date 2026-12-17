import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Block L bookkeeping at the Banach-space level: corollary of the uniform estimates, a priori estimate, multiplier elimination

The corollary of the uniform estimates, the a priori estimate,
and the last step of the conditional existence theorem (the multiplier vanishes), with all geometry
abstracted into linear maps and the inequalities actually used. Everything is for ONE member of
the sequence, with explicit constants; uniformity in the index is the caller's business.

Dictionary (mathematical object → here), all norms the weighted ones:
* `X` = the gauge slice `X_𝒮` (or the slice of Route A); the gauge enters only through which
  space `X` is and through the hypothesis `hED` (the uniform estimate restricted to the slice).
* `V` = `𝔙` (pairs `(V,u)` with `d*V♭ = 0`, `∫u = 0`); `Y` = the target with norm `‖·‖_Y`;
* `K` = `ℝ⁷`; `PiK : X → K` is `Π_K`, `πK : Y → K` is `|τ₀|⁻¹ π_K`; `M` is `sign(τ₀) 𝖬`;
* `P` = `P_φ`, `μ` = `μ_φ`, `𝔻` = `𝔻_φ` (into the space `W` of 1-forms with the
  `C^{0,α}_{δ;1}` norm), `B` = `τ₀⁻¹ B_φ(·)/vol` (the Noether operator).
The `Y,K` norm is `‖f‖ + ‖πK f‖`.

All three theorems are proved (no lemmas in this file).
-/

namespace EinsteinSmallDiameter
namespace Existence

variable {X V Y W K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **Corollary of the uniform estimates, abstract.** Suppose on the slice `X`
`‖η‖ ≤ C₁ (‖Pη‖ + ‖Πη‖)` (the uniform estimate for three-forms with the gauge term zero; the term
`‖dΘ'η‖` is part of `‖Pη‖_Y` since `dPη = -τ₀ dΘ'η`), and the reduced-operator assumption in the form
`‖πK(Pη) - M(Πη)‖ ≤ ε₃ ‖η‖` (`π_K(Pη)_a = ∫⟨η, ∗Pκ_a⟩ dμ` by the gauge lemma, (ii), then
the reduced-operator assumption). If `C₁ ‖M⁻¹‖ ε₃ ≤ 1/2` then
`‖η‖ ≤ 2 C₁ (1 + ‖M⁻¹‖) (‖Pη‖ + ‖πK(Pη)‖)`. -/
theorem corED_abstract (P : X →L[ℝ] Y) (PiK : X →L[ℝ] K) (πK : Y →L[ℝ] K) (M : K ≃L[ℝ] K)
    {C₁ ε₃ : ℝ} (hC₁ : 0 ≤ C₁)
    (hED : ∀ η, ‖η‖ ≤ C₁ * (‖P η‖ + ‖PiK η‖))
    (hred : ∀ η, ‖πK (P η) - M (PiK η)‖ ≤ ε₃ * ‖η‖)
    (hsmall : C₁ * ‖(M.symm : K →L[ℝ] K)‖ * ε₃ ≤ 1 / 2) (η : X) :
    ‖η‖ ≤ 2 * C₁ * (1 + ‖(M.symm : K →L[ℝ] K)‖) * (‖P η‖ + ‖πK (P η)‖) := by
  set m := ‖(M.symm : K →L[ℝ] K)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hPiK : ‖PiK η‖ ≤ m * (‖πK (P η)‖ + ε₃ * ‖η‖) := by
    have h1 : PiK η = (M.symm : K →L[ℝ] K) (M (PiK η)) := by simp
    calc ‖PiK η‖ = ‖(M.symm : K →L[ℝ] K) (M (PiK η))‖ := by rw [← h1]
      _ ≤ m * ‖M (PiK η)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ m * (‖πK (P η)‖ + ε₃ * ‖η‖) := by
          gcongr
          calc ‖M (PiK η)‖ = ‖πK (P η) - (πK (P η) - M (PiK η))‖ := by abel_nf
            _ ≤ ‖πK (P η)‖ + ‖πK (P η) - M (PiK η)‖ := norm_sub_le _ _
            _ ≤ ‖πK (P η)‖ + ε₃ * ‖η‖ := by linarith [hred η]
  have h := hED η
  have hP0 : 0 ≤ ‖P η‖ := norm_nonneg _
  have hπ0 : 0 ≤ ‖πK (P η)‖ := norm_nonneg _
  have key : ‖η‖ ≤ C₁ * (1 + m) * (‖P η‖ + ‖πK (P η)‖) + (1 / 2) * ‖η‖ := by
    have : C₁ * (‖P η‖ + ‖PiK η‖) ≤
        C₁ * (‖P η‖ + m * (‖πK (P η)‖ + ε₃ * ‖η‖)) := by gcongr
    have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
    have hs : C₁ * m * ε₃ * ‖η‖ ≤ (1 / 2) * ‖η‖ := by
      exact mul_le_mul_of_nonneg_right hsmall hη0
    nlinarith [mul_nonneg hC₁ hm0, mul_nonneg (mul_nonneg hC₁ hm0) hπ0, mul_nonneg hC₁ hP0]
  linarith

/-- **A priori estimate, abstract.** Hypotheses (one member of the sequence):
* `hcor`: `‖η‖ ≤ Cₑ (‖Pη‖ + ‖πK(Pη)‖)` on the slice (`corED_abstract`);
* `hEg`: `‖v‖ ≤ C_g ‖𝔻v‖` on `𝔙` (the uniform estimate for the gauge pairs `(V,u)`; `d*V♭ = 0` there);
* `hB`: `‖Bf‖ ≤ C_B ‖f‖` (`B_φ(f)/τ₀` is controlled by the `Y` norm, which contains `|τ₀|⁻¹df`);
* `hBμ`: `‖B(μv) - 𝔻v‖ ≤ ε ‖v‖` (the Dirac lemma, (iv): `B_φ(μ) = τ₀ 𝔻 vol + (ι T₁)∧μ`, the torsion assumption);
* `hBP`: `‖B(Pη)‖ ≤ ε ‖η‖` (the lemma on `B` and `P`, the torsion assumption);
* `hμ`, `hπμ`: `‖μv‖ ≤ C_μ ‖v‖`, `‖πK(μv)‖ ≤ C_k ‖v‖` (the bounded-geometry assumption; Stokes and the approximate-kernel assumption, (d)).
If `C_g ε ≤ 1/2` and `2 Cₑ (C_μ + C_k) C_g ε ≤ 1/2`, then with `f = Pη - μv`,
`‖η‖ + ‖v‖ ≤ C₄ (‖f‖ + ‖πK f‖)` where
`C₄ = 4 Cₑ (1 + 2 (C_μ + C_k) C_g C_B) + 2 C_g C_B`. -/
theorem apriori_abstract (P : X →L[ℝ] Y) (μ : V →L[ℝ] Y) (B : Y →L[ℝ] W) (𝔻 : V →L[ℝ] W)
    (πK : Y →L[ℝ] K) {Ce Cg CB Cμ Ck ε : ℝ} (hCe : 0 ≤ Ce) (hCg : 0 ≤ Cg) (hCB : 0 ≤ CB)
    (hCμ : 0 ≤ Cμ) (hCk : 0 ≤ Ck)
    (hcor : ∀ η, ‖η‖ ≤ Ce * (‖P η‖ + ‖πK (P η)‖))
    (hEg : ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖)
    (hB : ∀ f, ‖B f‖ ≤ CB * ‖f‖)
    (hBμ : ∀ v, ‖B (μ v) - 𝔻 v‖ ≤ ε * ‖v‖)
    (hBP : ∀ η, ‖B (P η)‖ ≤ ε * ‖η‖)
    (hμ : ∀ v, ‖μ v‖ ≤ Cμ * ‖v‖) (hπμ : ∀ v, ‖πK (μ v)‖ ≤ Ck * ‖v‖)
    (hsmall₁ : Cg * ε ≤ 1 / 2) (hsmall₂ : 2 * Ce * (Cμ + Ck) * Cg * ε ≤ 1 / 2)
    (η : X) (v : V) :
    ‖η‖ + ‖v‖ ≤ (4 * Ce * (1 + 2 * (Cμ + Ck) * Cg * CB) + 2 * Cg * CB) *
      (‖P η - μ v‖ + ‖πK (P η - μ v)‖) := by
  set f := P η - μ v with hf
  set Fn := ‖f‖ + ‖πK f‖ with hFn
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hπf0 : 0 ≤ ‖πK f‖ := norm_nonneg _
  have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hfF : ‖f‖ ≤ Fn := by linarith
  -- Step 1: `‖𝔻 v‖ ≤ ε‖η‖ + C_B‖f‖ + ε‖v‖`.
  have hD : ‖𝔻 v‖ ≤ ε * ‖η‖ + CB * Fn + ε * ‖v‖ := by
    have hsplit : 𝔻 v = B (P η) - B f - (B (μ v) - 𝔻 v) := by
      rw [hf, map_sub]; abel
    calc ‖𝔻 v‖ = ‖B (P η) - B f - (B (μ v) - 𝔻 v)‖ := by rw [← hsplit]
      _ ≤ ‖B (P η)‖ + ‖B f‖ + ‖B (μ v) - 𝔻 v‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ ε * ‖η‖ + CB * ‖f‖ + ε * ‖v‖ := by
          gcongr
          · exact hBP η
          · exact hB f
          · exact hBμ v
      _ ≤ ε * ‖η‖ + CB * Fn + ε * ‖v‖ := by gcongr
  -- Step 2: `‖v‖ ≤ 2 C_g ε ‖η‖ + 2 C_g C_B F`.
  have hv : ‖v‖ ≤ 2 * Cg * ε * ‖η‖ + 2 * Cg * CB * Fn := by
    have h1 := hEg v
    have h2 : Cg * ‖𝔻 v‖ ≤ Cg * (ε * ‖η‖ + CB * Fn + ε * ‖v‖) := by gcongr
    have h3 : Cg * ε * ‖v‖ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hsmall₁ hv0
    nlinarith
  -- Step 3: `‖η‖ ≤ Cₑ (F + (C_μ + C_k)‖v‖)`.
  have hPη : ‖P η‖ ≤ ‖f‖ + Cμ * ‖v‖ := by
    have : P η = f + μ v := by rw [hf]; abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith [hμ v])
  have hπPη : ‖πK (P η)‖ ≤ ‖πK f‖ + Ck * ‖v‖ := by
    have : πK (P η) = πK f + πK (μ v) := by rw [hf, map_sub]; abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith [hπμ v])
  have hη : ‖η‖ ≤ Ce * (Fn + (Cμ + Ck) * ‖v‖) := by
    have := hcor η
    have h' : ‖P η‖ + ‖πK (P η)‖ ≤ Fn + (Cμ + Ck) * ‖v‖ := by linarith
    calc ‖η‖ ≤ Ce * (‖P η‖ + ‖πK (P η)‖) := this
      _ ≤ Ce * (Fn + (Cμ + Ck) * ‖v‖) := by gcongr
  -- Step 4: absorb.
  set A := Cμ + Ck with hA
  have hA0 : 0 ≤ A := by linarith
  have hη' : ‖η‖ ≤ 2 * Ce * (1 + 2 * A * Cg * CB) * Fn := by
    have h1 : Ce * A * ‖v‖ ≤ Ce * A * (2 * Cg * ε * ‖η‖ + 2 * Cg * CB * Fn) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg hCe hA0)
    have h2 : 2 * Ce * A * Cg * ε * ‖η‖ ≤ (1 / 2) * ‖η‖ :=
      mul_le_mul_of_nonneg_right hsmall₂ hη0
    nlinarith
  have hv' : ‖v‖ ≤ ‖η‖ + 2 * Cg * CB * Fn := by
    have : 2 * Cg * ε * ‖η‖ ≤ ‖η‖ := by
      have := mul_le_mul_of_nonneg_right hsmall₁ hη0
      linarith
    linarith
  have hF0 : 0 ≤ Fn := by linarith
  nlinarith [mul_nonneg (mul_nonneg hCg hCB) hF0]

/-- **Multiplier elimination, abstract.** If `‖v‖ ≤ C_g ‖𝔻v‖`
(the uniform estimate for the gauge pairs `(V,u)`) and `‖𝔻v‖ ≤ θ ‖v‖` with `C_g θ < 1` (the bound obtained from the identity lemma for positive three-forms at the
solution `φ + η`: `𝔻_φ(V,u)(Z) vol = (ι_Z(ψ - ψ̃)) ∧ μ(V,u)`), then `v = 0`. -/
theorem eq_zero_of_small_dirac (𝔻 : V →L[ℝ] W) {Cg θ : ℝ} (hCg : 0 ≤ Cg)
    (hEg : ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖) (hθ : Cg * θ < 1) (v : V) (hv : ‖𝔻 v‖ ≤ θ * ‖v‖) :
    v = 0 := by
  have h1 := hEg v
  have h2 : Cg * ‖𝔻 v‖ ≤ Cg * (θ * ‖v‖) := mul_le_mul_of_nonneg_left hv hCg
  have h3 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp h3

end Existence
end EinsteinSmallDiameter
