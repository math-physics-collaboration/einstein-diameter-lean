import EinsteinSmallDiameter.Existence.AbstractLinear
import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Block N at the Banach-space level: the contraction step and the abstract conditional existence theorem

The conditional existence theorem: seek `(η, V, u)` in the slice `× 𝔙` with
`T₁(φ+η) = μ(V,u)`, i.e. `e + 𝔏(η,V,u) + N(η) = 0` with `e = T₁(φ)`,
`𝔏(η,v) = Pη - μv`, `N(η) = -τ₀ Q_φ(η)`; solve by contraction using the uniform inverse bound
of the a priori estimate and the surjectivity of `𝔏` (the solvability proposition, carried as the solvability hypothesis); then show the
multiplier vanishes.

Here `Y` carries the `‖·‖_{Y,K}` norm and `πK` is `|τ₀|⁻¹π_K` with `‖πK f‖ ≤ ‖f‖`.

Everything in this file is proved (from `TauCeti.exists_mem_range_norm_le_add_add_eq_zero`
and `AbstractLinear.lean`).
-/

open Metric
open scoped NNReal

namespace EinsteinSmallDiameter
namespace Existence

/-- **Contraction step.** A bounded linear surjection `L : E → F` with
`‖z‖ ≤ C ‖Lz‖` and a nonlinearity `N` with `N 0 = 0` and
`‖Nx - Ny‖ ≤ (L_q/2)(‖x‖+‖y‖)‖x-y‖` on `closedBall 0 δ`: if `2C‖e‖ ≤ δ` and
`2C²L_q‖e‖ < 1` then `e + Lz + Nz = 0` has a solution with `‖z‖ ≤ 2C‖e‖`.
Proof: the inverse of `L` is a right inverse of norm `≤ C`; apply
`TauCeti.exists_mem_range_norm_le_add_add_eq_zero`. -/
theorem exists_solution_of_uniform_inverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hsurj : Function.Surjective L) {C Lq : ℝ≥0}
    (hest : ∀ z, ‖z‖ ≤ C * ‖L z‖) {N : E → F} {δ : ℝ} (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖N x - N y‖ ≤ Lq / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {e : F} (hδ : 2 * C * ‖e‖ ≤ δ) (he : 2 * C ^ 2 * Lq * ‖e‖ < 1) :
    ∃ z : E, ‖z‖ ≤ 2 * C * ‖e‖ ∧ e + L z + N z = 0 := by
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr (fun z hz => norm_le_zero_iff.mp ?_)
    simpa [hz] using hest z
  let Leq : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩
  let Q : F →ₗ[ℝ] E := Leq.symm.toLinearMap
  have hDQ : ∀ y, L (Q y) = y := fun y => Leq.apply_symm_apply y
  have hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖ := by
    intro y
    have := hest (Q y)
    rwa [hDQ] at this
  obtain ⟨z, -, hz, heq⟩ :=
    TauCeti.exists_mem_range_norm_le_add_add_eq_zero (D := fun z => L z) (Q := Q) hDQ hQ hN
      hN0 hδ he
  exact ⟨z, hz, heq⟩

/-- The constant of `apriori_abstract`, doubled to pass from `‖f‖ + ‖πK f‖` to the
`Y,K` norm: `C₄ = 2 (4 Cₑ (1 + 2 (C_μ + C_k) C_g C_B) + 2 C_g C_B)`. -/
def inverseConst (Ce Cg CB Cμ Ck : ℝ) : ℝ :=
  2 * (4 * Ce * (1 + 2 * (Cμ + Ck) * Cg * CB) + 2 * Cg * CB)

variable {X V Y W K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **Abstract conditional existence theorem.** Data of one member of the sequence: the slice `X` and `𝔙 = V`
(complete), the target `Y` with the `Y,K` norm, and the maps and constants of
`apriori_abstract`; the solvability hypothesis (`(η,v) ↦ Pη - μv` onto); a nonlinearity `N` (`= -τ₀Q_φ`) with
`N 0 = 0` and the quadratic Lipschitz bound with constant `L_q` on `closedBall 0 δ`
(the Θ lemma (Hitchin; Joyce), where `L_q ≈ C₃ W_δ`); the error `e` (`= T₁(φ)`) small:
`2C₄‖e‖ ≤ δ`, `2C₄²L_q‖e‖ < 1`; and the multiplier bound `hmult` (any solution of size
`≤ 2C₄‖e‖` has `‖𝔻v‖ ≤ θ‖v‖`, from the identity lemma for positive three-forms) with `C_g θ < 1`.
Conclusion: there is `η` in the slice with `‖η‖ ≤ 2C₄‖e‖` and `e + Pη + N(η) = 0`, i.e.
`T₁(φ+η) = 0`. -/
theorem abstract_cond [CompleteSpace X] [CompleteSpace V]
    (P : X →L[ℝ] Y) (μ : V →L[ℝ] Y) (B : Y →L[ℝ] W) (𝔻 : V →L[ℝ] W) (πK : Y →L[ℝ] K)
    {Ce Cg CB Cμ Ck ε θ : ℝ} (hCe : 0 ≤ Ce) (hCg : 0 ≤ Cg) (hCB : 0 ≤ CB)
    (hCμ : 0 ≤ Cμ) (hCk : 0 ≤ Ck)
    (hcor : ∀ η, ‖η‖ ≤ Ce * (‖P η‖ + ‖πK (P η)‖))
    (hEg : ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖)
    (hB : ∀ f, ‖B f‖ ≤ CB * ‖f‖)
    (hBμ : ∀ v, ‖B (μ v) - 𝔻 v‖ ≤ ε * ‖v‖)
    (hBP : ∀ η, ‖B (P η)‖ ≤ ε * ‖η‖)
    (hμ : ∀ v, ‖μ v‖ ≤ Cμ * ‖v‖) (hπμ : ∀ v, ‖πK (μ v)‖ ≤ Ck * ‖v‖)
    (hsmall₁ : Cg * ε ≤ 1 / 2) (hsmall₂ : 2 * Ce * (Cμ + Ck) * Cg * ε ≤ 1 / 2)
    (hπK : ∀ f, ‖πK f‖ ≤ ‖f‖)
    (hsurj : Function.Surjective (fun z : X × V => P z.1 - μ z.2))
    {N : X → Y} {δ : ℝ} {Lq : ℝ≥0} (hN0 : N 0 = 0)
    (hN : ∀ η ∈ closedBall (0 : X) δ, ∀ η' ∈ closedBall (0 : X) δ,
      ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖)
    (e : Y) (hδ : 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ ≤ δ)
    (he : 2 * inverseConst Ce Cg CB Cμ Ck ^ 2 * Lq * ‖e‖ < 1)
    (hmult : ∀ η v, e + (P η - μ v) + N η = 0 →
      ‖η‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ →
      ‖v‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ → ‖𝔻 v‖ ≤ θ * ‖v‖)
    (hθ : Cg * θ < 1) :
    ∃ η : X, ‖η‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ ∧ e + P η + N η = 0 := by
  set C4 := inverseConst Ce Cg CB Cμ Ck with hC4
  have hC40 : 0 ≤ C4 := by
    simp only [hC4, inverseConst]; positivity
  let L : X × V →L[ℝ] Y :=
    P.comp (ContinuousLinearMap.fst ℝ X V) - μ.comp (ContinuousLinearMap.snd ℝ X V)
  have hL : ∀ z : X × V, L z = P z.1 - μ z.2 := fun z => rfl
  have hest : ∀ z : X × V, ‖z‖ ≤ (⟨C4, hC40⟩ : ℝ≥0) * ‖L z‖ := by
    intro z
    have ha := apriori_abstract P μ B 𝔻 πK hCe hCg hCB hCμ hCk hcor hEg hB hBμ hBP hμ hπμ
      hsmall₁ hsmall₂ z.1 z.2
    have h1 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h2 : ‖πK (P z.1 - μ z.2)‖ ≤ ‖P z.1 - μ z.2‖ := hπK _
    have h3 : 0 ≤ 4 * Ce * (1 + 2 * (Cμ + Ck) * Cg * CB) + 2 * Cg * CB := by positivity
    simp only [hL, hC4, inverseConst]
    nlinarith [norm_nonneg (P z.1 - μ z.2)]
  have hN' : ∀ x ∈ closedBall (0 : X × V) δ, ∀ y ∈ closedBall (0 : X × V) δ,
      ‖N x.1 - N y.1‖ ≤ Lq / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro x hx y hy
    have hx1 : x.1 ∈ closedBall (0 : X) δ := by
      rw [mem_closedBall_zero_iff] at hx ⊢; exact (norm_fst_le x).trans hx
    have hy1 : y.1 ∈ closedBall (0 : X) δ := by
      rw [mem_closedBall_zero_iff] at hy ⊢; exact (norm_fst_le y).trans hy
    refine (hN _ hx1 _ hy1).trans ?_
    have hxy : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have hLq : (0 : ℝ) ≤ Lq / 2 := by positivity
    gcongr
    · exact norm_fst_le x
    · exact norm_fst_le y
  obtain ⟨z, hz, heq⟩ := exists_solution_of_uniform_inverse L
    (by intro y; obtain ⟨z, hz⟩ := hsurj y; exact ⟨z, by rw [hL]; exact hz⟩)
    hest (N := fun z : X × V => N z.1) (by simpa using hN0) hN' hδ he
  have hz1 : ‖z.1‖ ≤ 2 * C4 * ‖e‖ := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ 2 * C4 * ‖e‖ := (norm_snd_le z).trans hz
  have heq' : e + (P z.1 - μ z.2) + N z.1 = 0 := by rw [← hL]; exact heq
  have hv : z.2 = 0 := eq_zero_of_small_dirac 𝔻 hCg hEg hθ z.2 (hmult _ _ heq' hz1 hz2)
  refine ⟨z.1, hz1, ?_⟩
  rw [hv, map_zero, sub_zero] at heq'
  exact heq'

end Existence
end EinsteinSmallDiameter
