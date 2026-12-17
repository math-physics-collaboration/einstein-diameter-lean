import EinsteinSmallDiameter.Existence.CoreStep2AuxW1
import EinsteinSmallDiameter.Existence.CoreStep2AuxW2
import EinsteinSmallDiameter.Existence.CoreBochner1Aux3
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-!
# Curvature terms vanish against a parallel 2-form

`curv_alg`: purely algebraic. `inner_hodgeLap_eq`: generic over an oriented Ricci-flat 4-manifold with a
smooth 2-form `μ` with `∇μ = 0` and `R(u,v)·μ = 0`: `2⟨Δ^Hν, μ⟩ = -Σ_c Σ_{a,d} μ(b_a,b_d) ∇²_{cc}ν(b_a,b_d)`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace WedgeW
open Construction Form4 AsdAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Algebra of the curvature terms: `Rm a b c e = ⟨R(b_a,b_b) b_c, b_e⟩`, `μ` the coefficients of the
parallel form, `n` those of `ν`. -/
theorem curv_alg (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (μ n : Fin 4 → Fin 4 → ℝ)
    (hmet : ∀ a b c e, Rm a b c e = -Rm a b e c) (hanti : ∀ a b c e, Rm a b c e = -Rm b a c e)
    (hric : ∀ d e, ∑ a, Rm a d e a = 0)
    (hW : ∀ a b c e, ∑ f, Rm a b c f * μ f e + ∑ f, Rm a b e f * μ c f = 0) :
    ∑ p, ∑ q, ∑ a, ∑ e, μ p q * (Rm a p a e * n e q + Rm a p q e * n a e) = 0 := by
  have hA : ∀ p e, ∑ a, Rm a p a e = 0 := by
    intro p e
    have : ∑ a, Rm a p a e = -∑ a, Rm a p e a := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => hmet _ _ _ _
    rw [this, hric, neg_zero]
  have hB : ∀ a f, ∑ p, Rm a p p f = 0 := by
    intro a f
    have : ∑ p, Rm a p p f = ∑ p, Rm p a f p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hanti a p p f, hmet p a p f]; ring
    rw [this, hric]
  have hS : ∀ p a e, ∑ q, μ p q * Rm a p q e = ∑ f, Rm a p p f * μ f e := by
    intro p a e
    have h1 := hW a p p e
    have h2 : ∑ f, Rm a p e f * μ p f = -∑ q, μ p q * Rm a p q e := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hmet a p e f]; ring
    linarith
  simp only [Fin.sum_univ_four] at hA hB hS ⊢
  linear_combination (μ 0 0 * n 0 0) * hA 0 0 +
    (μ 0 0 * n 1 0) * hA 0 1 +
    (μ 0 0 * n 2 0) * hA 0 2 +
    (μ 0 0 * n 3 0) * hA 0 3 +
    (μ 0 1 * n 0 1) * hA 0 0 +
    (μ 0 1 * n 1 1) * hA 0 1 +
    (μ 0 1 * n 2 1) * hA 0 2 +
    (μ 0 1 * n 3 1) * hA 0 3 +
    (μ 0 2 * n 0 2) * hA 0 0 +
    (μ 0 2 * n 1 2) * hA 0 1 +
    (μ 0 2 * n 2 2) * hA 0 2 +
    (μ 0 2 * n 3 2) * hA 0 3 +
    (μ 0 3 * n 0 3) * hA 0 0 +
    (μ 0 3 * n 1 3) * hA 0 1 +
    (μ 0 3 * n 2 3) * hA 0 2 +
    (μ 0 3 * n 3 3) * hA 0 3 +
    (μ 1 0 * n 0 0) * hA 1 0 +
    (μ 1 0 * n 1 0) * hA 1 1 +
    (μ 1 0 * n 2 0) * hA 1 2 +
    (μ 1 0 * n 3 0) * hA 1 3 +
    (μ 1 1 * n 0 1) * hA 1 0 +
    (μ 1 1 * n 1 1) * hA 1 1 +
    (μ 1 1 * n 2 1) * hA 1 2 +
    (μ 1 1 * n 3 1) * hA 1 3 +
    (μ 1 2 * n 0 2) * hA 1 0 +
    (μ 1 2 * n 1 2) * hA 1 1 +
    (μ 1 2 * n 2 2) * hA 1 2 +
    (μ 1 2 * n 3 2) * hA 1 3 +
    (μ 1 3 * n 0 3) * hA 1 0 +
    (μ 1 3 * n 1 3) * hA 1 1 +
    (μ 1 3 * n 2 3) * hA 1 2 +
    (μ 1 3 * n 3 3) * hA 1 3 +
    (μ 2 0 * n 0 0) * hA 2 0 +
    (μ 2 0 * n 1 0) * hA 2 1 +
    (μ 2 0 * n 2 0) * hA 2 2 +
    (μ 2 0 * n 3 0) * hA 2 3 +
    (μ 2 1 * n 0 1) * hA 2 0 +
    (μ 2 1 * n 1 1) * hA 2 1 +
    (μ 2 1 * n 2 1) * hA 2 2 +
    (μ 2 1 * n 3 1) * hA 2 3 +
    (μ 2 2 * n 0 2) * hA 2 0 +
    (μ 2 2 * n 1 2) * hA 2 1 +
    (μ 2 2 * n 2 2) * hA 2 2 +
    (μ 2 2 * n 3 2) * hA 2 3 +
    (μ 2 3 * n 0 3) * hA 2 0 +
    (μ 2 3 * n 1 3) * hA 2 1 +
    (μ 2 3 * n 2 3) * hA 2 2 +
    (μ 2 3 * n 3 3) * hA 2 3 +
    (μ 3 0 * n 0 0) * hA 3 0 +
    (μ 3 0 * n 1 0) * hA 3 1 +
    (μ 3 0 * n 2 0) * hA 3 2 +
    (μ 3 0 * n 3 0) * hA 3 3 +
    (μ 3 1 * n 0 1) * hA 3 0 +
    (μ 3 1 * n 1 1) * hA 3 1 +
    (μ 3 1 * n 2 1) * hA 3 2 +
    (μ 3 1 * n 3 1) * hA 3 3 +
    (μ 3 2 * n 0 2) * hA 3 0 +
    (μ 3 2 * n 1 2) * hA 3 1 +
    (μ 3 2 * n 2 2) * hA 3 2 +
    (μ 3 2 * n 3 2) * hA 3 3 +
    (μ 3 3 * n 0 3) * hA 3 0 +
    (μ 3 3 * n 1 3) * hA 3 1 +
    (μ 3 3 * n 2 3) * hA 3 2 +
    (μ 3 3 * n 3 3) * hA 3 3 +
    n 0 0 * hS 0 0 0 +
    n 0 0 * hS 1 0 0 +
    n 0 0 * hS 2 0 0 +
    n 0 0 * hS 3 0 0 +
    n 0 1 * hS 0 0 1 +
    n 0 1 * hS 1 0 1 +
    n 0 1 * hS 2 0 1 +
    n 0 1 * hS 3 0 1 +
    n 0 2 * hS 0 0 2 +
    n 0 2 * hS 1 0 2 +
    n 0 2 * hS 2 0 2 +
    n 0 2 * hS 3 0 2 +
    n 0 3 * hS 0 0 3 +
    n 0 3 * hS 1 0 3 +
    n 0 3 * hS 2 0 3 +
    n 0 3 * hS 3 0 3 +
    n 1 0 * hS 0 1 0 +
    n 1 0 * hS 1 1 0 +
    n 1 0 * hS 2 1 0 +
    n 1 0 * hS 3 1 0 +
    n 1 1 * hS 0 1 1 +
    n 1 1 * hS 1 1 1 +
    n 1 1 * hS 2 1 1 +
    n 1 1 * hS 3 1 1 +
    n 1 2 * hS 0 1 2 +
    n 1 2 * hS 1 1 2 +
    n 1 2 * hS 2 1 2 +
    n 1 2 * hS 3 1 2 +
    n 1 3 * hS 0 1 3 +
    n 1 3 * hS 1 1 3 +
    n 1 3 * hS 2 1 3 +
    n 1 3 * hS 3 1 3 +
    n 2 0 * hS 0 2 0 +
    n 2 0 * hS 1 2 0 +
    n 2 0 * hS 2 2 0 +
    n 2 0 * hS 3 2 0 +
    n 2 1 * hS 0 2 1 +
    n 2 1 * hS 1 2 1 +
    n 2 1 * hS 2 2 1 +
    n 2 1 * hS 3 2 1 +
    n 2 2 * hS 0 2 2 +
    n 2 2 * hS 1 2 2 +
    n 2 2 * hS 2 2 2 +
    n 2 2 * hS 3 2 2 +
    n 2 3 * hS 0 2 3 +
    n 2 3 * hS 1 2 3 +
    n 2 3 * hS 2 2 3 +
    n 2 3 * hS 3 2 3 +
    n 3 0 * hS 0 3 0 +
    n 3 0 * hS 1 3 0 +
    n 3 0 * hS 2 3 0 +
    n 3 0 * hS 3 3 0 +
    n 3 1 * hS 0 3 1 +
    n 3 1 * hS 1 3 1 +
    n 3 1 * hS 2 3 1 +
    n 3 1 * hS 3 3 1 +
    n 3 2 * hS 0 3 2 +
    n 3 2 * hS 1 3 2 +
    n 3 2 * hS 2 3 2 +
    n 3 2 * hS 3 3 2 +
    n 3 3 * hS 0 3 3 +
    n 3 3 * hS 1 3 3 +
    n 3 3 * hS 2 3 3 +
    n 3 3 * hS 3 3 3 +
    (n 0 0 * μ 0 0) * hB 0 0 +
    (n 0 0 * μ 1 0) * hB 0 1 +
    (n 0 0 * μ 2 0) * hB 0 2 +
    (n 0 0 * μ 3 0) * hB 0 3 +
    (n 0 1 * μ 0 1) * hB 0 0 +
    (n 0 1 * μ 1 1) * hB 0 1 +
    (n 0 1 * μ 2 1) * hB 0 2 +
    (n 0 1 * μ 3 1) * hB 0 3 +
    (n 0 2 * μ 0 2) * hB 0 0 +
    (n 0 2 * μ 1 2) * hB 0 1 +
    (n 0 2 * μ 2 2) * hB 0 2 +
    (n 0 2 * μ 3 2) * hB 0 3 +
    (n 0 3 * μ 0 3) * hB 0 0 +
    (n 0 3 * μ 1 3) * hB 0 1 +
    (n 0 3 * μ 2 3) * hB 0 2 +
    (n 0 3 * μ 3 3) * hB 0 3 +
    (n 1 0 * μ 0 0) * hB 1 0 +
    (n 1 0 * μ 1 0) * hB 1 1 +
    (n 1 0 * μ 2 0) * hB 1 2 +
    (n 1 0 * μ 3 0) * hB 1 3 +
    (n 1 1 * μ 0 1) * hB 1 0 +
    (n 1 1 * μ 1 1) * hB 1 1 +
    (n 1 1 * μ 2 1) * hB 1 2 +
    (n 1 1 * μ 3 1) * hB 1 3 +
    (n 1 2 * μ 0 2) * hB 1 0 +
    (n 1 2 * μ 1 2) * hB 1 1 +
    (n 1 2 * μ 2 2) * hB 1 2 +
    (n 1 2 * μ 3 2) * hB 1 3 +
    (n 1 3 * μ 0 3) * hB 1 0 +
    (n 1 3 * μ 1 3) * hB 1 1 +
    (n 1 3 * μ 2 3) * hB 1 2 +
    (n 1 3 * μ 3 3) * hB 1 3 +
    (n 2 0 * μ 0 0) * hB 2 0 +
    (n 2 0 * μ 1 0) * hB 2 1 +
    (n 2 0 * μ 2 0) * hB 2 2 +
    (n 2 0 * μ 3 0) * hB 2 3 +
    (n 2 1 * μ 0 1) * hB 2 0 +
    (n 2 1 * μ 1 1) * hB 2 1 +
    (n 2 1 * μ 2 1) * hB 2 2 +
    (n 2 1 * μ 3 1) * hB 2 3 +
    (n 2 2 * μ 0 2) * hB 2 0 +
    (n 2 2 * μ 1 2) * hB 2 1 +
    (n 2 2 * μ 2 2) * hB 2 2 +
    (n 2 2 * μ 3 2) * hB 2 3 +
    (n 2 3 * μ 0 3) * hB 2 0 +
    (n 2 3 * μ 1 3) * hB 2 1 +
    (n 2 3 * μ 2 3) * hB 2 2 +
    (n 2 3 * μ 3 3) * hB 2 3 +
    (n 3 0 * μ 0 0) * hB 3 0 +
    (n 3 0 * μ 1 0) * hB 3 1 +
    (n 3 0 * μ 2 0) * hB 3 2 +
    (n 3 0 * μ 3 0) * hB 3 3 +
    (n 3 1 * μ 0 1) * hB 3 0 +
    (n 3 1 * μ 1 1) * hB 3 1 +
    (n 3 1 * μ 2 1) * hB 3 2 +
    (n 3 1 * μ 3 1) * hB 3 3 +
    (n 3 2 * μ 0 2) * hB 3 0 +
    (n 3 2 * μ 1 2) * hB 3 1 +
    (n 3 2 * μ 2 2) * hB 3 2 +
    (n 3 2 * μ 3 2) * hB 3 3 +
    (n 3 3 * μ 0 3) * hB 3 0 +
    (n 3 3 * μ 1 3) * hB 3 1 +
    (n 3 3 * μ 2 3) * hB 3 2 +
    (n 3 3 * μ 3 3) * hB 3 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- **The curvature terms of `Δ^Hν` vanish against a parallel `μ` with `R·μ = 0` on a Ricci-flat
manifold**, and `2⟨Δ^Hν, μ⟩ = -Σ_c Σ_{a,d} μ(b_a,b_d) ∇²_{cc}ν(b_a,b_d)`. -/
theorem inner_hodgeLap_eq (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (ν μ : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (x : M)
    (hric : (leviCivitaConnection 𝓘₄ M).ricciTensor x = 0)
    (hcurv : ∀ u v p q : TangentSpace 𝓘₄ x,
      μ.val x ![(leviCivitaConnection 𝓘₄ M).curvatureTensor x u v p, q] +
        μ.val x ![p, (leviCivitaConnection 𝓘₄ M).curvatureTensor x u v q] = 0)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ x)  2
        ((TauCeti.SmoothForm.hodgeLaplacian o (show 2 + 2 = 4 by norm_num) ν).val x) (μ.val x) =
      -∑ c, ∑ a, ∑ d, μ.val x ![b a, b d] * sec2 ν x (b c) (b c) (b a) (b d) := by
  have hcov := isMetricCompatible_leviCivitaConnection (I := 𝓘₄) (M := M)
  set R := (leviCivitaConnection 𝓘₄ M).curvatureTensor x with hR
  set Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a c d e => ⟪R (b a) (b c) (b d), b e⟫_ℝ with hRm
  have hmet : ∀ a c d e, Rm a c d e = -Rm a c e d := by
    intro a c d e
    simp only [hRm]
    rw [hcov.inner_curvatureTensor_eq_neg x (b a) (b c) (b d) (b e)]
    rw [real_inner_comm]
  have hanti : ∀ a c d e, Rm a c d e = -Rm c a d e := by
    intro a c d e
    simp only [hRm, hR]
    rw [(leviCivitaConnection 𝓘₄ M).curvatureTensor_antisymm x (b a) (b c)]
    simp
  have hric' : ∀ d e, ∑ a, Rm a d e a = 0 := by
    intro d e
    have h4 := (leviCivitaConnection 𝓘₄ M).ricciTensor_eq_sum_inner x b (b d) (b e)
    rw [hric] at h4
    simp only [LinearMap.zero_apply] at h4
    rw [h4]
    simp only [hRm, hR]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm]
  set μc : Fin 4 → Fin 4 → ℝ := fun p q => μ.val x ![b p, b q] with hμc
  set nc : Fin 4 → Fin 4 → ℝ := fun p q => ν.val x ![b p, b q] with hnc
  have hW : ∀ a c d e, ∑ f, Rm a c d f * μc f e + ∑ f, Rm a c e f * μc d f = 0 := by
    intro a c d e
    have h := hcurv (b a) (b c) (b d) (b e)
    rw [expand2_left (μ.val x) b (R (b a) (b c) (b d)) (b e),
      expand2_right (μ.val x) b (b d) (R (b a) (b c) (b e))] at h
    rw [← h]
    congr 1
    · exact Finset.sum_congr rfl fun f _ => by simp only [hRm, hμc]; rw [real_inner_comm]
    · exact Finset.sum_congr rfl fun f _ => by simp only [hRm, hμc]; rw [real_inner_comm]
  have hal := curv_alg Rm μc nc hmet hanti hric' hW
  -- the Ricci identity in the form needed
  have hC : ∀ p q, ∑ a, (sec2 ν x (b a) (b p) (b a) (b q) - sec2 ν x (b p) (b a) (b a) (b q)) =
      -∑ a, ∑ e, (Rm a p a e * nc e q + Rm a p q e * nc a e) := by
    intro p q
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := ricci_entries ν x b a p a q
    unfold sec2
    rw [h, Finset.sum_add_distrib]
  have hμa : ∀ p q, μc q p = -μc p q := by
    intro p q
    have := (μ.val x).toAlternatingMap.map_swap ![b p, b q] (i := 0) (j := 1) (by decide)
    have e : (![b p, b q] ∘ Equiv.swap (0 : Fin 2) 1) = ![b q, b p] := by
      funext i; fin_cases i <;> simp
    rw [e] at this
    have h2 : μ.val x ![b q, b p] = -μ.val x ![b p, b q] := this
    exact h2
  set C : Fin 4 → Fin 4 → ℝ := fun p q => ∑ a, (sec2 ν x (b a) (b p) (b a) (b q) -
    sec2 ν x (b p) (b a) (b a) (b q)) with hCdef
  have hCsum : ∑ p, ∑ q, C p q * μc p q = 0 := by
    have h1 : ∀ p q, C p q * μc p q =
        -∑ a, ∑ e, μc p q * (Rm a p a e * nc e q + Rm a p q e * nc a e) := by
      intro p q
      simp only [hCdef]
      rw [hC p q, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    simp only [h1, Finset.sum_neg_distrib]
    rw [hal]
    simp
  have hΔ : ∀ p q, (TauCeti.SmoothForm.hodgeLaplacian o (show 2 + 2 = 4 by norm_num) ν).val x
      ![b p, b q] = -∑ a, sec2 ν x (b a) (b a) (b p) (b q) + (C p q - C q p) := by
    intro p q
    rw [hodgeLap2_frame]
    simp only [hCdef, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hbil := bil_two_inner b ((TauCeti.SmoothForm.hodgeLaplacian o
    (show 2 + 2 = 4 by norm_num) ν).val x) (μ.val x)
  rw [← hbil]
  have e3 : ∑ p, ∑ q, C q p * μc p q = -∑ p, ∑ q, C p q * μc p q := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hμa p q]; ring
  have hT : ∑ p, ∑ q, (∑ c, sec2 ν x (b c) (b c) (b p) (b q)) * μc p q =
      ∑ c, ∑ a, ∑ d, μ.val x ![b a, b d] * sec2 ν x (b c) (b c) (b a) (b d) := by
    simp only [Finset.sum_mul]
    calc _ = ∑ p, ∑ c, ∑ q, sec2 ν x (b c) (b c) (b p) (b q) * μc p q :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ c, ∑ p, ∑ q, sec2 ν x (b c) (b c) (b p) (b q) * μc p q := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ => by simp only [hμc]; ring
  have hsplit : ∀ p q, (-∑ a, sec2 ν x (b a) (b a) (b p) (b q) + (C p q - C q p)) * μc p q =
      -((∑ a, sec2 ν x (b a) (b a) (b p) (b q)) * μc p q) + (C p q * μc p q - C q p * μc p q) := by
    intro p q; ring
  simp only [hΔ]
  calc _ = ∑ p, ∑ q, (-((∑ a, sec2 ν x (b a) (b a) (b p) (b q)) * μc p q) +
        (C p q * μc p q - C q p * μc p q)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hsplit p q
    _ = -∑ p, ∑ q, (∑ a, sec2 ν x (b a) (b a) (b p) (b q)) * μc p q +
        (∑ p, ∑ q, C p q * μc p q - ∑ p, ∑ q, C q p * μc p q) := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [e3, hCsum, hT]; ring

end WedgeW
end Existence
end EinsteinSmallDiameter
