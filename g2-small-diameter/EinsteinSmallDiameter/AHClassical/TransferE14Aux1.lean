import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Lemma E14, linear algebra: the handedness `T₀T₁ = −T₂` in an arbitrary basis

For a basis `f` of a finite-dimensional real inner product space with Gram matrix `G` and
`A_k = (⟨T_k f_a, f_d⟩)`, the identity
`det G · ⟨(T₀T₁ + T₂) f_a, f_d⟩ = (A₁ · adj G · A₀ + det G · A₂)_{ad}`
holds without any inverse. The right side is a polynomial in the entries of `G` and `A_k`, which is what makes
the handedness a closed condition on a manifold (`TransferE14Aux2`).
-/

namespace EinsteinSmallDiameter.AHClassical.TransferE14Aux1

open Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `(⟨T f_i, f_j⟩)` of an operator in a family `f`. -/
noncomputable def opMat (T : V →L[ℝ] V) (f : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ @inner ℝ V _ (T (f i)) (f j)

/-- The inverse-free expression whose vanishing is the handedness. -/
noncomputable def handMat (G A₀ A₁ A₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A₁ * adjugate G * A₀ + G.det • A₂

theorem key (f : Module.Basis ι ℝ V) (T₀ T₁ T₂ : V →L[ℝ] V) (a d : ι) :
    (Matrix.gram ℝ (⇑f)).det * @inner ℝ V _ ((T₀.comp T₁ + T₂) (f a)) (f d) =
      handMat (Matrix.gram ℝ (⇑f)) (opMat T₀ f) (opMat T₁ f) (opMat T₂ f) a d := by
  set G := Matrix.gram ℝ (⇑f)
  set x := T₁ (f a)
  set c : ι → ℝ := ⇑(f.repr x)
  have hx : x = ∑ i, c i • f i := (f.sum_repr x).symm
  -- `c ᵥ* G = A₁ a`
  have h1 : Matrix.vecMul c G = fun e ↦ opMat T₁ f a e := by
    funext e
    simp only [Matrix.vecMul, dotProduct, G, Matrix.gram_apply, opMat, Matrix.of_apply]
    change _ = @inner ℝ V _ x (f e)
    conv_rhs => rw [hx]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have h2 : G.det • c = Matrix.vecMul (fun e ↦ opMat T₁ f a e) (adjugate G) := by
    rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h3 : @inner ℝ V _ (T₀ x) (f d) = ∑ i, c i * opMat T₀ f i d := by
    conv_lhs => rw [hx]
    rw [map_sum, sum_inner]
    simp only [map_smul, real_inner_smul_left, opMat, Matrix.of_apply]
  have h4 : ∀ i, G.det * c i = Matrix.vecMul (fun e ↦ opMat T₁ f a e) (adjugate G) i := by
    intro i
    have := congrFun h2 i
    simpa using this
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    inner_add_left]
  rw [h3, mul_add, Finset.mul_sum]
  simp only [← mul_assoc, h4]
  simp only [handMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, opMat, Matrix.of_apply]

/-- The handedness from the vanishing of `handMat` (the Gram matrix of a basis is invertible). -/
theorem comp_eq_neg_of_handMat (f : Module.Basis ι ℝ V) (T₀ T₁ T₂ : V →L[ℝ] V)
    (h : handMat (Matrix.gram ℝ (⇑f)) (opMat T₀ f) (opMat T₁ f) (opMat T₂ f) = 0) :
    T₀.comp T₁ = -T₂ := by
  have hdet : (Matrix.gram ℝ (⇑f)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr f.linearIndependent
  have hS : T₀.comp T₁ + T₂ = 0 := by
    apply ContinuousLinearMap.coe_injective
    refine f.ext fun a ↦ ?_
    refine InnerProductSpace.ext_inner_right_basis f fun d ↦ ?_
    have hk := key f T₀ T₁ T₂ a d
    rw [h, Matrix.zero_apply] at hk
    have := (mul_eq_zero.mp hk).resolve_left hdet
    simpa using this
  exact eq_neg_of_add_eq_zero_left hS

/-- The vanishing of `handMat` from the handedness. -/
theorem handMat_eq_zero (f : Module.Basis ι ℝ V) (T₀ T₁ T₂ : V →L[ℝ] V) (h : T₀.comp T₁ = -T₂) :
    handMat (Matrix.gram ℝ (⇑f)) (opMat T₀ f) (opMat T₁ f) (opMat T₂ f) = 0 := by
  ext a d
  rw [← key f T₀ T₁ T₂ a d, h]
  simp

end EinsteinSmallDiameter.AHClassical.TransferE14Aux1
