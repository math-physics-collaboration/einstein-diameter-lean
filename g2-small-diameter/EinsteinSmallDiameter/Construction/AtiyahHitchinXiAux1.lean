import EinsteinSmallDiameter.Construction.AHRicciFlat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Helpers for the Killing-field lemmas of `AtiyahHitchinEndCoreY.lean` (pure linear algebra and `I_isometry`)
-/

open scoped InnerProductSpace Manifold ContDiff
open Bundle
namespace EinsteinSmallDiameter.Construction.AHXiAux1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Basis independence of `∑ₐ |B eₐ|²` for a skew `B`. -/
theorem sum_sq_comp_onb (e f : OrthonormalBasis (Fin 4) ℝ V) (B : V →L[ℝ] V)
    (hB : ∀ u v, @inner ℝ V _ (B u) v + @inner ℝ V _ u (B v) = 0) :
    ∑ a, ‖B (f a)‖ ^ 2 = ∑ a, ‖B (e a)‖ ^ 2 := by
  have key : ∀ (e' : OrthonormalBasis (Fin 4) ℝ V) (a : Fin 4),
      ‖B (e' a)‖ ^ 2 = ∑ b, @inner ℝ V _ (B (e b)) (e' a) ^ 2 := fun e' a => by
    rw [← e.sum_sq_norm_inner_right (B (e' a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hB (e b) (e' a)
    rw [Real.norm_eq_abs, sq_abs]
    rw [show @inner ℝ V _ (e b) (B (e' a)) = -@inner ℝ V _ (B (e b)) (e' a) by linarith]
    ring
  calc ∑ a, ‖B (f a)‖ ^ 2 = ∑ a, ∑ b, @inner ℝ V _ (B (e b)) (f a) ^ 2 :=
        Finset.sum_congr rfl fun a _ => key f a
    _ = ∑ b, ∑ a, @inner ℝ V _ (B (e b)) (f a) ^ 2 := Finset.sum_comm
    _ = ∑ b, ‖B (e b)‖ ^ 2 := Finset.sum_congr rfl fun b _ => by
        have := f.sum_sq_norm_inner_left (B (e b))
        simpa only [Real.norm_eq_abs, sq_abs] using this

/-- If `B` is skew and `I₂ = I₁B − BI₁` with `I₁, I₂` isometries of a 4-dimensional space, then `|B|²_HS ≥ 1`. -/
theorem hs_ge_one (e : OrthonormalBasis (Fin 4) ℝ V) (B I₁ I₂ : V →L[ℝ] V)
    (h₁ : ∀ u, ‖I₁ u‖ = ‖u‖) (h₂ : ∀ u, ‖I₂ u‖ = ‖u‖)
    (hB : ∀ u v, @inner ℝ V _ (B u) v + @inner ℝ V _ u (B v) = 0)
    (hd : ∀ u v, @inner ℝ V _ (I₁ (B u)) v + @inner ℝ V _ (I₁ u) (B v) = @inner ℝ V _ (I₂ u) v) :
    1 ≤ ∑ a, ‖B (e a)‖ ^ 2 := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e.toBasis
  let li : V →ₗᵢ[ℝ] V := ⟨(I₁ : V →ₗ[ℝ] V), h₁⟩
  let f : OrthonormalBasis (Fin 4) ℝ V := e.map (li.toLinearIsometryEquiv rfl)
  have hf : ∀ a, f a = I₁ (e a) := fun a => by simp [f, OrthonormalBasis.map_apply, li]
  have hS := sum_sq_comp_onb e f B hB
  have hd' : ∀ u, I₂ u = I₁ (B u) - B (I₁ u) := fun u => by
    refine ext_inner_right ℝ fun v => ?_
    rw [← hd, inner_sub_left]
    have := hB (I₁ u) v
    linarith
  have h4 : ∑ a, @inner ℝ V _ (I₂ (e a)) (I₂ (e a)) = 4 := by
    have : ∀ a, @inner ℝ V _ (I₂ (e a)) (I₂ (e a)) = 1 := fun a => by
      rw [real_inner_self_eq_norm_sq, h₂, e.norm_eq_one]; norm_num
    rw [Finset.sum_congr rfl (fun a _ => this a)]; simp
  have hle : ∑ a, @inner ℝ V _ (I₂ (e a)) (I₂ (e a)) ≤ ∑ a, ‖B (e a)‖ + ∑ a, ‖B (f a)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have e1 : @inner ℝ V _ (I₂ (e a)) (I₂ (e a)) =
        @inner ℝ V _ (I₂ (e a)) (I₁ (B (e a))) - @inner ℝ V _ (I₂ (e a)) (B (f a)) := by
      rw [← inner_sub_right, hf a, ← hd']
    have c1 : @inner ℝ V _ (I₂ (e a)) (I₁ (B (e a))) ≤ ‖B (e a)‖ := by
      calc _ ≤ ‖I₂ (e a)‖ * ‖I₁ (B (e a))‖ := real_inner_le_norm _ _
        _ = ‖B (e a)‖ := by rw [h₂, h₁, e.norm_eq_one]; ring
    have c2 : -@inner ℝ V _ (I₂ (e a)) (B (f a)) ≤ ‖B (f a)‖ := by
      calc _ = @inner ℝ V _ (-I₂ (e a)) (B (f a)) := by rw [inner_neg_left]
        _ ≤ ‖-I₂ (e a)‖ * ‖B (f a)‖ := real_inner_le_norm _ _
        _ = ‖B (f a)‖ := by rw [norm_neg, h₂, e.norm_eq_one]; ring
    linarith
  have s1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun a => ‖B (e a)‖)
  have s2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun a => ‖B (f a)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at s1 s2
  rw [hS] at s2
  set H := ∑ a, ‖B (e a)‖ ^ 2
  set S1 := ∑ a, ‖B (e a)‖
  set S2 := ∑ a, ‖B (f a)‖
  have : 4 ≤ S1 + S2 := by linarith
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  push_cast at s1 s2
  nlinarith [sq_nonneg (S1 - S2)]

open EinsteinSmallDiameter.Construction in
/-- The complex structures `I_i` of the hyperkähler triple are isometries. -/
theorem I_isometry' (AH : AtiyahHitchinData) (i : Fin 3) (y : AH.Y) (u : TangentSpace 𝓘(ℝ, E4) y) :
    ‖AH.I i y u‖ = ‖u‖ := by
  obtain ⟨hs, h0, h1, -, h01⟩ := AHRicciFlat.quat_facts AH y
  have key : ∀ (J : TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y),
      (∀ a b, @inner ℝ _ _ (J a) b = -@inner ℝ _ _ (J b) a) → (∀ v, J (J v) = -v) →
      ∀ u, ‖J u‖ = ‖u‖ := by
    intro J hJs hJ u
    have : @inner ℝ _ _ (J u) (J u) = @inner ℝ _ _ u u := by
      rw [hJs, hJ, inner_neg_left, neg_neg, real_inner_comm]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  fin_cases i
  · exact key _ (hs 0) h0 u
  · exact key _ (hs 1) h1 u
  · have h2 : AH.I 2 y u = -(AH.I 0 y (AH.I 1 y u)) := by rw [h01]; simp
    show ‖AH.I 2 y u‖ = ‖u‖
    rw [h2, norm_neg, key _ (hs 0) h0, key _ (hs 1) h1]

end EinsteinSmallDiameter.Construction.AHXiAux1
