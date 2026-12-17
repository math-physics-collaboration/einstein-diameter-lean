import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# `exists_L2phi`, abstract part

Two soft functional-analytic facts used by the assembly of `exists_L2phi'`
(`SolvInstL2Aux2.lean`): extension of a bounded coercive bilinear form from a dense subspace
(`exists_bilin_extension`), and the Hilbert space of a coercive bilinear form
(`exists_hilbert_of_coercive_bilin`). Both proved.
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvL2


/-- Type synonym carrying the new inner product in `exists_hilbert_of_coercive_bilin`. -/
def Syn (H : Type) : Type := H
instance (H : Type) [AddCommGroup H] : AddCommGroup (Syn H) := ‹AddCommGroup H›
instance (H : Type) [AddCommGroup H] [Module ℝ H] : Module ℝ (Syn H) := ‹Module ℝ H›
/-- Underlying element. -/
def Syn.val {H : Type} (u : Syn H) : H := u
theorem Syn.val_add {H : Type} [AddCommGroup H] (u v : Syn H) : (u + v).val = u.val + v.val := rfl
theorem Syn.val_smul {H : Type} [AddCommGroup H] [Module ℝ H] (r : ℝ) (u : Syn H) :
    (r • u).val = r • u.val := rfl
theorem Syn.val_zero {H : Type} [AddCommGroup H] : (0 : Syn H).val = 0 := rfl

/-- **Proved (abstract).** A continuous symmetric coercive bilinear form `B` on a real Hilbert space
`H` is the inner product of an equivalent Hilbert structure: there are a Hilbert space `L` and a
continuous linear equivalence `e : H ≃L L` with `⟪e u, e v⟫ = B u v`. -/
theorem exists_hilbert_of_coercive_bilin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ B u u) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℝ L) (_ : CompleteSpace L)
      (e : H ≃L[ℝ] L), ∀ u v, ⟪e u, e v⟫ = B u v := by
  have hpos : ∀ u : H, 0 ≤ B u u := fun u => (by positivity : 0 ≤ c * ‖u‖ ^ 2).trans (hB u)
  let core : InnerProductSpace.Core ℝ (Syn H) :=
    { inner := fun u v => B u.val v.val
      conj_inner_symm := fun u v => by simpa using hsymm _ _
      re_inner_nonneg := fun u => by simpa using hpos u.val
      add_left := fun u v w => by
        show B (u + v).val w.val = B u.val w.val + B v.val w.val
        rw [Syn.val_add, map_add]; rfl
      smul_left := fun u v r => by
        show B (r • u).val v.val = r * B u.val v.val
        rw [Syn.val_smul, map_smul]; rfl
      definite := fun u hu => by
        have h := hB u.val
        have h0 : B u.val u.val = 0 := hu
        have : ‖u.val‖ ^ 2 ≤ 0 := by nlinarith
        have : u.val = 0 := by simpa using this
        exact this }
  let : NormedAddCommGroup (Syn H) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (Syn H) := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : Syn H, ⟪x, y⟫ = B x.val y.val := fun x y => rfl
  have hn : ∀ x : Syn H, ‖x‖ ^ 2 = B x.val x.val := fun x => by
    rw [← real_inner_self_eq_norm_sq, hin]
  have hnB : ∀ u : H, B u u ≤ ‖B‖ * ‖u‖ ^ 2 := fun u => by
    calc B u u ≤ ‖B u u‖ := le_abs_self _
      _ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
      _ ≤ ‖B‖ * ‖u‖ * ‖u‖ := by gcongr; exact B.le_opNorm u
      _ = ‖B‖ * ‖u‖ ^ 2 := by ring
  let f : H →ₗ[ℝ] Syn H := { toFun := fun u => (u : Syn H), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let g : Syn H →ₗ[ℝ] H := { toFun := fun u => u.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hf : ∀ u : H, ‖f u‖ ≤ Real.sqrt ‖B‖ * ‖u‖ := fun u => by
    have h1 : ‖f u‖ ^ 2 ≤ (Real.sqrt ‖B‖ * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg B), hn]; exact hnB u
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  have hg : ∀ u : Syn H, ‖g u‖ ≤ (Real.sqrt c)⁻¹ * ‖u‖ := fun u => by
    have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    have h1 : ‖g u‖ ^ 2 ≤ ((Real.sqrt c)⁻¹ * ‖u‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, hn, ← div_eq_inv_mul, le_div_iff₀ hc]
      have := hB (g u)
      calc ‖g u‖ ^ 2 * c = c * ‖g u‖ ^ 2 := by ring
        _ ≤ _ := this
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  let e : H ≃L[ℝ] Syn H :=
    { f with
      continuous_toFun := (f.mkContinuous _ hf).continuous
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_invFun := (g.mkContinuous _ hg).continuous }
  have hcomp : CompleteSpace (Syn H) := (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance
  exact ⟨Syn H, inferInstance, inferInstance, hcomp, e, fun u v => rfl⟩



/-- **Proved (abstract).** Let `J : W → H` be a linear map with dense range into a Banach space and
`b` a symmetric bilinear form on `W` with `c‖Jw‖² ≤ b w w ≤ C‖Jw‖²` (`c ≥ 0`). Then `b` extends
uniquely to a continuous symmetric bilinear form `B` on `H` with `B (Jw) (Jw') = b w w'` and
`c‖u‖² ≤ B u u`. (Cauchy–Schwarz for the semidefinite `b` gives the bound used by
`LinearMap.extendOfNorm`, applied twice.) -/
theorem exists_bilin_extension {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {W : Type*} [AddCommGroup W] [Module ℝ W] (J : W →ₗ[ℝ] H)
    (hJ : DenseRange J) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hsymm : ∀ w w', b w w' = b w' w) {c C : ℝ}
    (hc : 0 ≤ c) (hlow : ∀ w, c * ‖J w‖ ^ 2 ≤ b w w) (hup : ∀ w, b w w ≤ C * ‖J w‖ ^ 2) :
    ∃ B : H →L[ℝ] H →L[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ u, c * ‖u‖ ^ 2 ≤ B u u) ∧
      ∀ w w', B (J w) (J w') = b w w' := by
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hup' : ∀ w, b w w ≤ K * ‖J w‖ ^ 2 := fun w =>
    (hup w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpos : ∀ w, 0 ≤ b w w := fun w =>
    (mul_nonneg hc (by positivity)).trans (hlow w)
  have hisymm : b.IsSymm := ⟨fun w w' => by simpa using (hsymm w' w).symm⟩
  have hcs : ∀ w w', ‖b w w'‖ ≤ (K * ‖J w‖) * ‖J w'‖ := fun w w' => by
    have h1 := LinearMap.BilinForm.apply_sq_le_of_symm b hpos hisymm w w'
    have h2 : (b w w') ^ 2 ≤ ((K * ‖J w‖) * ‖J w'‖) ^ 2 := by
      calc (b w w') ^ 2 ≤ b w w * b w' w' := h1
        _ ≤ (K * ‖J w‖ ^ 2) * (K * ‖J w'‖ ^ 2) :=
          mul_le_mul (hup' w) (hup' w') (hpos _) (by positivity)
        _ = ((K * ‖J w‖) * ‖J w'‖) ^ 2 := by ring
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs])
  -- first extension: for fixed `w`, a functional on `H`
  let ℓ : W → (H →L[ℝ] ℝ) := fun w => (b w).extendOfNorm J
  have hℓ_eq : ∀ w w', ℓ w (J w') = b w w' := fun w w' =>
    LinearMap.extendOfNorm_eq hJ ⟨K * ‖J w‖, fun x => by simpa using hcs w x⟩ w'
  have hℓ_norm : ∀ w, ‖ℓ w‖ ≤ K * ‖J w‖ := fun w =>
    LinearMap.opNorm_extendOfNorm_le hJ (by positivity) (fun x => by simpa using hcs w x)
  have hℓ_add : ∀ w1 w2, ℓ (w1 + w2) = ℓ w1 + ℓ w2 := fun w1 w2 =>
    LinearMap.extendOfNorm_unique hJ (K * ‖J (w1 + w2)‖) (fun x => by simpa using hcs (w1 + w2) x)
      (ℓ w1 + ℓ w2) (by ext w'; simp [hℓ_eq])
  have hℓ_smul : ∀ (r : ℝ) w, ℓ (r • w) = r • ℓ w := fun r w =>
    LinearMap.extendOfNorm_unique hJ (K * ‖J (r • w)‖) (fun x => by simpa using hcs (r • w) x)
      (r • ℓ w) (by ext w'; simp [hℓ_eq])
  let A : W →ₗ[ℝ] (H →L[ℝ] ℝ) :=
    { toFun := ℓ
      map_add' := hℓ_add
      map_smul' := hℓ_smul }
  let B : H →L[ℝ] H →L[ℝ] ℝ := A.extendOfNorm J
  have hB_eq : ∀ w, B (J w) = ℓ w := fun w =>
    LinearMap.extendOfNorm_eq (f := A) hJ ⟨K, fun x => hℓ_norm x⟩ w
  have hBJ : ∀ w w', B (J w) (J w') = b w w' := fun w w' => by rw [hB_eq, hℓ_eq]
  refine ⟨B, ?_, ?_, hBJ⟩
  · -- symmetry
    intro u v
    refine hJ.induction_on₂ (p := fun u v => B u v = B v u) ?_ ?_ u v
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro w w'
      rw [hBJ, hBJ, hsymm]
  · intro u
    refine hJ.induction_on (p := fun u => c * ‖u‖ ^ 2 ≤ B u u) u ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro w
      rw [hBJ]; exact hlow w


end SolvL2
end Existence
end EinsteinSmallDiameter
