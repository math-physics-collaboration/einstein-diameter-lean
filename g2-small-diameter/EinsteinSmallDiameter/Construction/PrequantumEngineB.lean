import EinsteinSmallDiameter.Construction.PrequantumEngine

/-!
# Lemma B of the engine, staged
`generator_lifts_exist'` (exact statement of the lemma `generator_lifts_exist` of `PrequantumEngine.lean`) is proved
from two analytic lemmas (`lifts_normalised_relators`, the holonomy statement) and formal lemmas (rotation
diffeomorphisms, scaling of the lifts, exponent sums).
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- Exponent sums: `Eexp j k` is the sum of the exponents of the letters `k` in `relWord j`. -/
theorem engineB_Eexp_eq (j : Fin 30) (k : Fin 8) :
    Eexp j k = (((relWord j).filter fun x => x.1 = k).map fun x => x.2).sum := by
  fin_cases j <;> fin_cases k <;> decide


variable {gs : ℝ} {F' : Form2}

/-- The rotation `rot t` as a diffeomorphism of the total space. -/
def engineB_rotDiff (D : TrivDatum gs F') (t : ℝ) : TotDiff D where
  toEquiv :=
    { toFun := D.rot t
      invFun := D.rot (-t)
      left_inv := fun p => by rw [← D.rot_add]; simp [D.rot_zero]
      right_inv := fun p => by rw [← D.rot_add]; simp [D.rot_zero] }
  contMDiff_toFun := D.rot_smooth t
  contMDiff_invFun := D.rot_smooth (-t)

@[simp] theorem engineB_rotDiff_apply (D : TrivDatum gs F') (t : ℝ) (p : D.P) :
    engineB_rotDiff D t p = D.rot t p := rfl

theorem engineB_rotDiff_add (D : TrivDatum gs F') (a b : ℝ) :
    engineB_rotDiff D (a + b) = engineB_rotDiff D a * engineB_rotDiff D b := by
  ext p
  exact D.rot_add a b p

theorem engineB_rotDiff_zero (D : TrivDatum gs F') : engineB_rotDiff D 0 = 1 := by
  ext p
  exact D.rot_zero p

theorem engineB_rot_two_pi_int (D : TrivDatum gs F') (n : ℤ) (p : D.P) :
    D.rot (2 * Real.pi * n) p = p := by
  induction n using Int.induction_on with
  | zero => simp [D.rot_zero]
  | succ i ih =>
    have : 2 * Real.pi * ((i : ℤ) + 1 : ℤ) = 2 * Real.pi * i + 2 * Real.pi := by push_cast; ring
    rw [this, D.rot_add, D.rot_two_pi]
    simpa using ih
  | pred i ih =>
    have : 2 * Real.pi * (-(i : ℤ) - 1 : ℤ) + 2 * Real.pi = 2 * Real.pi * (-(i : ℤ) : ℤ) := by push_cast; ring
    have h2 := D.rot_add (2 * Real.pi * (-(i : ℤ) - 1 : ℤ)) (2 * Real.pi) p
    rw [this, D.rot_two_pi] at h2
    simp only [Int.cast_neg, Int.cast_natCast] at ih h2 ⊢
    rw [ih] at h2
    exact h2.symm

theorem engineB_rotDiff_mem (D : TrivDatum gs F') (t : ℝ) : engineB_rotDiff D t ∈ ThetaLifts D := by
  refine ⟨?_, fun s p => ?_, 1, fun p => ?_⟩
  · rw [TauCeti.SmoothForm.mem_diffeomorphStabilizer]
    exact D.θ_rot t
  · show D.rot t (D.rot s p) = D.rot s (D.rot t p)
    rw [← D.rot_add, ← D.rot_add, add_comm]
  · show D.proj (D.rot t p) = _
    rw [D.proj_rot]; rfl


theorem engineB_rot_comm (D : TrivDatum gs F') {f : TotDiff D} (hf : f ∈ ThetaLifts D) (t : ℝ) :
    Commute (engineB_rotDiff D t) f := by
  ext p
  show D.rot t (f p) = f (D.rot t p)
  exact (hf.2.1 t p).symm

theorem engineB_rotDiff_zpow (D : TrivDatum gs F') (t : ℝ) (e : ℤ) :
    engineB_rotDiff D t ^ e = engineB_rotDiff D (e * t) := by
  induction e using Int.induction_on with
  | zero => simp [engineB_rotDiff_zero]
  | succ i ih =>
    rw [zpow_add_one, ih, ← engineB_rotDiff_add]
    congr 1; push_cast; ring
  | pred i ih =>
    have hinv : (engineB_rotDiff D t)⁻¹ = engineB_rotDiff D (-t) :=
      inv_eq_of_mul_eq_one_right (by rw [← engineB_rotDiff_add, add_neg_cancel, engineB_rotDiff_zero])
    rw [zpow_sub_one, ih, hinv, ← engineB_rotDiff_add]
    congr 1; push_cast; ring

theorem engineB_evalWord_scale (D : TrivDatum gs F') (f : Fin 8 → TotDiff D) (hf : ∀ i, f i ∈ ThetaLifts D)
    (a : Fin 8 → ℝ) (w : List (Fin 8 × ℤ)) :
    evalWord (fun i => engineB_rotDiff D (a i) * f i) w =
      engineB_rotDiff D ((w.map fun x => (x.2 : ℝ) * a x.1).sum) * evalWord f w := by
  induction w with
  | nil => simp [evalWord, engineB_rotDiff_zero]
  | cons x w ih =>
    have ih' := ih
    simp only [evalWord, List.map_cons, List.prod_cons, List.sum_cons] at ih' ⊢
    rw [ih', engineB_rotDiff_add]
    rw [((engineB_rot_comm D (hf x.1) (a x.1)).mul_zpow x.2), engineB_rotDiff_zpow]
    have hc := engineB_rot_comm D ((ThetaLifts D).zpow_mem (hf x.1) x.2)
      ((w.map fun x => (x.2 : ℝ) * a x.1).sum)
    rw [mul_assoc, ← mul_assoc (f x.1 ^ x.2), ← hc.eq]
    simp only [mul_assoc]


theorem engineB_wordsum (t : Fin 8 → ℝ) (j : Fin 30) :
    ((relWord j).map fun x => (x.2 : ℝ) * t x.1).sum = (Er *ᵥ t) j := by
  fin_cases j <;>
    simp [relWord, Er, Eexp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring


end EinsteinSmallDiameter.Construction.PrequantumCert
