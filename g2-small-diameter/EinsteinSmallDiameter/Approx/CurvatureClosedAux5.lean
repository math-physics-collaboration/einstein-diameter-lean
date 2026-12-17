import EinsteinSmallDiameter.Approx.CurvatureClosedAux4b

/-!
# S1: `d(−⋆⊥df + 2m̃ f κ) = −(Δ⊥f) e⁴⁵⁶` for a base function `f`

Evaluation on a triple of vectors with the Leibniz formula `D4.extDeriv_wedge2_apply`; second derivatives of a base function
vanish in the non-base directions by symmetry of the second derivative (`fd2_base`).
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Curv.CS

lemma apply_eq_sum_single (φ : E6 →L[ℝ] ℝ) (x : E6) :
    φ x = ∑ j : Fin 6, x j * φ (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 6) ℝ).sum_repr x]
  simp [map_sum, mul_comm]

variable (f : H → ℝ)

lemma contDiff_dirD (hf : ContDiff ℝ ∞ (f ∘ toE6.symm)) (j : Fin 6) : ContDiff ℝ ∞ (fun w => dirD f j w) := by
  unfold dirD
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma fd_base (hb : IsBaseFn f) (w x : E6) :
    fderiv ℝ (f ∘ toE6.symm) w x = x 3 * dirD f 3 w + x 4 * dirD f 4 w := by
  rw [apply_eq_sum_single]
  have h : ∀ j : Fin 6, j ≠ 3 → j ≠ 4 → x j * fderiv ℝ (f ∘ toE6.symm) w (EuclideanSpace.single j (1 : ℝ)) = 0 :=
    fun j h3 h4 => by
      have := hb w j h3 h4
      unfold dirD at this
      rw [this, mul_zero]
  rw [Fin.sum_univ_six]
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 5 (by decide) (by decide)]
  simp [dirD]

lemma fd2_base (hf : ContDiff ℝ ∞ (f ∘ toE6.symm)) (hb : IsBaseFn f) (i : Fin 6) (hi : i = 3 ∨ i = 4) (z u : E6) :
    fderiv ℝ (fun w => dirD f i w) z u =
      u 3 * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single 3 (1 : ℝ)) +
      u 4 * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single 4 (1 : ℝ)) := by
  rw [apply_eq_sum_single]
  have hsym := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have h : ∀ j : Fin 6, j ≠ 3 → j ≠ 4 →
      u j * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    intro j h3 h4
    have e1 : fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (f ∘ toE6.symm)) z (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
      unfold dirD
      have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ toE6.symm)) z :=
        ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e2 : fderiv ℝ (fun w => dirD f j w) z (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (f ∘ toE6.symm)) z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      unfold dirD
      have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ toE6.symm)) z :=
        ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e3 : (fun w => dirD f j w) = fun _ => 0 := funext fun w => hb w j h3 h4
    rw [e1, hsym, ← e2, e3]
    simp
  rw [Fin.sum_univ_six]
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 5 (by decide) (by decide)]
  simp


lemma wedge2_apply (u v : E6 →L[ℝ] ℝ) (a b : E6) : wedge2 u v ![a, b] = u a * v b - u b * v a := by
  simp [wedge2, al1]

lemma wedge2_smul_left (c : ℝ) (u v : E6 →L[ℝ] ℝ) : wedge2 (c • u) v = c • wedge2 u v := by
  apply ContinuousAlternatingMap.ext; intro x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, wedge2_apply]; simp [wedge2_apply]; ring

lemma dHf_frame (P : Params) (hb : IsBaseFn f) (w : E6) :
    dH f (toE6.symm w) (frameVec P (toE6.symm w) 3) = dirD f 3 w / P.L2 ∧
    dH f (toE6.symm w) (frameVec P (toE6.symm w) 4) = dirD f 4 w / P.L3 ∧
    dH f (toE6.symm w) (frameVec P (toE6.symm w) 5) = 0 := by
  have h : ∀ x : E6, dH f (toE6.symm w) x = x 3 * dirD f 3 w + x 4 * dirD f 4 w := by
    intro x; simp only [dH, Equiv.apply_symm_apply]; exact fd_base f hb w x
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; simp [frameVec]; ring
  · rw [h]; simp [frameVec]; ring
  · rw [h]; simp [frameVec]

/-- **(S1)** For a smooth base function `f`: `d(−⋆_⊥df + 2m̃ fκ) = −(Δ_⊥f) e⁴⁵⁶`. -/
theorem extDeriv_bulk (P : Params) (f : H → ℝ) (hf : ContDiff ℝ ∞ (f ∘ toE6.symm)) (hb : IsBaseFn f) (y : H) :
    extDeriv (fun w : E6 => -starPerp P (toE6.symm w) (dH f (toE6.symm w)) +
      (2 * Scales.mt P * f (toE6.symm w)) • kappa P (toE6.symm w)) (toE6 y) =
      (-lapT P f y) • e456' P y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply]
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hG : (fun w : E6 => -starPerp P (toE6.symm w) (dH f (toE6.symm w)) +
      (2 * Scales.mt P * f (toE6.symm w)) • kappa P (toE6.symm w)) =
      fun w => wedge2 ((-(dirD f 3 w / P.L2)) • eLin P (toE6.symm w) 4) (eLin P (toE6.symm w) 5) +
        wedge2 ((-(dirD f 4 w / P.L3)) • eLin P (toE6.symm w) 5) (eLin P (toE6.symm w) 3) +
        wedge2 ((2 * Scales.mt P * f (toE6.symm w)) • eLin P (toE6.symm w) 1) (eLin P (toE6.symm w) 3) +
        wedge2 ((-(2 * Scales.mt P * f (toE6.symm w))) • eLin P (toE6.symm w) 2) (eLin P (toE6.symm w) 4) := by
    funext w
    apply ContinuousAlternatingMap.ext; intro x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    obtain ⟨d3, d4, d5⟩ := dHf_frame f P hb w
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, starPerp, kappa, ContinuousAlternatingMap.sub_apply, e2, d3, d4, d5,
      wedge2_apply, wedge2_smul_left, smul_eq_mul]
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have sA1 : ContDiff ℝ ∞ (fun w => dirD f 3 w) := contDiff_dirD f hf 3
  have sA2 : ContDiff ℝ ∞ (fun w => dirD f 4 w) := contDiff_dirD f hf 4
  have sF : ContDiff ℝ ∞ (fun w => f (toE6.symm w)) := hf
  have sE : ∀ i : Fin 6, ContDiff ℝ ∞ (fun w : E6 => eLin P (toE6.symm w) i) := fun i => contDiff_eLin P i
  have dT : ∀ (c : E6 → ℝ) (hc : ContDiff ℝ ∞ c) (i j : Fin 6),
      DifferentiableAt ℝ (fun w : E6 => wedge2 (c w • eLin P (toE6.symm w) i) (eLin P (toE6.symm w) j)) z :=
    fun c hc i j => (contDiffAt_wedge2 (hc.contDiffAt.smul (sE i).contDiffAt) (sE j).contDiffAt).differentiableAt (by simp)
  have c1 : ContDiff ℝ ∞ (fun w => -(dirD f 3 w / P.L2)) := (sA1.div_const _).neg
  have c2 : ContDiff ℝ ∞ (fun w => -(dirD f 4 w / P.L3)) := (sA2.div_const _).neg
  have c3 : ContDiff ℝ ∞ (fun w => 2 * Scales.mt P * f (toE6.symm w)) := contDiff_const.mul sF
  have c4 : ContDiff ℝ ∞ (fun w => -(2 * Scales.mt P * f (toE6.symm w))) := c3.neg
  rw [hG]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have h12 := (dT _ c1 4 5).fun_add (dT _ c2 5 3)
  have h123 := h12.fun_add (dT _ c3 1 3)
  rw [extDeriv_fun_add h123 (dT _ c4 2 4), extDeriv_fun_add h12 (dT _ c3 1 3),
    extDeriv_fun_add (dT _ c1 4 5) (dT _ c2 5 3)]
  simp only [ContinuousAlternatingMap.add_apply]
  have Ew := fun (c : E6 → ℝ) (hc : ContDiff ℝ ∞ c) (i j : Fin 6) =>
    D4.extDeriv_wedge2_apply (fun w => c w • eLin P (toE6.symm w) i)
      (fun w => eLin P (toE6.symm w) j) z (v 0) (v 1) (v 2)
      ((hc.contDiffAt.smul (sE i).contDiffAt).differentiableAt (by simp))
      ((sE j).contDiffAt.differentiableAt (by simp))
  simp only [Ew _ c1 4 5, Ew _ c2 5 3, Ew _ c3 1 3, Ew _ c4 2 4]
  have fdF : ∀ u, fderiv ℝ (fun w => f (toE6.symm w)) z u = u 3 * dirD f 3 z + u 4 * dirD f 4 z := fun u => fd_base f hb z u
  obtain ⟨D33, hD33⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 3 w) z (EuclideanSpace.single 3 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D34, hD34⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 3 w) z (EuclideanSpace.single 4 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D43, hD43⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 4 w) z (EuclideanSpace.single 3 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D44, hD44⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 4 w) z (EuclideanSpace.single 4 (1 : ℝ)) := ⟨_, rfl⟩
  have fd1 : ∀ u : E6, fderiv ℝ (fun w => dirD f 3 w) z u = u 3 * D33 + u 4 * D34 := by
    intro u; rw [hD33, hD34]; exact fd2_base f hf hb 3 (Or.inl rfl) z u
  have fd2 : ∀ u : E6, fderiv ℝ (fun w => dirD f 4 w) z u = u 3 * D43 + u 4 * D44 := by
    intro u; rw [hD43, hD44]; exact fd2_base f hf hb 4 (Or.inr rfl) z u
  have da1 : DifferentiableAt ℝ (fun w => dirD f 3 w) z := sA1.differentiable (by simp) z
  have da2 : DifferentiableAt ℝ (fun w => dirD f 4 w) z := sA2.differentiable (by simp) z
  have dF : DifferentiableAt ℝ (fun w => f (toE6.symm w)) z := sF.differentiable (by simp) z
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, D4.eLin_mid_apply P 1 (by decide) (by decide),
    D4.eLin_mid_apply P 2 (by decide) (by decide), D4.eLin_mid_apply P 3 (by decide) (by decide),
    D4.eLin_mid_apply P 4 (by decide) (by decide), D4.eLin_five_apply]
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  have dc3 : DifferentiableAt ℝ (fun w => 2 * Scales.mt P * f (toE6.symm w)) z := dF.const_mul _
  have dc4 : DifferentiableAt ℝ (fun w => -(2 * Scales.mt P * f (toE6.symm w))) z := dc3.neg
  simp (disch := first | exact c _ | assumption | fun_prop (disch := assumption)) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_neg, div_eq_mul_inv, fderiv_sub_const, fderiv_const, fderiv_fun_const, fderiv_const_apply,
    fderiv_coord, fdF, fd1, fd2, add_apply, sub_apply, smul_apply, neg_apply, Pi.zero_apply, zero_apply, smul_eq_mul]
  rw [lapT, Equiv.apply_symm_apply, ← hD33, ← hD44]
  simp only [D4.eLin_mid_apply P 3 (by decide) (by decide), D4.eLin_mid_apply P 4 (by decide) (by decide),
    D4.eLin_five_apply, e456', D4.e3_apply, ContinuousAlternatingMap.smul_apply, Equiv.apply_symm_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Scales.mt]
  field_simp
  ring

end CD
end Curv
end Approx
end EinsteinSmallDiameter
