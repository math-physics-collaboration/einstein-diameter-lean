import EinsteinSmallDiameter.Approx.CurvatureClosedAux4

/-!
# Coframe algebra for the closedness sub-lemmas

Values and derivatives of the scaled coframe `eLin`, the Leibniz formula for `d(e^a ∧ e^b)` on a triple, and
`extDeriv_F0'` (S5: `dF₀ = −10 m̃² ReΩ₀`).
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace D4
open Construction Nil ContinuousAlternatingMap Curv.CS Curv.CD

lemma eLin_zero_apply (P : Params) (z b : E6) :
    eLin P (toE6.symm z) 0 b = P.LT * (b 0 - z 1 * b 2 - z 3 * b 4) := by
  simp [eLin, etaLin_zero_apply]

lemma eLin_five_apply (P : Params) (z b : E6) :
    eLin P (toE6.symm z) 5 b = P.LT * (b 5 - z 1 * b 4 - z 2 * b 3) := by
  simp [eLin, etaLin_five_apply]

lemma eLin_mid_apply (P : Params) (i : Fin 6) (h0 : i ≠ 0) (h5 : i ≠ 5) (y : H) (b : E6) :
    eLin P y i b = (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) * b i := by
  simp [eLin, etaLin_mid_apply i h0 h5, dy]

lemma fderiv_eLin_zero (P : Params) (z a b : E6) :
    fderiv ℝ (fun z : E6 => eLin P (toE6.symm z) 0 b) z a = P.LT * (-(a 1 * b 2) - a 3 * b 4) := by
  have e : (fun z : E6 => eLin P (toE6.symm z) 0 b) = fun z : E6 => P.LT * etaLin (toE6.symm z) 0 b := by
    funext z; simp [eLin]
  rw [e, fderiv_const_mul ((differentiable_etaLin 0 · |>.clm_apply (differentiableAt_const b)) z)]
  simp [fderiv_zero]

lemma fderiv_eLin_five (P : Params) (z a b : E6) :
    fderiv ℝ (fun z : E6 => eLin P (toE6.symm z) 5 b) z a = P.LT * (-(a 1 * b 4) - a 2 * b 3) := by
  have e : (fun z : E6 => eLin P (toE6.symm z) 5 b) = fun z : E6 => P.LT * etaLin (toE6.symm z) 5 b := by
    funext z; simp [eLin]
  rw [e, fderiv_const_mul ((differentiable_etaLin 5 · |>.clm_apply (differentiableAt_const b)) z)]
  simp [fderiv_five]

lemma fderiv_eLin_mid (P : Params) (i : Fin 6) (h0 : i ≠ 0) (h5 : i ≠ 5) (z a b : E6) :
    fderiv ℝ (fun z : E6 => eLin P (toE6.symm z) i b) z a = 0 := by
  have e : (fun z : E6 => eLin P (toE6.symm z) i b) = fun _ => (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) * b i := by
    funext z; exact eLin_mid_apply P i h0 h5 _ b
  rw [e]; simp

lemma differentiableAt_eLin (P : Params) (i : Fin 6) (z : E6) :
    DifferentiableAt ℝ (fun w : E6 => eLin P (toE6.symm w) i) z :=
  ((contDiff_eLin P i).differentiable (by simp)) z

lemma extDeriv_e2_apply (P : Params) (a b : Fin 6) (z u v w : E6) :
    extDeriv (fun z => e2 P (toE6.symm z) a b) z ![u, v, w] =
      ((fderiv ℝ (fun z => eLin P (toE6.symm z) a v) z u - fderiv ℝ (fun z => eLin P (toE6.symm z) a u) z v) * eLin P (toE6.symm z) b w
        - (fderiv ℝ (fun z => eLin P (toE6.symm z) a w) z u - fderiv ℝ (fun z => eLin P (toE6.symm z) a u) z w) * eLin P (toE6.symm z) b v
        + (fderiv ℝ (fun z => eLin P (toE6.symm z) a w) z v - fderiv ℝ (fun z => eLin P (toE6.symm z) a v) z w) * eLin P (toE6.symm z) b u)
      - (eLin P (toE6.symm z) a u * (fderiv ℝ (fun z => eLin P (toE6.symm z) b w) z v - fderiv ℝ (fun z => eLin P (toE6.symm z) b v) z w)
        - eLin P (toE6.symm z) a v * (fderiv ℝ (fun z => eLin P (toE6.symm z) b w) z u - fderiv ℝ (fun z => eLin P (toE6.symm z) b u) z w)
        + eLin P (toE6.symm z) a w * (fderiv ℝ (fun z => eLin P (toE6.symm z) b v) z u - fderiv ℝ (fun z => eLin P (toE6.symm z) b u) z v)) :=
  extDeriv_wedge2_apply (fun z => eLin P (toE6.symm z) a) (fun z => eLin P (toE6.symm z) b) z u v w
    (differentiableAt_eLin P a z) (differentiableAt_eLin P b z)


lemma e2_apply (P : Params) (y : H) (a b : Fin 6) (v w : E6) :
    e2 P y a b ![v, w] = eLin P y a v * eLin P y b w - eLin P y a w * eLin P y b v := by
  simp [e2, wedge2, al1]

lemma e3_apply (P : Params) (y : H) (a b c : Fin 6) (u v w : E6) :
    Curv.CD.e3 P y a b c ![u, v, w] =
      eLin P y a u * (eLin P y b v * eLin P y c w - eLin P y b w * eLin P y c v)
      - eLin P y a v * (eLin P y b u * eLin P y c w - eLin P y b w * eLin P y c u)
      + eLin P y a w * (eLin P y b u * eLin P y c v - eLin P y b v * eLin P y c u) := by
  rw [Curv.CD.e3, wedge12_apply]
  simp only [e2_apply, al1, ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one]

/-- **(S5)** `dF₀ = −10m̃² ReΩ₀` (`F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)`): the coframe equations `de¹ = −(L_T/L₂L₃)(e²³+e⁴⁵)`,
`de⁶ = −(L_T/L₂L₃)(e²⁵+e³⁴)`, evaluated on a triple of vectors. -/
theorem extDeriv_F0' (P : Params) (y : H) :
    extDeriv (fun w : E6 => F0 P (toE6.symm w)) (toE6 y) = (-(10 * Scales.mt P ^ 2)) • reO0 P y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply]
  have hd : ∀ a b : Fin 6, DifferentiableAt ℝ (fun w : E6 => e2 P (toE6.symm w) a b) z :=
    fun a b => (contDiffAt_e2 P a b z).differentiableAt (by simp)
  have hF : (fun w : E6 => F0 P (toE6.symm w)) = Scales.mt P • ((5 : ℝ) • (fun w : E6 => e2 P (toE6.symm w) 0 5)
      - (3 : ℝ) • (fun w : E6 => e2 P (toE6.symm w) 1 3) + (3 : ℝ) • (fun w : E6 => e2 P (toE6.symm w) 2 4)) := by
    funext w; rfl
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  rw [hF, TauCeti.extDeriv_smul_field, extDeriv_add (((hd 0 5).const_smul (5:ℝ)).sub ((hd 1 3).const_smul (3:ℝ)))
    ((hd 2 4).const_smul (3:ℝ)), TauCeti.extDeriv_sub ((hd 0 5).const_smul (5:ℝ)) ((hd 1 3).const_smul (3:ℝ)),
    TauCeti.extDeriv_smul_field, TauCeti.extDeriv_smul_field, TauCeti.extDeriv_smul_field]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, extDeriv_e2_apply, smul_eq_mul]
  simp only [reO0, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, e3_apply, smul_eq_mul]
  simp only [fderiv_eLin_zero, fderiv_eLin_five, fderiv_eLin_mid P 1 (by decide) (by decide),
    fderiv_eLin_mid P 2 (by decide) (by decide), fderiv_eLin_mid P 3 (by decide) (by decide),
    fderiv_eLin_mid P 4 (by decide) (by decide)]
  simp only [eLin_zero_apply, eLin_five_apply, eLin_mid_apply P 1 (by decide) (by decide),
    eLin_mid_apply P 2 (by decide) (by decide), eLin_mid_apply P 3 (by decide) (by decide),
    eLin_mid_apply P 4 (by decide) (by decide)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, Scales.mt]
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  field_simp
  ring

end D4
end Curv
end Approx
end EinsteinSmallDiameter
