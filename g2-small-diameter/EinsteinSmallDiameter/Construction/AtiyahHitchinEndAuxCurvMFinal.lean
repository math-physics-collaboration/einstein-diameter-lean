import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMBound

/-!
# `coordRm_model` assembled (helper file)

`coordRm_model_aux`: the curvature bound of the model `GTN`, by passing from `GTN` to the closed form `Pc` on `{t > 2}`,
rotating `z` to `(s,0)` with `Mz z` (`NatHyp.coordRm_nat`, invariance `inv_Pc`) and applying `bound_z0` there.
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem isOpen_gt2 : IsOpen {w : C2 | 2 < sqNorm w} := isOpen_lt continuous_const sqNorm_cont

theorem coordRiem_GTN_eq (z : C2) (hz : 2 < sqNorm z) (l k i j : Fin 4) :
    coordRiem GTN z l k i j = coordRiem Pc z l k i j := by
  have hU := isOpen_gt2
  have hfun : ∀ w ∈ {w : C2 | 2 < sqNorm w}, ∀ a b, GTN w a b = Pc w a b := fun w hw a b => GTN_eq_Pc w hw a b
  have hdP : ∀ w ∈ {w : C2 | 2 < sqNorm w}, ∀ i a b, dP GTN w i a b = dP Pc w i a b := by
    intro w hw i a b
    unfold dP
    have : (fun v => GTN v a b) =ᶠ[nhds w] fun v => Pc v a b := by
      filter_upwards [hU.mem_nhds hw] with v hv using hfun v hv a b
    rw [this.fderiv_eq]
  have hGam : ∀ w ∈ {w : C2 | 2 < sqNorm w}, ∀ k i j, coordGamma GTN w k i j = coordGamma Pc w k i j := by
    intro w hw k i j
    have hm : Matrix.of (GTN w) = Matrix.of (Pc w) := by ext a b; exact hfun w hw a b
    simp only [coordGamma, hm, hdP w hw]
  have hev : ∀ l j k, (fun w => coordGamma GTN w l j k) =ᶠ[nhds z] fun w => coordGamma Pc w l j k := by
    intro l j k
    filter_upwards [hU.mem_nhds hz] with w hw using hGam w hw l j k
  unfold coordRiem
  rw [(hev l j k).fderiv_eq, (hev l i k).fderiv_eq]
  simp only [hGam z hz]

theorem coordRm_GTN_eq (z : C2) (hz : 2 < sqNorm z) (x y w : Fin 4 → ℝ) :
    coordRm GTN z x y w = coordRm Pc z x y w := by
  funext l
  simp only [coordRm, coordRiem_GTN_eq z hz]

theorem normSqP_GTN_eq (z : C2) (hz : 2 < sqNorm z) (x : Fin 4 → ℝ) : normSqP GTN z x = normSqP Pc z x := by
  simp only [normSqP, GTN_eq_Pc z hz]

theorem ext_ucoord {a b : C2} (h : ∀ i, ucoord i a = ucoord i b) : a = b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [ucoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  exact Prod.ext (Complex.ext h0 h1) (Complex.ext h2 h3)

theorem Aop_Mz_z {z : C2} (hz : 0 < sqNorm z) : Aop (Mz z) z = z0 (Real.sqrt (sqNorm z)) := by
  apply ext_ucoord
  intro i
  have h := congrFun (uvec_Aop (Mz z) z) i
  rw [Mz_uvec hz] at h
  simp only [uvec] at h
  rw [h]
  fin_cases i <;> simp

theorem normSqP_Pc_rot {z : C2} (hz : 2 < sqNorm z) (x : Fin 4 → ℝ) :
    normSqP Pc z x = normSqP Pc (z0 (Real.sqrt (sqNorm z))) ((Mz z).mulVec x) := by
  have ht : 0 < sqNorm z := by linarith
  have h := (natHyp_Pc z ht).inv z hz x x
  rw [Aop_Mz_z ht] at h
  exact h.symm

theorem normSqP_Pc_nonneg {z : C2} (hz : 2 < sqNorm z) (x : Fin 4 → ℝ) : 0 ≤ normSqP Pc z x := by
  have ht : 0 < sqNorm z := by linarith
  have hs : 2 < Real.sqrt (sqNorm z) ^ 2 := by rw [Real.sq_sqrt ht.le]; exact hz
  rw [normSqP_Pc_rot hz, normSqP_z0 _ hs]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (Gd_pos _ hs a).le (sq_nonneg _)

theorem coordRm_Pc_bound {z : C2} (hz : 2 < sqNorm z) (x y w : Fin 4 → ℝ) :
    normSqP Pc z (coordRm Pc z x y w) ≤
      96 / (sqNorm z - 2) ^ 6 * (normSqP Pc z x * normSqP Pc z y * normSqP Pc z w) := by
  have ht : 0 < sqNorm z := by linarith
  have hs2 : Real.sqrt (sqNorm z) ^ 2 = sqNorm z := Real.sq_sqrt ht.le
  have hs : 2 < Real.sqrt (sqNorm z) ^ 2 := by rw [hs2]; exact hz
  have hN := natHyp_Pc z ht
  have hmem : z ∈ {w : C2 | 2 < sqNorm w} := hz
  have hnat := hN.coordRm_nat hmem x y w
  rw [Aop_Mz_z ht] at hnat
  have hb := bound_z0 (Real.sqrt (sqNorm z)) hs ((Mz z).mulVec x) ((Mz z).mulVec y) ((Mz z).mulVec w)
  rw [hnat, hs2] at hb
  rw [normSqP_Pc_rot hz (coordRm Pc z x y w), normSqP_Pc_rot hz x, normSqP_Pc_rot hz y, normSqP_Pc_rot hz w]
  exact hb

/-- C2 (assembled). -/
theorem coordRm_model_aux : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
    Real.sqrt (normSqP GTN z (coordRm GTN z x y w)) ≤
      C * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP GTN z x) * Real.sqrt (normSqP GTN z y) *
        Real.sqrt (normSqP GTN z w) := by
  refine ⟨Real.sqrt 6144, fun z hz4 x y w => ?_⟩
  have hz : 2 < sqNorm z := by linarith
  have ht0 : 0 < sqNorm z := by linarith
  rw [coordRm_GTN_eq z hz, normSqP_GTN_eq z hz, normSqP_GTN_eq z hz, normSqP_GTN_eq z hz, normSqP_GTN_eq z hz]
  set t := sqNorm z with htdef
  have hNx := normSqP_Pc_nonneg hz x
  have hNy := normSqP_Pc_nonneg hz y
  have hNw := normSqP_Pc_nonneg hz w
  have hr : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht0.le]; norm_num
  have h1 : 96 / (t - 2) ^ 6 ≤ 6144 * ((t ^ 3)⁻¹) ^ 2 := by
    have h2 : (t / 2) ^ 6 ≤ (t - 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h3 : 0 < (t / 2) ^ 6 := by positivity
    have hne : t ≠ 0 := ht0.ne'
    calc 96 / (t - 2) ^ 6 ≤ 96 / (t / 2) ^ 6 := div_le_div_of_nonneg_left (by norm_num) h3 h2
      _ = 6144 * ((t ^ 3)⁻¹) ^ 2 := by field_simp; ring
  have hP : 0 ≤ normSqP Pc z x * normSqP Pc z y * normSqP Pc z w := by positivity
  have hmain := (coordRm_Pc_bound hz x y w).trans (mul_le_mul_of_nonneg_right h1 hP)
  rw [hr]
  refine Real.sqrt_le_iff.2 ⟨?_, ?_⟩
  · have : 0 ≤ (t ^ 3)⁻¹ := by positivity
    positivity
  · calc normSqP Pc z (coordRm Pc z x y w) ≤ _ := hmain
      _ = (Real.sqrt 6144) ^ 2 * ((t ^ 3)⁻¹) ^ 2 * (Real.sqrt (normSqP Pc z x)) ^ 2 *
          (Real.sqrt (normSqP Pc z y)) ^ 2 * (Real.sqrt (normSqP Pc z w)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hNx, Real.sq_sqrt hNy, Real.sq_sqrt hNw]; ring
      _ = _ := by ring

end EinsteinSmallDiameter.Construction.AHEndAux
