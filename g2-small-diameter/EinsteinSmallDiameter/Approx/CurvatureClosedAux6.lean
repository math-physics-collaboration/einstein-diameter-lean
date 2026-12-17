import EinsteinSmallDiameter.Approx.CurvatureClosedAux5

/-!
# S2b: `d𝖻_b = ⋆_X dℓ_b − ⋆_⊥dℓ_b + 2m̃ℓ_bκ`
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Curv.CS

/-- `S(w) = X₄² + X₅²` of the array `b = (2m, 2n)` in the chart. -/
noncomputable def SF (P : Params) (mn : ℤ × ℤ) (w : E6) : ℝ :=
  (P.L2 * (w 3 - 2 * mn.1)) ^ 2 + (P.L3 * (w 4 - 2 * mn.2)) ^ 2

lemma Xc0_eq (P : Params) (mn : ℤ × ℤ) (w : E6) : Xc P mn 0 (toE6.symm w) = P.L2 * (w 3 - 2 * mn.1) := by
  simp [Xc, fa_Xarr0]
lemma Xc1_eq (P : Params) (mn : ℤ × ℤ) (w : E6) : Xc P mn 1 (toE6.symm w) = P.L3 * (w 4 - 2 * mn.2) := by
  simp [Xc, fa_Xarr1]
lemma Xc2_eq (P : Params) (mn : ℤ × ℤ) (w : E6) : Xc P mn 2 (toE6.symm w) =
    P.LT * (w 5 - w 1 * (w 4 - 2 * mn.2) - w 2 * (w 3 - 2 * mn.1)) := by
  simp [Xc, fa_Xarr2]

lemma rhoB_eq_sqrt (P : Params) (mn : ℤ × ℤ) (w : E6) : rhoB P mn (toE6.symm w) = Real.sqrt (SF P mn w) := by
  simp [rhoB, Assembly.Potentials.rhoAx, fa_Xarr0, fa_Xarr1, SF]

lemma logRho_eq (P : Params) (mn : ℤ × ℤ) (w : E6) :
    Real.log (rhoB P mn (toE6.symm w) / (4 * P.LT)) = (1 / 2) * Real.log (SF P mn w / (4 * P.LT) ^ 2) := by
  have hT := P.LT_pos
  have hS : 0 ≤ SF P mn w := by unfold SF; positivity
  have h1 : (Real.sqrt (SF P mn w) / (4 * P.LT)) ^ 2 = SF P mn w / (4 * P.LT) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hS]
  have h2 := Real.log_pow (Real.sqrt (SF P mn w) / (4 * P.LT)) 2
  rw [h1] at h2
  rw [rhoB_eq_sqrt]
  push_cast at h2
  linarith

lemma ellB_eq (P : Params) (mn : ℤ × ℤ) (w : E6) :
    ellB P mn (toE6.symm w) = Scales.ε P * Real.log (SF P mn w / (4 * P.LT) ^ 2) := by
  unfold ellB
  rw [logRho_eq]; ring

lemma bB_eq (P : Params) (mn : ℤ × ℤ) (w x : E6) :
    bB P mn (toE6.symm w) x = (4 * Scales.mt P * Scales.ε P * (1 - (1 / 2) * Real.log (SF P mn w / (4 * P.LT) ^ 2))) *
      (P.L2 * (w 3 - 2 * mn.1) * (P.L2 * x 1) - P.L3 * (w 4 - 2 * mn.2) * (P.L3 * x 2)) := by
  unfold bB
  rw [logRho_eq]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, Xc0_eq, Xc1_eq,
    D4.eLin_mid_apply P 1 (by decide) (by decide), D4.eLin_mid_apply P 2 (by decide) (by decide)]
  simp


lemma dH_Xc0 (P : Params) (mn : ℤ × ℤ) (z x : E6) : dH (Xc P mn 0) (toE6.symm z) x = P.L2 * x 3 := by
  have e : (Xc P mn 0 ∘ toE6.symm) = fun w : E6 => P.L2 * (w 3 - 2 * mn.1) := funext fun w => Xc0_eq P mn w
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  simp only [dH, Equiv.apply_symm_apply, e]
  simp (disch := first | exact c _ | fun_prop) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_const, fderiv_fun_const,
    fderiv_const_apply, fderiv_coord, add_apply, sub_apply, smul_apply, Pi.zero_apply, zero_apply, smul_eq_mul]
  ring

lemma dH_Xc1 (P : Params) (mn : ℤ × ℤ) (z x : E6) : dH (Xc P mn 1) (toE6.symm z) x = P.L3 * x 4 := by
  have e : (Xc P mn 1 ∘ toE6.symm) = fun w : E6 => P.L3 * (w 4 - 2 * mn.2) := funext fun w => Xc1_eq P mn w
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  simp only [dH, Equiv.apply_symm_apply, e]
  simp (disch := first | exact c _ | fun_prop) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_const, fderiv_fun_const,
    fderiv_const_apply, fderiv_coord, add_apply, sub_apply, smul_apply, Pi.zero_apply, zero_apply, smul_eq_mul]
  ring

lemma dH_Xc2 (P : Params) (mn : ℤ × ℤ) (z x : E6) : dH (Xc P mn 2) (toE6.symm z) x =
    P.LT * (x 5 - x 1 * (z 4 - 2 * mn.2) - z 1 * x 4 - x 2 * (z 3 - 2 * mn.1) - z 2 * x 3) := by
  have e : (Xc P mn 2 ∘ toE6.symm) = fun w : E6 =>
      P.LT * (w 5 - w 1 * (w 4 - 2 * mn.2) - w 2 * (w 3 - 2 * mn.1)) := funext fun w => Xc2_eq P mn w
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  simp only [dH, Equiv.apply_symm_apply, e]
  simp (disch := first | exact c _ | fun_prop) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_const, fderiv_fun_const,
    fderiv_const_apply, fderiv_coord, add_apply, sub_apply, smul_apply, Pi.zero_apply, zero_apply, smul_eq_mul]
  ring

/-- `d log(S/c²)` at a point where `S ≠ 0`. -/
lemma fderiv_logS (P : Params) (mn : ℤ × ℤ) (z x : E6) (hS : SF P mn z ≠ 0) :
    fderiv ℝ (fun w : E6 => Real.log (SF P mn w / (4 * P.LT) ^ 2)) z x =
      (SF P mn z / (4 * P.LT) ^ 2)⁻¹ *
        ((2 * (P.L2 * (z 3 - 2 * mn.1)) * (P.L2 * x 3) + 2 * (P.L3 * (z 4 - 2 * mn.2)) * (P.L3 * x 4)) / (4 * P.LT) ^ 2) := by
  have hT := P.LT_pos
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  have hd : DifferentiableAt ℝ (fun w : E6 => SF P mn w / (4 * P.LT) ^ 2) z := by
    unfold SF
    have c3 := c 3
    have c4 := c 4
    fun_prop
  have hne : SF P mn z / (4 * P.LT) ^ 2 ≠ 0 := div_ne_zero hS (by positivity)
  rw [fderiv.log hd hne]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  have e : (fun w : E6 => SF P mn w / (4 * P.LT) ^ 2) = fun w : E6 =>
      ((P.L2 * (w 3 - 2 * mn.1)) ^ 2 + (P.L3 * (w 4 - 2 * mn.2)) ^ 2) / (4 * P.LT) ^ 2 := rfl
  rw [e]
  simp (disch := first | exact c _ | fun_prop) only [div_eq_mul_inv, fderiv_fun_mul, fderiv_fun_add, fderiv_fun_pow,
    fderiv_fun_sub, fderiv_const, fderiv_fun_const, fderiv_const_apply, fderiv_coord, add_apply, sub_apply, smul_apply,
    Pi.zero_apply, zero_apply, smul_eq_mul]
  simp
  ring


lemma dH_ellB (P : Params) (mn : ℤ × ℤ) (z x : E6) (hS : SF P mn z ≠ 0) :
    dH (ellB P mn) (toE6.symm z) x = Scales.ε P * ((SF P mn z / (4 * P.LT) ^ 2)⁻¹ *
        ((2 * (P.L2 * (z 3 - 2 * mn.1)) * (P.L2 * x 3) + 2 * (P.L3 * (z 4 - 2 * mn.2)) * (P.L3 * x 4)) / (4 * P.LT) ^ 2)) := by
  have hT := P.LT_pos
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  have dlog : DifferentiableAt ℝ (fun w : E6 => Real.log (SF P mn w / (4 * P.LT) ^ 2)) z := by
    have c3 := c 3
    have c4 := c 4
    have hd : DifferentiableAt ℝ (fun w : E6 => SF P mn w / (4 * P.LT) ^ 2) z := by
      unfold SF; fun_prop
    exact hd.log (div_ne_zero hS (by positivity))
  have e : (ellB P mn ∘ toE6.symm) = fun w : E6 => Scales.ε P * Real.log (SF P mn w / (4 * P.LT) ^ 2) :=
    funext fun w => ellB_eq P mn w
  simp only [dH, Equiv.apply_symm_apply, e]
  rw [fderiv_const_mul dlog]
  simp only [smul_apply, smul_eq_mul, fderiv_logS P mn z x hS]

/-- **(S2b)** `d𝖻_b = ⋆_X dℓ − ⋆_⊥dℓ + 2m̃ℓκ` off the axis. Proof: evaluate on a pair of vectors, explicit chart
formulas for `X_b`, `ρ_b² = S`, `log ρ_b = ½ log (S/(4L_T)²)`, `field_simp; ring`. -/
theorem extDeriv_bB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn) :
    extDeriv (fun w : E6 => al1 (bB P mn (toE6.symm w))) (toE6 y) =
      starXdl P mn y - starPerp P y (dH (ellB P mn) y) + (2 * Scales.mt P * ellB P mn y) • kappa P y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply] at *
  have hT := P.LT_pos
  have hS : 0 < SF P mn z := by
    have := rhoB_pos P h23 mn (toE6.symm z) h
    rw [rhoB_eq_sqrt] at this
    exact Real.sqrt_pos.mp this
  have hS' : SF P mn z ≠ 0 := hS.ne'
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  have dlog : DifferentiableAt ℝ (fun w : E6 => Real.log (SF P mn w / (4 * P.LT) ^ 2)) z := by
    have c3 := c 3
    have c4 := c 4
    have hd : DifferentiableAt ℝ (fun w : E6 => SF P mn w / (4 * P.LT) ^ 2) z := by
      unfold SF; fun_prop
    exact hd.log (div_ne_zero hS' (by positivity))
  have hL : DifferentiableAt ℝ (fun w : E6 => bB P mn (toE6.symm w)) z :=
    (contDiffAt_bB P h23 mn h).differentiableAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hE : extDeriv (fun w : E6 => al1 (bB P mn (toE6.symm w))) z ![v 0, v 1] =
      fderiv ℝ (fun w => bB P mn (toE6.symm w) (v 1)) z (v 0) - fderiv ℝ (fun w => bB P mn (toE6.symm w) (v 0)) z (v 1) :=
    D4.extDeriv_oneForm_at (fun w => bB P mn (toE6.symm w)) hL (v 0) (v 1)
  rw [hE]
  simp only [bB_eq]
  simp (disch := first | exact c _ | assumption | fun_prop (disch := assumption)) only [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_const, fderiv_fun_const, fderiv_const_apply, fderiv_coord, add_apply, sub_apply, smul_apply,
    Pi.zero_apply, zero_apply, smul_eq_mul, fderiv_logS P mn z _ hS']
  simp only [starXdl, starPerp, kappa, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, e2, wedge2_apply, dH_Xc0, dH_Xc1, dH_Xc2, fa_Xarr0, fa_Xarr1, toE6_symm_y4,
    toE6_symm_y5, ellB_eq, smul_eq_mul, D4.e2_apply, D4.eLin_five_apply, D4.eLin_mid_apply P 1 (by decide) (by decide),
    D4.eLin_mid_apply P 2 (by decide) (by decide), D4.eLin_mid_apply P 3 (by decide) (by decide),
    D4.eLin_mid_apply P 4 (by decide) (by decide), dH_ellB P mn z _ hS']
  simp only [frameVec]
  simp
  have hS2 : (P.L2 * (z 3 - 2 * mn.1)) ^ 2 + (P.L3 * (z 4 - 2 * mn.2)) ^ 2 ≠ 0 := hS'
  simp only [SF]
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  simp only [Scales.mt]
  have hS3 : P.L2 ^ 2 * (z 3 - 2 * mn.1) ^ 2 + P.L3 ^ 2 * (z 4 - 2 * mn.2) ^ 2 ≠ 0 := by
    intro h; apply hS2; rw [← h]; ring
  field_simp
  ring

end CD
end Curv
end Approx
end EinsteinSmallDiameter
