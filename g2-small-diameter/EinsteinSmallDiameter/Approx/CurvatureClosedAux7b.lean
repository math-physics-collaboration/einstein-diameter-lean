import EinsteinSmallDiameter.Approx.CurvatureClosedAux7

/-!
# S2c: `d(GTerm b) = −Δ_⊥(χ_bℓ_b) e⁴⁵⁶`

Near an axis-free point `GTerm = 𝒢(χℓ) − d(χ(𝖺+𝖻))` with `𝒢(f) = −⋆_⊥df + 2m̃fκ` (uses `d𝔥 = dH^ch + dℓ`, S2a, S2b); then
`d𝒢(χℓ) = −Δ_⊥(χℓ)e⁴⁵⁶` (S1 in a local version `extDeriv_bulk_loc`, since `χℓ` is not smooth on the axis) and `dd = 0`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Curv.CS InnerProductSpace Laplacian

variable (f : H → ℝ)

lemma contDiffAt_dirD {z : E6} (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) z) (j : Fin 6) :
    ContDiffAt ℝ ∞ (fun w => dirD f j w) z := by
  unfold dirD
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma fd2_base_loc {z : E6} (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) z) (hb : IsBaseFn f) (i : Fin 6) (hi : i = 3 ∨ i = 4) (u : E6) :
    fderiv ℝ (fun w => dirD f i w) z u =
      u 3 * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single 3 (1 : ℝ)) +
      u 4 * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single 4 (1 : ℝ)) := by
  rw [apply_eq_sum_single]
  have hsym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have h : ∀ j : Fin 6, j ≠ 3 → j ≠ 4 →
      u j * fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    intro j h3 h4
    have e1 : fderiv ℝ (fun w => dirD f i w) z (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (f ∘ toE6.symm)) z (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
      unfold dirD
      have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ toE6.symm)) z :=
        (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e2 : fderiv ℝ (fun w => dirD f j w) z (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (f ∘ toE6.symm)) z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      unfold dirD
      have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ toE6.symm)) z :=
        (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e3 : (fun w => dirD f j w) = fun _ => 0 := funext fun w => hb w j h3 h4
    rw [e1, hsym, ← e2, e3]
    simp
  rw [Fin.sum_univ_six]
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 5 (by decide) (by decide)]
  simp


/-- **(S1, local version)** For a smooth base function `f`: `d(−⋆_⊥df + 2m̃ fκ) = −(Δ_⊥f) e⁴⁵⁶`. -/
theorem extDeriv_bulk_loc (P : Params) (f : H → ℝ) (y : H) (hf : ContDiffAt ℝ ∞ (f ∘ toE6.symm) (toE6 y)) (hb : IsBaseFn f) :
    extDeriv (fun w : E6 => -starPerp P (toE6.symm w) (dH f (toE6.symm w)) +
      (2 * Scales.mt P * f (toE6.symm w)) • kappa P (toE6.symm w)) (toE6 y) =
      (-lapT P f y) • e456' P y := by
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply] at hf ⊢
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
  have sA1 : ContDiffAt ℝ ∞ (fun w => dirD f 3 w) z := contDiffAt_dirD f hf 3
  have sA2 : ContDiffAt ℝ ∞ (fun w => dirD f 4 w) z := contDiffAt_dirD f hf 4
  have sF : ContDiffAt ℝ ∞ (fun w => f (toE6.symm w)) z := hf
  have sE : ∀ i : Fin 6, ContDiff ℝ ∞ (fun w : E6 => eLin P (toE6.symm w) i) := fun i => contDiff_eLin P i
  have dT : ∀ (c : E6 → ℝ) (hc : ContDiffAt ℝ ∞ c z) (i j : Fin 6),
      DifferentiableAt ℝ (fun w : E6 => wedge2 (c w • eLin P (toE6.symm w) i) (eLin P (toE6.symm w) j)) z :=
    fun c hc i j => (contDiffAt_wedge2 (hc.smul (sE i).contDiffAt) (sE j).contDiffAt).differentiableAt (by simp)
  have c1 : ContDiffAt ℝ ∞ (fun w => -(dirD f 3 w / P.L2)) z := (sA1.div_const _).neg
  have c2 : ContDiffAt ℝ ∞ (fun w => -(dirD f 4 w / P.L3)) z := (sA2.div_const _).neg
  have c3 : ContDiffAt ℝ ∞ (fun w => 2 * Scales.mt P * f (toE6.symm w)) z := contDiffAt_const.mul sF
  have c4 : ContDiffAt ℝ ∞ (fun w => -(2 * Scales.mt P * f (toE6.symm w))) z := c3.neg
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
  have Ew := fun (c : E6 → ℝ) (hc : ContDiffAt ℝ ∞ c z) (i j : Fin 6) =>
    D4.extDeriv_wedge2_apply (fun w => c w • eLin P (toE6.symm w) i)
      (fun w => eLin P (toE6.symm w) j) z (v 0) (v 1) (v 2)
      ((hc.smul (sE i).contDiffAt).differentiableAt (by simp))
      ((sE j).contDiffAt.differentiableAt (by simp))
  simp only [Ew _ c1 4 5, Ew _ c2 5 3, Ew _ c3 1 3, Ew _ c4 2 4]
  have fdF : ∀ u, fderiv ℝ (fun w => f (toE6.symm w)) z u = u 3 * dirD f 3 z + u 4 * dirD f 4 z := fun u => fd_base f hb z u
  obtain ⟨D33, hD33⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 3 w) z (EuclideanSpace.single 3 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D34, hD34⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 3 w) z (EuclideanSpace.single 4 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D43, hD43⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 4 w) z (EuclideanSpace.single 3 (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨D44, hD44⟩ : ∃ r, r = fderiv ℝ (fun w => dirD f 4 w) z (EuclideanSpace.single 4 (1 : ℝ)) := ⟨_, rfl⟩
  have fd1 : ∀ u : E6, fderiv ℝ (fun w => dirD f 3 w) z u = u 3 * D33 + u 4 * D34 := by
    intro u; rw [hD33, hD34]; exact fd2_base_loc f hf hb 3 (Or.inl rfl) u
  have fd2 : ∀ u : E6, fderiv ℝ (fun w => dirD f 4 w) z u = u 3 * D43 + u 4 * D44 := by
    intro u; rw [hD43, hD44]; exact fd2_base_loc f hf hb 4 (Or.inr rfl) u
  have da1 : DifferentiableAt ℝ (fun w => dirD f 3 w) z := sA1.differentiableAt (by simp)
  have da2 : DifferentiableAt ℝ (fun w => dirD f 4 w) z := sA2.differentiableAt (by simp)
  have dF : DifferentiableAt ℝ (fun w => f (toE6.symm w)) z := sF.differentiableAt (by simp)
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


lemma isBaseFn_of_factor (g : H → ℝ)
    (hg : ∀ w w' : E6, w 3 = w' 3 → w 4 = w' 4 → g (toE6.symm w) = g (toE6.symm w')) : IsBaseFn g := by
  intro w j h3 h4
  unfold dirD
  by_cases hd : DifferentiableAt ℝ (g ∘ toE6.symm) w
  · have hl : HasDerivAt (fun t : ℝ => w + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add w
    have hd2 : HasFDerivAt (g ∘ toE6.symm) (fderiv ℝ (g ∘ toE6.symm) w) (w + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have hline := hd2.comp_hasDerivAt (0 : ℝ) hl
    have hconst : ((g ∘ toE6.symm) ∘ fun t : ℝ => w + t • EuclideanSpace.single j (1 : ℝ)) = fun _ => (g ∘ toE6.symm) w := by
      funext t
      simp only [Function.comp]
      apply hg
      · simp [h3.symm]
      · simp [h4.symm]
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const 0 _)
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

lemma al1_add (a b : E6 →L[ℝ] ℝ) : al1 (a + b) = al1 a + al1 b := by
  ext x; simp [al1]

lemma starPerp_lin (P : Params) (y : H) (c d : ℝ) (u u' : E6 →L[ℝ] ℝ) :
    starPerp P y (c • u + d • u') = c • starPerp P y u + d • starPerp P y u' := by
  apply ContinuousAlternatingMap.ext; intro x
  simp only [starPerp, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- `d𝔥 = dH^ch + dℓ` in the `X`-coordinates (`H^ch = 𝔥 − ℓ − const`). -/
lemma fderiv_hArr_eq (P : Params) {X : E3a} (hX : X 0 ^ 2 + X 1 ^ 2 ≠ 0) (v : E3a) :
    fderiv ℝ (hArr P) X v = fderiv ℝ (hCh P) X v +
      Scales.ε P * (2 * (X 0 * v 0 + X 1 * v 1) / (X 0 ^ 2 + X 1 ^ 2)) := by
  have hT := P.LT_pos
  have hc : (1 / P.LT) ≠ 0 := by positivity
  set c := 1 / P.LT with hcdef
  have hu : uF c X ≠ 0 := by
    unfold uF
    have : (c * X 0) ^ 2 + (c * X 1) ^ 2 = c ^ 2 * (X 0 ^ 2 + X 1 ^ 2) := by ring
    rw [this]; positivity
  have hch : ((1 / P.LT) • X) ∉ Assembly.Potentials.charges := notMem_charges (Z := (1 / P.LT) • X) (by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have : (c * X 0) ^ 2 + (c * X 1) ^ 2 = c ^ 2 * (X 0 ^ 2 + X 1 ^ 2) := by ring
    rw [← hcdef, this]; positivity)
  have hdA : DifferentiableAt ℝ (hArr P) X := (contDiffAt_hArr P hch).differentiableAt (by simp)
  have huc : ContDiff ℝ ∞ (uF c) := by
    unfold uF
    exact ((((contDiff_const.mul (contDiff_coord3 0)).pow 2).add ((contDiff_const.mul (contDiff_coord3 1)).pow 2)).div_const 16)
  have hdL : DifferentiableAt ℝ (fun X : E3a => Real.log (uF c X)) X :=
    (huc.contDiffAt.log hu).differentiableAt (by simp)
  have hfun : hCh P = fun X : E3a => hArr P X - Scales.ε P * Real.log (uF c X) -
      Scales.ε P * (2 * Real.eulerMascheroniConstant) := by
    rw [hCh_eq P]; rfl
  rw [hfun, fderiv_sub_const, fderiv_fun_sub hdA (hdL.const_mul _), fderiv_const_mul hdL]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_logu c hu]
  have h2 : uF c X = c ^ 2 * (X 0 ^ 2 + X 1 ^ 2) / 16 := by unfold uF; ring
  rw [h2]
  have hS : X 0 ^ 2 + X 1 ^ 2 ≠ 0 := hX
  field_simp
  ring

lemma starXdh_eq_add (P : Params) (mn : ℤ × ℤ) (y : H)
    (hy : (Xarr P (2 * mn.1) (2 * mn.2) y) 0 ^ 2 + (Xarr P (2 * mn.1) (2 * mn.2) y) 1 ^ 2 ≠ 0) :
    starXdh P mn y = starXdhCh P mn y + starXdl P mn y := by
  have h0 := fderiv_hArr_eq P hy (ev3 0)
  have h1 := fderiv_hArr_eq P hy (ev3 1)
  have h2 := fderiv_hArr_eq P hy (ev3 2)
  simp only [ev3] at h0 h1 h2
  simp at h0 h1 h2
  apply ContinuousAlternatingMap.ext; intro x
  simp only [starXdh, starXdhCh, starXdl, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, h0, h1, h2]
  ring

lemma dH_mul_eq (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (w : E6)
    (h : baseUnit P (toE6.symm w) ≠ latPt mn) :
    dH (fun y => chiB P mn y * ellB P mn y) (toE6.symm w) =
      chiB P mn (toE6.symm w) • dH (ellB P mn) (toE6.symm w) + ellB P mn (toE6.symm w) • dH (chiB P mn) (toE6.symm w) := by
  have hχd : DifferentiableAt ℝ (fun w' : E6 => chiB P mn (toE6.symm w')) w :=
    (contDiffAt_chiB P h23 mn w).differentiableAt (by simp)
  have hℓd : DifferentiableAt ℝ (fun w' : E6 => ellB P mn (toE6.symm w')) w :=
    (contDiffAt_ellB P h23 mn h).differentiableAt (by simp)
  simp only [dH, Equiv.apply_symm_apply]
  have e : ((fun y => chiB P mn y * ellB P mn y) ∘ toE6.symm) =
      fun w' : E6 => chiB P mn (toE6.symm w') * ellB P mn (toE6.symm w') := rfl
  rw [e, fderiv_fun_mul hχd hℓd]
  ext x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp_def]

lemma GTerm_eq_loc (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (w : E6)
    (h : baseUnit P (toE6.symm w) ≠ latPt mn) :
    CS.GTerm P mn (toE6.symm w) =
      (-starPerp P (toE6.symm w) (dH (fun y => chiB P mn y * ellB P mn y) (toE6.symm w)) +
        (2 * Scales.mt P * (chiB P mn (toE6.symm w) * ellB P mn (toE6.symm w))) • kappa P (toE6.symm w)) -
      extDeriv (fun w' : E6 => al1 (chiB P mn (toE6.symm w') •
        (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')))) w := by
  have hz := axis_ne P h23 mn (toE6.symm w) h
  have ha := extDeriv_aB_aux P h23 mn (toE6.symm w) h
  have hb := extDeriv_bB P h23 mn (toE6.symm w) h
  rw [Equiv.apply_symm_apply] at ha hb
  have hχ := contDiffAt_chiB P h23 mn w
  have hAc := contDiffAt_aB P h23 mn h
  have hBc := contDiffAt_bB P h23 mn h
  have hβ : ContDiffAt ℝ ∞ (fun w' : E6 => aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) w := hAc.add hBc
  have hdal : ∀ L : E6 → E6 →L[ℝ] ℝ, ContDiffAt ℝ ∞ L w → DifferentiableAt ℝ (fun w' => al1 (L w')) w :=
    fun L hL => (contDiff_al1.contDiffAt.comp w hL).differentiableAt (by simp)
  have hsum : extDeriv (fun w' => al1 (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) w =
      starXdhCh P mn (toE6.symm w) + (starXdl P mn (toE6.symm w) -
        starPerp P (toE6.symm w) (dH (ellB P mn) (toE6.symm w)) +
        (2 * Scales.mt P * ellB P mn (toE6.symm w)) • kappa P (toE6.symm w)) := by
    have : (fun w' => al1 (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) =
        fun w' => al1 (aB P mn (toE6.symm w')) + al1 (bB P mn (toE6.symm w')) :=
      funext fun w' => al1_add _ _
    rw [this, extDeriv_fun_add (hdal _ hAc) (hdal _ hBc), ha, hb]
  apply ContinuousAlternatingMap.ext; intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hdiff : DifferentiableAt ℝ (fun w' : E6 => chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) w := (hχ.smul hβ).differentiableAt (by simp)
  have hE : extDeriv (fun w' : E6 => al1 (chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')))) w ![v 0, v 1] =
      fderiv ℝ (fun w' => (chiB P mn (toE6.symm w') • (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) (v 1)) w (v 0) -
      fderiv ℝ (fun w' => (chiB P mn (toE6.symm w') • (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) (v 0)) w (v 1) :=
    D4.extDeriv_oneForm_at (fun w' => chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) hdiff (v 0) (v 1)
  have hβd : DifferentiableAt ℝ (fun w' : E6 => aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) w :=
    hβ.differentiableAt (by simp)
  have hβ2 : extDeriv (fun w' => al1 (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) w ![v 0, v 1] =
      fderiv ℝ (fun w' => (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) (v 1)) w (v 0) -
      fderiv ℝ (fun w' => (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) (v 0)) w (v 1) :=
    D4.extDeriv_oneForm_at (fun w' => aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) hβd (v 0) (v 1)
  rw [hsum] at hβ2
  have hχd : DifferentiableAt ℝ (fun w' : E6 => chiB P mn (toE6.symm w')) w := hχ.differentiableAt (by simp)
  have hβx : ∀ x : E6, DifferentiableAt ℝ (fun w' : E6 => (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')) x) w :=
    fun x => hβd.clm_apply (differentiableAt_const x)
  have hprod : ∀ x u : E6, fderiv ℝ (fun w' => (chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))) x) w u =
      fderiv ℝ (fun w' : E6 => chiB P mn (toE6.symm w')) w u *
        (aB P mn (toE6.symm w) + bB P mn (toE6.symm w)) x +
      chiB P mn (toE6.symm w) * fderiv ℝ (fun w' => (aB P mn (toE6.symm w') +
        bB P mn (toE6.symm w')) x) w u := by
    intro x u
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_fun_mul hχd (hβx x)]
    simp
    ring
  have hdχ : ∀ u : E6, dH (chiB P mn) (toE6.symm w) u = fderiv ℝ (fun w' : E6 => chiB P mn (toE6.symm w')) w u := by
    intro u; simp only [dH, Equiv.apply_symm_apply]; rfl
  rw [ContinuousAlternatingMap.sub_apply, hE, hprod, hprod]
  rw [CS.GTerm, starXdh_eq_add P mn (toE6.symm w) hz, dH_mul_eq P h23 mn w h, starPerp_lin]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, wedge2_apply, hdχ,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  have hβ3 := hβ2
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hβ3
  linear_combination (-(chiB P mn (toE6.symm w))) * hβ3


lemma isBaseFn_chiEll (P : Params) (mn : ℤ × ℤ) : IsBaseFn (fun y => chiB P mn y * ellB P mn y) := by
  refine isBaseFn_of_factor _ ?_
  intro w w' h3 h4
  have e : ∀ w : E6, chiB P mn (toE6.symm w) = cutoff (Real.sqrt (SF P mn w) / (P.L2 / 4)) := by
    intro w; unfold chiB; rw [rhoB_eq_sqrt]
  have hS : SF P mn w = SF P mn w' := by simp [SF, h3, h4]
  simp only [e, ellB_eq, hS]

/-- **(S2c)** The b-th summand: `d(GTerm b) = −Δ_⊥(χ_bℓ_b) e⁴⁵⁶` off the axis (proof: `GTerm = 𝒢(χℓ) − d(χ(𝖺+𝖻))`
near the point, with `𝒢(f) = −⋆_⊥df + 2m̃fκ`; then `d𝒢(χℓ) = −Δ_⊥(χℓ)e⁴⁵⁶` by S1 and `dd = 0`). -/
theorem extDeriv_GTerm_aux (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn) :
    extDeriv (fun w : E6 => CS.GTerm P mn (toE6.symm w)) (toE6 y) =
      (-lapT P (fun y => chiB P mn y * ellB P mn y) y) • e456' P y := by
  have hbulk := extDeriv_bulk_loc P (fun y => chiB P mn y * ellB P mn y) y
  obtain ⟨z, rfl⟩ := toE6.symm.surjective y
  rw [Equiv.apply_symm_apply] at hbulk ⊢
  have hχ := contDiffAt_chiB P h23 mn z
  have hℓ := contDiffAt_ellB P h23 mn h
  have hf : ContDiffAt ℝ ∞ ((fun y => chiB P mn y * ellB P mn y) ∘ toE6.symm) z := hχ.mul hℓ
  have hbulk' := hbulk hf (isBaseFn_chiEll P mn)
  have hU : ∀ᶠ w in nhds z, baseUnit P (toE6.symm w) ≠ latPt mn :=
    (isOpen_ne_fun (contDiff_baseUnit P).continuous continuous_const).mem_nhds h
  have heq : (fun w : E6 => CS.GTerm P mn (toE6.symm w)) =ᶠ[nhds z] fun w : E6 =>
      (-starPerp P (toE6.symm w) (dH (fun y => chiB P mn y * ellB P mn y) (toE6.symm w)) +
        (2 * Scales.mt P * (chiB P mn (toE6.symm w) * ellB P mn (toE6.symm w))) • kappa P (toE6.symm w)) -
      extDeriv (fun w' : E6 => al1 (chiB P mn (toE6.symm w') •
        (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')))) w := by
    filter_upwards [hU] with w hw
    exact GTerm_eq_loc P h23 mn w hw
  rw [heq.extDeriv_eq]
  have hAc := contDiffAt_aB P h23 mn h
  have hBc := contDiffAt_bB P h23 mn h
  have hω : ContDiffAt ℝ ∞ (fun w' : E6 => al1 (chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w')))) z :=
    contDiff_al1.contDiffAt.comp z (hχ.smul (hAc.add hBc))
  have hdω : DifferentiableAt ℝ (extDeriv (fun w' : E6 => al1 (chiB P mn (toE6.symm w') •
      (aB P mn (toE6.symm w') + bB P mn (toE6.symm w'))))) z :=
    (TauCeti.contDiffAt_extDeriv (𝕜 := ℝ) (r := 1) (p := ∞) hω (by simp)).differentiableAt (by simp)
  have hG : ContDiffAt ℝ ∞ (fun w : E6 =>
      -starPerp P (toE6.symm w) (dH (fun y => chiB P mn y * ellB P mn y) (toE6.symm w)) +
        (2 * Scales.mt P * (chiB P mn (toE6.symm w) * ellB P mn (toE6.symm w))) • kappa P (toE6.symm w)) z :=
    (contDiffAt_starPerp P (contDiffAt_dH hf)).neg.add
      ((contDiffAt_const.mul (hχ.mul hℓ)).smul (contDiffAt_kappa P z))
  have hdd := extDeriv_extDeriv_apply hω (r := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have hsub := TauCeti.extDeriv_sub (hG.differentiableAt (by simp)) hdω
  refine Eq.trans hsub ?_
  rw [hdd, hbulk']
  simp

/-- **(S2a)** `d𝖺_b = ⋆_X dH^ch` off the axis `ρ_b = 0` (proof `extDeriv_aB_aux`). -/
theorem extDeriv_aB (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn) :
    extDeriv (fun w : E6 => al1 (aB P mn (toE6.symm w))) (toE6 y) =
      starXdhCh P mn y :=
  extDeriv_aB_aux P h23 mn y h

/-- **(S2c)** The b-th summand: `d(GTerm b) = −Δ_⊥(χ_bℓ_b) e⁴⁵⁶` off the axis `ρ_b = 0` and off the planes. -/
theorem extDeriv_GTerm (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (h : baseUnit P y ≠ latPt mn)
    (hnc : ¬ (y.y4 = 2 * mn.1 ∧ y.y5 = 2 * mn.2 ∧ ∃ j : ℤ, y.y6 = 2 * j)) :
    extDeriv (fun w : E6 => CS.GTerm P mn (toE6.symm w)) (toE6 y) =
      (-lapT P (fun y => chiB P mn y * ellB P mn y) y) • e456' P y :=
  extDeriv_GTerm_aux P h23 mn y h

end CD
end Curv
end Approx
end EinsteinSmallDiameter
