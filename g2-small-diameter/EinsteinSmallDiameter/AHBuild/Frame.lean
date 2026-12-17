import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHClassical.ModelD6Aux1
import EinsteinSmallDiameter.AHClassical.ModelDaAux1
import EinsteinSmallDiameter.AHClassical.ModelDbAux5

/-!
# L7: the derivative of the rotation `RzM z` and of `PhiZ z = R(z) Λ(t) R(z)ᵀ`

* `skewM a b c = [v]ₓ`, `v = (a, b, c)` (the cross-product matrix `[[0,−c,b],[c,0,−a],[−b,a,0]]`);
  `sigmaSkew z w = [σ(z)(w)]ₓ` with `σ = (sigma1, sigma2, sigma3)`;
* `dRzM z : C2 →L[ℝ] M3`, `w ↦ RzM z · [σ(z)(w)]ₓ`; `hasFDerivAt_RzM`;
* `dConjCLM z Λ Λ'`, `w ↦ R(Λ' dt(w) + [[σ(w)]ₓ, Λ])Rᵀ`; `hasFDerivAt_conjProfile` (for any profile `G : ℝ → M3`
  with a `HasDerivAt` hypothesis) and the corollary `hasFDerivAt_PhiZ` for `PhiZ`;
* deck relations `RzM (i z) = RzM z · diag(−1,−1,1)`, `RzM (J z) = RzM z · diag(−1,1,−1)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped ContDiff
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild

/-! ### Helpers: linearity of the one-forms and of the matrix product -/

lemma sigma1_add (z w w' : C2) : sigma1 z (w + w') = sigma1 z w + sigma1 z w' := by
  simp only [sigma1, Prod.fst_add, Prod.snd_add, Complex.mul_im, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.sub_re]
  ring

lemma sigma2_add (z w w' : C2) : sigma2 z (w + w') = sigma2 z w + sigma2 z w' := by
  simp only [sigma2, Prod.fst_add, Prod.snd_add, Complex.mul_im, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.sub_re]
  ring

lemma sigma3_add (z w w' : C2) : sigma3 z (w + w') = sigma3 z w + sigma3 z w' := by
  simp only [sigma3, Prod.fst_add, Prod.snd_add, Complex.mul_im, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.sub_re]
  ring

lemma sigma1_smul (z w : C2) (c : ℝ) : sigma1 z (c • w) = c * sigma1 z w := by
  simp only [sigma1, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_im, Complex.sub_im,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sigma2_smul (z w : C2) (c : ℝ) : sigma2 z (c • w) = c * sigma2 z w := by
  simp only [sigma2, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_im, Complex.sub_im,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sigma3_smul (z w : C2) (c : ℝ) : sigma3 z (c • w) = c * sigma3 z w := by
  simp only [sigma3, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_im, Complex.add_im,
    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma dtF_add (z w w' : C2) : dtF z (w + w') = dtF z w + dtF z w' := by
  simp only [dtF, Prod.fst_add, Prod.snd_add, Complex.mul_re, Complex.add_re, Complex.add_im]
  ring

lemma dtF_smul (z w : C2) (c : ℝ) : dtF z (c • w) = c * dtF z w := by
  simp only [dtF, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma mmul_add_right (A B C : M3) : mmul A (B + C) = mmul A B + mmul A C := by
  ext i j; simp [mmul, mul_add, Finset.sum_add_distrib]

lemma mmul_add_left (A B C : M3) : mmul (A + B) C = mmul A C + mmul B C := by
  ext i j; simp [mmul, add_mul, Finset.sum_add_distrib]

lemma mmul_sub_right (A B C : M3) : mmul A (B - C) = mmul A B - mmul A C := by
  ext i j; simp [mmul, mul_sub, Finset.sum_sub_distrib]

lemma mmul_sub_left (A B C : M3) : mmul (A - B) C = mmul A C - mmul B C := by
  ext i j; simp [mmul, sub_mul, Finset.sum_sub_distrib]

lemma mmul_smul_right (A B : M3) (c : ℝ) : mmul A (c • B) = c • mmul A B := by
  ext i j; simp [mmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma mmul_smul_left (A B : M3) (c : ℝ) : mmul (c • A) B = c • mmul A B := by
  ext i j; simp [mmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma mmul_assoc' (A B C : M3) : mmul (mmul A B) C = mmul A (mmul B C) := by
  ext i j
  simp only [mmul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma mmul_zero_right (A : M3) : mmul A 0 = 0 := by
  ext i j; simp [mmul]

lemma mmul_zero_left (A : M3) : mmul 0 A = 0 := by
  ext i j; simp [mmul]

lemma mT_mmul (A B : M3) : mT (mmul A B) = mmul (mT B) (mT A) := by
  ext i j
  simp only [mT, mmul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma mT_mT (A : M3) : mT (mT A) = A := rfl

lemma mT_add (A B : M3) : mT (A + B) = mT A + mT B := rfl

lemma mT_sub (A B : M3) : mT (A - B) = mT A - mT B := rfl

lemma mT_smul (A : M3) (c : ℝ) : mT (c • A) = c • mT A := rfl

lemma mmul_mId_left (A : M3) : mmul mId A = A := by
  ext i j; simp [mmul, mId]

lemma mmul_mId_right (A : M3) : mmul A mId = A := by
  ext i j; simp [mmul, mId]

/-! ### Statements -/

/-- The cross-product matrix `[v]ₓ` of `v = (a, b, c)`. -/
def skewM (a b c : ℝ) : M3 := ![![0, -c, b], ![c, 0, -a], ![-b, a, 0]]

/-- `[σ(z)(w)]ₓ`, the matrix of the triple of one-forms `(σ₁, σ₂, σ₃)` of `AHClassical/Package.lean`. -/
noncomputable def sigmaSkew (z w : C2) : M3 := skewM (sigma1 z w) (sigma2 z w) (sigma3 z w)

lemma sigmaSkew_add (z w w' : C2) : sigmaSkew z (w + w') = sigmaSkew z w + sigmaSkew z w' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaSkew, skewM, sigma1_add, sigma2_add, sigma3_add] <;> ring

lemma sigmaSkew_smul (z w : C2) (c : ℝ) : sigmaSkew z (c • w) = c • sigmaSkew z w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaSkew, skewM, sigma1_smul, sigma2_smul, sigma3_smul]

lemma mT_skewM (a b c : ℝ) : mT (skewM a b c) = - skewM a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mT, skewM]

lemma mT_sigmaSkew (z w : C2) : mT (sigmaSkew z w) = - sigmaSkew z w := mT_skewM _ _ _

/-- `w ↦ [σ(z)(w)]ₓ` is `ℝ`-linear in `w`. -/
noncomputable def sigmaSkewCLM (z : C2) : C2 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => sigmaSkew z w
      map_add' := sigmaSkew_add z
      map_smul' := fun c w => sigmaSkew_smul z w c }

lemma sigmaSkewCLM_apply (z w : C2) : sigmaSkewCLM z w = sigmaSkew z w := rfl

/-- The candidate derivative of `RzM` at `z`: `w ↦ RzM z · [σ(z)(w)]ₓ`. -/
noncomputable def dRzM (z : C2) : C2 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => mmul (RzM z) (sigmaSkew z w)
      map_add' := fun w w' => by simp only [sigmaSkew_add, mmul_add_right]
      map_smul' := fun c w => by simp only [sigmaSkew_smul, mmul_smul_right, RingHom.id_apply] }

lemma dRzM_apply (z w : C2) : dRzM z w = mmul (RzM z) (sigmaSkew z w) := rfl

lemma sqNorm_ne_zero_of_ne {z : C2} (hz : z ≠ 0) : sqNorm z ≠ 0 := by
  intro h
  apply hz
  have h1 : Complex.normSq z.1 = 0 := by
    have := Complex.normSq_nonneg z.1; have := Complex.normSq_nonneg z.2; unfold sqNorm at h; linarith
  have h2 : Complex.normSq z.2 = 0 := by
    have := Complex.normSq_nonneg z.1; have := Complex.normSq_nonneg z.2; unfold sqNorm at h; linarith
  exact Prod.ext (Complex.normSq_eq_zero.mp h1) (Complex.normSq_eq_zero.mp h2)

open ModelD6Aux1 in
/-- Pointwise identity behind `dR = R[σ]ₓ`: derivative of `t⁻¹ P` along `u`. -/
lemma dRz_entry (z u : C2) (hz : sqNorm z ≠ 0) (j l : Fin 3) :
    -(dtF z u) / sqNorm z ^ 2 * Pm z j l + (sqNorm z)⁻¹ * DPm z u j l =
      mmul (RzM z) (sigmaSkew z u) j l := by
  have h0 := Pm_struct0 z u j
  have h1 := Pm_struct1 z u j
  have h2 := Pm_struct2 z u j
  fin_cases l
  · simp [mmul, RzM, Rz_apply, sigmaSkew, skewM, Fin.sum_univ_three, sigma1_eq, sigma2_eq, sigma3_eq]
    field_simp
    linear_combination h0
  · simp [mmul, RzM, Rz_apply, sigmaSkew, skewM, Fin.sum_univ_three, sigma1_eq, sigma2_eq, sigma3_eq]
    field_simp
    linear_combination h1
  · simp [mmul, RzM, Rz_apply, sigmaSkew, skewM, Fin.sum_univ_three, sigma1_eq, sigma2_eq, sigma3_eq]
    field_simp
    linear_combination h2

lemma contDiffAt_RzM_entry {z : C2} (ht : sqNorm z ≠ 0) (j l : Fin 3) :
    ContDiffAt ℝ ∞ (fun z' => RzM z' j l) z :=
  ModelDbAux5.cd_Rz ht j l

open ModelD6Aux1 in
lemma hasFDerivAt_RzM_entry {z : C2} (ht : sqNorm z ≠ 0) (j l : Fin 3) :
    HasFDerivAt (fun z' => RzM z' j l)
      ((ContinuousLinearMap.proj l).comp ((ContinuousLinearMap.proj j).comp (dRzM z))) z := by
  have hd : DifferentiableAt ℝ (fun z' => RzM z' j l) z :=
    (contDiffAt_RzM_entry ht j l).differentiableAt (by simp)
  have hf := hd.hasFDerivAt
  convert hf using 1
  refine ContinuousLinearMap.ext fun u => ?_
  have hline : HasDerivAt (fun s : ℝ => RzM (z + s • u) j l)
      (mmul (RzM z) (sigmaSkew z u) j l) 0 := by
    have h1 := (hasDerivAt_sqNorm_line z u).inv (by simpa using ht)
    have := h1.mul (hasDerivAt_Pm_line z u j l)
    simp only [Pi.inv_apply, zero_smul, add_zero] at this
    refine this.congr_deriv ?_
    rw [← dRz_entry z u ht j l]
  rw [fderiv_eq_of_line hd hline]
  rfl

/-- **(1)** `dR = R [σ]ₓ`: the derivative of the rotation matrix `RzM` on `ℂ² ∖ 0`. -/
theorem hasFDerivAt_RzM {z : C2} (hz : z ≠ 0) : HasFDerivAt RzM (dRzM z) z := by
  have ht := sqNorm_ne_zero_of_ne hz
  rw [hasFDerivAt_pi']
  intro i
  rw [hasFDerivAt_pi']
  intro j
  exact hasFDerivAt_RzM_entry ht i j

/-- `RzM` is `C^∞` on `ℂ² ∖ 0` (entries are quadratic polynomials divided by `|z|²`). -/
theorem contDiffAt_RzM {z : C2} (hz : z ≠ 0) : ContDiffAt ℝ ∞ RzM z := by
  have ht := sqNorm_ne_zero_of_ne hz
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  exact contDiffAt_RzM_entry ht i j

/-- `RzM z` is orthogonal, `RzM zᵀ · RzM z = 1`, for `z ≠ 0` (from `ModelDaAux1.Rz_mem'`). -/
theorem RzM_transpose_mul {z : C2} (hz : z ≠ 0) : mmul (mT (RzM z)) (RzM z) = mId := by
  have hpos : 0 < sqNorm z :=
    lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (sqNorm_ne_zero_of_ne hz).symm
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (ModelDaAux1.Rz_mem' hpos)).1
  have h' := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp h
  ext i j
  have := congrFun (congrFun h' i) j
  simpa [Matrix.mul_apply, mmul, mT, RzM, Matrix.one_apply, mId] using this

/-- `RzM z · RzM zᵀ = 1`, for `z ≠ 0`. -/
theorem RzM_mul_transpose {z : C2} (hz : z ≠ 0) : mmul (RzM z) (mT (RzM z)) = mId := by
  have hpos : 0 < sqNorm z :=
    lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (sqNorm_ne_zero_of_ne hz).symm
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp (ModelDaAux1.Rz_mem' hpos)).1
  have h' := (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).mp h
  ext i j
  have := congrFun (congrFun h' i) j
  simpa [Matrix.mul_apply, mmul, mT, RzM, Matrix.one_apply, mId] using this

/-! ### Bridge to `Matrix` (for ring identities) -/

/-- `M3` as a `Matrix`. -/
def toMat (A : M3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of A

lemma toMat_injective : Function.Injective toMat := fun A B h => by
  ext i j
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h
  simpa [toMat] using this

lemma toMat_mmul (A B : M3) : toMat (mmul A B) = toMat A * toMat B := by
  ext i j; simp [toMat, mmul, Matrix.mul_apply]

lemma toMat_add (A B : M3) : toMat (A + B) = toMat A + toMat B := by
  ext i j; simp [toMat]

lemma toMat_sub (A B : M3) : toMat (A - B) = toMat A - toMat B := by
  ext i j; simp [toMat]

lemma toMat_neg (A : M3) : toMat (-A) = - toMat A := by
  ext i j; simp [toMat]

lemma toMat_smul (c : ℝ) (A : M3) : toMat (c • A) = c • toMat A := by
  ext i j; simp [toMat]

lemma toMat_mT (A : M3) : toMat (mT A) = (toMat A).transpose := by
  ext i j; simp [toMat, mT]

/-- The bilinear matrix product as a continuous bilinear map. -/
noncomputable def mmulL (A : M3) : M3 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => mmul A B
      map_add' := mmul_add_right A
      map_smul' := fun c B => mmul_smul_right A B c }

noncomputable def mmulB : M3 →L[ℝ] M3 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := mmulL
      map_add' := fun A B => by
        ext C : 1
        simp only [mmulL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, mmul_add_left]
      map_smul' := fun c A => by
        ext C : 1
        simp only [mmulL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, mmul_smul_left, RingHom.id_apply] }

lemma mmulB_apply (A B : M3) : mmulB A B = mmul A B := rfl

/-- The transpose of `M3` as a continuous linear map. -/
noncomputable def mTL : M3 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := mT
      map_add' := mT_add
      map_smul' := fun c A => mT_smul A c }

lemma mTL_apply (A : M3) : mTL A = mT A := rfl

/-- The candidate derivative of `z ↦ R(z) Λ R(z)ᵀ`-type maps: with `Λ = G(|z|²)` and `Λ' = G'(|z|²)`,
`w ↦ R(z)(dt(w) Λ' + [σ(w)]ₓ Λ − Λ [σ(w)]ₓ) R(z)ᵀ`. -/
noncomputable def dConjCLM (z : C2) (Λ Λ' : M3) : C2 →L[ℝ] M3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => mmul (mmul (RzM z)
        (dtF z w • Λ' + (mmul (sigmaSkew z w) Λ - mmul Λ (sigmaSkew z w)))) (mT (RzM z))
      map_add' := fun w w' => by
        apply toMat_injective
        simp only [sigmaSkew_add, dtF_add, add_smul, toMat_mmul, toMat_add, toMat_sub, toMat_smul,
          toMat_mT]
        noncomm_ring
      map_smul' := fun c w => by
        apply toMat_injective
        simp only [sigmaSkew_smul, dtF_smul, mul_smul, toMat_mmul, toMat_add, toMat_sub, toMat_smul,
          toMat_mT, RingHom.id_apply]
        noncomm_ring
        module }

lemma dConjCLM_apply (z : C2) (Λ Λ' : M3) (w : C2) :
    dConjCLM z Λ Λ' w = mmul (mmul (RzM z)
        (dtF z w • Λ' + (mmul (sigmaSkew z w) Λ - mmul Λ (sigmaSkew z w)))) (mT (RzM z)) := rfl

lemma hasFDerivAt_sqNorm' (z : C2) :
    HasFDerivAt sqNorm (fderiv ℝ sqNorm z) z ∧ ∀ w, fderiv ℝ sqNorm z w = dtF z w := by
  refine ⟨(ModelD6Aux1.differentiableAt_sqNorm z).hasFDerivAt, fun w => ?_⟩
  exact ModelD6Aux1.fderiv_eq_of_line (ModelD6Aux1.differentiableAt_sqNorm z)
    (ModelD6Aux1.hasDerivAt_sqNorm_line z w)

/-- **(2, general form)** derivative of `z ↦ R(z) G(|z|²) R(z)ᵀ` at `z ≠ 0`, for any profile
`G : ℝ → M3` with `HasDerivAt G G' (|z|²)`. -/
theorem hasFDerivAt_conjProfile {z : C2} (hz : z ≠ 0) (G : ℝ → M3) (G' : M3)
    (hG : HasDerivAt G G' (sqNorm z)) :
    HasFDerivAt (fun z' => mmul (mmul (RzM z') (G (sqNorm z'))) (mT (RzM z')))
      (dConjCLM z (G (sqNorm z)) G') z := by
  obtain ⟨hs, hs'⟩ := hasFDerivAt_sqNorm' z
  have hR := hasFDerivAt_RzM hz
  have hGs : HasFDerivAt (fun z' => G (sqNorm z'))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) G' : ℝ →L[ℝ] M3).comp
        (fderiv ℝ sqNorm z)) z := hG.hasFDerivAt.comp z hs
  have hT : HasFDerivAt (fun z' => mT (RzM z')) (mTL.comp (dRzM z)) z := mTL.hasFDerivAt.comp z hR
  have h1 := (mmulB.hasFDerivAt_of_bilinear hR hGs)
  have h2 := (mmulB.hasFDerivAt_of_bilinear h1 hT)
  refine HasFDerivAt.congr_fderiv h2 ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [dConjCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, hs', mmulB_apply, mTL_apply,
    dRzM_apply, mT_mmul, mT_sigmaSkew, one_smul]
  apply toMat_injective
  simp only [toMat_mmul, toMat_add, toMat_sub, toMat_smul, toMat_mT, toMat_neg]
  noncomm_ring

/-- **(2)** derivative of `PhiZ z = R(z) Λ(t) R(z)ᵀ` on `{|z|² > π}`, with the derivative of the profile
`t ↦ LamK1 (k1OfT t)` given as the hypothesis `hL` (provided by G-landen). The derivative is
`w ↦ R(z)(Λ'(t) dt(w) + [[σ(w)]ₓ, Λ(t)]) R(z)ᵀ` where `Λ(t) = LamK1 (k1OfT (sqNorm z))`. -/
theorem hasFDerivAt_PhiZ {z : C2} (hz : Real.pi < sqNorm z) (L' : M3)
    (hL : HasDerivAt (fun t => LamK1 (k1OfT t)) L' (sqNorm z)) :
    HasFDerivAt PhiZ (dConjCLM z (LamK1 (k1OfT (sqNorm z))) L') z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : sqNorm (0 : C2) = 0 := by simp [sqNorm]
    rw [this] at hz
    linarith [Real.pi_pos]
  have e : PhiZ = fun z' => mmul (mmul (RzM z') ((fun t => LamK1 (k1OfT t)) (sqNorm z')))
      (mT (RzM z')) := by
    funext z'
    simp only [PhiZ]
  have h := hasFDerivAt_conjProfile hz0 (fun t => LamK1 (k1OfT t)) L' hL
  rw [e]
  exact h

/-- Smoothness of a conjugated profile: if `G` is `C^∞` at `|z|²` then `z ↦ R(z) G(|z|²) R(z)ᵀ` is `C^∞` at `z ≠ 0`. -/
theorem contDiffAt_conjProfile {z : C2} (hz : z ≠ 0) (G : ℝ → M3) (hG : ContDiffAt ℝ ∞ G (sqNorm z)) :
    ContDiffAt ℝ ∞ (fun z' => mmul (mmul (RzM z') (G (sqNorm z'))) (mT (RzM z'))) z := by
  have ht := sqNorm_ne_zero_of_ne hz
  have hs : ContDiffAt ℝ ∞ sqNorm z := ModelDbAux4.cd_sqNorm.contDiffAt
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  simp only [mmul, mT]
  refine ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ => ?_).mul ?_
  · exact (contDiffAt_RzM_entry ht i l).mul
      ((contDiffAt_pi.1 (contDiffAt_pi.1 hG l) k).comp z hs)
  · exact contDiffAt_RzM_entry ht j k

lemma sqNorm_I_smul (z : C2) : sqNorm (Complex.I • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul]

lemma sqNorm_Jq (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp only [Jq, EndModel.J, sqNorm, Complex.normSq_neg, Complex.normSq_conj]
  ring

lemma sqNorm_neg' (z : C2) : sqNorm (-z) = sqNorm z := by
  simp [sqNorm]

open ModelD6Aux1 in
lemma Pm_I (z : C2) (j l : Fin 3) :
    Pm (Complex.I • z) j l = Pm z j l * ![-1, -1, 1] l := by
  fin_cases j <;> fin_cases l <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im] <;>
  ring

open ModelD6Aux1 in
lemma Pm_J (z : C2) (j l : Fin 3) :
    Pm (Jq z) j l = Pm z j l * ![-1, 1, -1] l := by
  fin_cases j <;> fin_cases l <;>
  simp only [Jq, EndModel.J, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
  ring

open ModelD6Aux1 in
lemma Pm_neg (z : C2) (j l : Fin 3) : Pm (-z) j l = Pm z j l := by
  fin_cases j <;> fin_cases l <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Prod.fst_neg, Prod.snd_neg, Complex.normSq_neg, neg_sq, map_neg,
    Complex.neg_re, Complex.neg_im, neg_mul_neg, mul_neg, neg_mul, neg_neg, neg_add_rev] <;>
  ring

open ModelD6Aux1 in
/-- **(3a)** deck relation for `i`: `RzM (i z) = RzM z · diag(−1, −1, 1)`. -/
theorem RzM_I_smul (z : C2) : RzM (Complex.I • z) = mmul (RzM z) (mdiag (-1) (-1) 1) := by
  ext i j
  have h := Pm_I z i j
  simp only [RzM, Rz_apply, sqNorm_I_smul, h]
  fin_cases j <;> simp [RzM, mmul, mdiag, Fin.sum_univ_three, Rz_apply] <;> ring

open ModelD6Aux1 in
/-- **(3b)** deck relation for `J`: `RzM (J z) = RzM z · diag(−1, 1, −1)`. -/
theorem RzM_Jq (z : C2) : RzM (Jq z) = mmul (RzM z) (mdiag (-1) 1 (-1)) := by
  ext i j
  have h := Pm_J z i j
  simp only [RzM, Rz_apply, sqNorm_Jq, h]
  fin_cases j <;> simp [RzM, mmul, mdiag, Fin.sum_univ_three, Rz_apply] <;> ring

open ModelD6Aux1 in
/-- `RzM (−z) = RzM z` (the central element `−1 = i²` of `Q₈`). -/
theorem RzM_neg (z : C2) : RzM (-z) = RzM z := by
  ext i j
  simp only [RzM, Rz_apply, sqNorm_neg', Pm_neg]

/-- A diagonal `D = diag(±1)` fixes a diagonal matrix under conjugation. -/
lemma conj_deck (R Λ D : M3) (h : mmul (mmul D Λ) (mT D) = Λ) :
    mmul (mmul (mmul R D) Λ) (mT (mmul R D)) = mmul (mmul R Λ) (mT R) := by
  apply toMat_injective
  have h' := congrArg toMat h
  simp only [toMat_mmul, toMat_mT] at h' ⊢
  have h'' : toMat D * (toMat Λ * (toMat D).transpose) = toMat Λ := by
    rw [← Matrix.mul_assoc]; exact h'
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (toMat Λ) (toMat D).transpose (toMat R).transpose,
    ← Matrix.mul_assoc (toMat D) (toMat Λ * (toMat D).transpose), h'']

lemma diag_conj_LamK1 (x : ℝ) (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) :
    mmul (mmul (mdiag a b c) (LamK1 x)) (mT (mdiag a b c)) = LamK1 x := by
  unfold LamK1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mmul, mT, mdiag, Fin.sum_univ_three] <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- The `Q₈` invariance of `PhiZ`: `PhiZ (i z) = PhiZ z` (diagonal `Λ` commutes with `diag(±1)`). -/
theorem PhiZ_I_smul (z : C2) : PhiZ (Complex.I • z) = PhiZ z := by
  unfold PhiZ
  rw [RzM_I_smul, sqNorm_I_smul]
  exact conj_deck _ _ _ (diag_conj_LamK1 _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))

/-- `PhiZ (J z) = PhiZ z`. -/
theorem PhiZ_Jq (z : C2) : PhiZ (Jq z) = PhiZ z := by
  unfold PhiZ
  rw [RzM_Jq, sqNorm_Jq]
  exact conj_deck _ _ _ (diag_conj_LamK1 _ _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))

/-- `PhiZ (−z) = PhiZ z`. -/
theorem PhiZ_neg (z : C2) : PhiZ (-z) = PhiZ z := by
  unfold PhiZ
  rw [RzM_neg, sqNorm_neg']

end EinsteinSmallDiameter.AHBuild
