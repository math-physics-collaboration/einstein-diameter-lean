import EinsteinSmallDiameter.AHClassical.CoeffLeaves

/-!
# Part 4: lemma D6' `contDiffAt_model` (smoothness of the explicit objects), from C3
-/

open scoped ComplexConjugate ContDiff

namespace EinsteinSmallDiameter.AHClassical.ModelDbAux4

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- `C2` as a real vector space: coordinates are smooth. -/
lemma cd_re1 : ContDiff ℝ ∞ (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
lemma cd_im1 : ContDiff ℝ ∞ (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
lemma cd_re2 : ContDiff ℝ ∞ (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
lemma cd_im2 : ContDiff ℝ ∞ (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd

lemma cd_sqNorm : ContDiff ℝ ∞ sqNorm := by
  have : sqNorm = fun z : C2 => z.1.re * z.1.re + z.1.im * z.1.im + (z.2.re * z.2.re + z.2.im * z.2.im) := by
    funext z; simp [sqNorm, Complex.normSq_apply]
  rw [this]
  exact ((cd_re1.mul cd_re1).add (cd_im1.mul cd_im1)).add ((cd_re2.mul cd_re2).add (cd_im2.mul cd_im2))


@[fun_prop] lemma cdRe {f : C2 → ℂ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => (f x).re) :=
  Complex.reCLM.contDiff.comp h
@[fun_prop] lemma cdIm {f : C2 → ℂ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => (f x).im) :=
  Complex.imCLM.contDiff.comp h
@[fun_prop] lemma cdConj {f : C2 → ℂ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => conj (f x)) :=
  Complex.conjCLE.contDiff.comp h

section forms
variable {v w : C2 → C2} {z : C2}

lemma cd_dtF (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun z' => dtF z' (v z')) := by
  unfold dtF; fun_prop

lemma cd_sigma1 (hv : ContDiff ℝ ∞ v) (hz : sqNorm z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z' => sigma1 z' (v z')) z := by
  have h : ContDiff ℝ ∞ (fun z' : C2 => -2 * (z'.1 * (v z').2 - z'.2 * (v z').1).im) := by fun_prop
  exact h.contDiffAt.div cd_sqNorm.contDiffAt hz
lemma cd_sigma2 (hv : ContDiff ℝ ∞ v) (hz : sqNorm z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z' => sigma2 z' (v z')) z := by
  have h : ContDiff ℝ ∞ (fun z' : C2 => 2 * (z'.1 * (v z').2 - z'.2 * (v z').1).re) := by fun_prop
  exact h.contDiffAt.div cd_sqNorm.contDiffAt hz
lemma cd_sigma3 (hv : ContDiff ℝ ∞ v) (hz : sqNorm z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z' => sigma3 z' (v z')) z := by
  have h : ContDiff ℝ ∞ (fun z' : C2 => -2 * (conj z'.1 * (v z').1 + conj z'.2 * (v z').2).im) := by
    fun_prop
  exact h.contDiffAt.div cd_sqNorm.contDiffAt hz

/-- A coefficient function smooth on `(π, ∞)`, composed with `t = |z|²`. -/
lemma cd_coeff {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi Real.pi)) (hz : Real.pi < sqNorm z) :
    ContDiffAt ℝ ∞ (fun z' => f (sqNorm z')) z :=
  ContDiffAt.comp z (hf.contDiffAt (Ioi_mem_nhds hz)) cd_sqNorm.contDiffAt

lemma cd_gT (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hz : Real.pi < sqNorm z) :
    ContDiffAt ℝ ∞ (fun z' => gT z' (v z') (w z')) z := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have ht : sqNorm z ≠ 0 := hpos.ne'
  obtain ⟨c1, c2, c3, -⟩ := CoeffLeaves.contDiffOn_coeffs
  have hb2 : ContDiffAt ℝ ∞ (fun z' => bSqT (sqNorm z') / sqNorm z' ^ 2) z :=
    (cd_coeff c2 hz).div (cd_sqNorm.contDiffAt.pow 2) (pow_ne_zero 2 ht)
  have key : (fun z' => gT z' (v z') (w z')) = fun z' =>
      bSqT (sqNorm z') / sqNorm z' ^ 2 * (dtF z' (v z') * dtF z' (w z')) +
      aSqT (sqNorm z') * (sigma1 z' (v z') * sigma1 z' (w z')) +
      bSqT (sqNorm z') * (sigma2 z' (v z') * sigma2 z' (w z')) +
      cSqT (sqNorm z') * (sigma3 z' (v z') * sigma3 z' (w z')) := rfl
  rw [key]
  exact ((hb2.mul ((cd_dtF hv).contDiffAt.mul (cd_dtF hw).contDiffAt)).add
    ((cd_coeff c1 hz).mul ((cd_sigma1 hv ht).mul (cd_sigma1 hw ht)))).add
    ((cd_coeff c2 hz).mul ((cd_sigma2 hv ht).mul (cd_sigma2 hw ht))) |>.add
    ((cd_coeff c3 hz).mul ((cd_sigma3 hv ht).mul (cd_sigma3 hw ht)))

end forms

lemma cd_Xgen (j : Fin 3) : ContDiff ℝ ∞ (Xgen j) := by
  fin_cases j
  · have : Xgen 0 = fun z => (Complex.I * z.2 / 2, Complex.I * z.1 / 2) := by funext z; simp [Xgen]
    rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, this]; fun_prop
  · have : Xgen 1 = fun z => (z.2 / 2, -z.1 / 2) := by funext z; simp [Xgen]
    rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, this]; fun_prop
  · have : Xgen 2 = fun z => (Complex.I * z.1 / 2, -(Complex.I * z.2) / 2) := by funext z; simp [Xgen]
    rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, this]; fun_prop

end EinsteinSmallDiameter.AHClassical.ModelDbAux4
