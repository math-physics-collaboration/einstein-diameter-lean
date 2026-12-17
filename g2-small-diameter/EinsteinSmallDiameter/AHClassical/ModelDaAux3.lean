import EinsteinSmallDiameter.AHClassical.ModelDaAux2

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDaAux3

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

lemma Xgen_add (j : Fin 3) (z w : C2) : Xgen j (z + w) = Xgen j z + Xgen j w := by
  fin_cases j <;> ext <;> simp [Xgen] <;> ring

lemma Xgen_smul (j : Fin 3) (c : ℝ) (z : C2) : Xgen j (c • z) = c • Xgen j z := by
  fin_cases j <;> ext <;> simp [Xgen] <;> ring

lemma Xgen_I (j : Fin 3) (z : C2) : Xgen j (Complex.I • z) = Complex.I • Xgen j z := by
  fin_cases j <;> ext <;> simp [Xgen] <;> ring

/-- `Ls j s` as a real-linear map. -/
noncomputable def LsLin (j : Fin 3) (s : ℝ) : C2 →ₗ[ℝ] C2 where
  toFun := Ls j s
  map_add' z w := by
    ext <;> simp [Ls, Xgen_add] <;> ring
  map_smul' c z := by
    ext <;> simp [Ls, Xgen_smul] <;> ring

lemma Ls_apply (j : Fin 3) (s : ℝ) (z : C2) : Ls j s z = (Real.cos (s / 2) : ℂ) • z + (2 * Real.sin (s / 2) : ℂ) • Xgen j z := rfl

lemma Ls_I (j : Fin 3) (s : ℝ) (z : C2) : Ls j s (Complex.I • z) = Complex.I • Ls j s z := by
  rw [Ls_apply, Ls_apply, Xgen_I]
  simp only [smul_add, smul_comm Complex.I]

lemma Xgen_J (j : Fin 3) (z : C2) : Xgen j (Jq z) = Jq (Xgen j z) := by
  fin_cases j <;> ext <;> simp [Xgen, Jq, EndModel.J, map_ofNat] <;> ring

lemma Ls_J (j : Fin 3) (s : ℝ) (z : C2) : Ls j s (Jq z) = Jq (Ls j s z) := by
  rw [Ls_apply, Ls_apply, Xgen_J]
  generalize Real.cos (s / 2) = c
  generalize Real.sin (s / 2) = d
  ext <;> simp [Jq, EndModel.J, map_ofNat] <;> ring

lemma sq_Ls (j : Fin 3) (c d x1 y1 x2 y2 : ℝ) (h : c^2 + d^2 = 1) :
    sqNorm ((c : ℂ) • ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2) + (2 * (d : ℂ)) • Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩))
      = sqNorm ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2) := by
  fin_cases j <;>
  · simp [sqNorm, Xgen, Complex.normSq_apply]
    linear_combination (x1^2+y1^2+x2^2+y2^2) * h

lemma xh_Ls (j : Fin 3) (s c d x1 y1 x2 y2 : ℝ) (h : c^2 + d^2 = 1)
    (hc : Real.cos s = c^2 - d^2) (hs : Real.sin s = 2 * c * d) :
    xh ((c : ℂ) • ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2) + (2 * (d : ℂ)) • Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩))
      = Matrix.mulVec (rotAxis j s) (xh ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2)) := by
  fin_cases j <;> ext i <;> fin_cases i <;>
  · simp [xh, Xgen, rotAxis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.normSq_apply,
      map_div₀, map_ofNat, hc, hs]
    have hc2 : c^2 = 1 - d^2 := by linarith
    ring_nf
    try simp only [hc2]
    try ring

lemma half_angle (s : ℝ) :
    Real.cos (s / 2) ^ 2 + Real.sin (s / 2) ^ 2 = 1 ∧
    Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 ∧
    Real.sin s = 2 * Real.cos (s / 2) * Real.sin (s / 2) := by
  have h1 := Real.cos_two_mul (s / 2)
  have h2 := Real.sin_two_mul (s / 2)
  rw [show 2 * (s / 2) = s by ring] at h1 h2
  have h := Real.cos_sq_add_sin_sq (s / 2)
  refine ⟨h, ?_, ?_⟩ <;> [linarith; linarith]

/-- D9. -/
theorem Ls_spec' (j : Fin 3) (s : ℝ) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, L z = Ls j s z) ∧ (∀ z, sqNorm (L z) = sqNorm z) ∧
      (∀ z, L (Complex.I • z) = Complex.I • L z) ∧ (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec ((rotSO3 j s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z) := by
  obtain ⟨h, hc, hs⟩ := half_angle s
  refine ⟨LinearMap.toContinuousLinearMap (LsLin j s), fun z ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
    exact sq_Ls j _ _ x1 y1 x2 y2 h
  · intro z; exact Ls_I j s z
  · intro z; exact Ls_J j s z
  · intro z
    rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
    exact xh_Ls j s _ _ x1 y1 x2 y2 h hc hs

/-- D9'. -/
theorem hasDerivAt_Ls' (j : Fin 3) (z : C2) : HasDerivAt (fun s ↦ Ls j s z) (Xgen j z) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((Real.cos (s / 2) : ℝ) : ℂ)) ((-(Real.sin (0 / 2) * (1 / 2)) : ℝ) : ℂ) 0 := by
    have : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(Real.sin (0 / 2)) * (1 / 2)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const 2).cos
      simpa using this
    simpa using this.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ ((2 * Real.sin (s / 2) : ℝ) : ℂ)) ((2 * (Real.cos (0 / 2) * (1 / 2)) : ℝ) : ℂ) 0 := by
    have : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (s / 2)) (2 * (Real.cos (0 / 2) * (1 / 2))) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).div_const 2).sin).const_mul 2
      simpa using this
    exact this.ofReal_comp
  have := (h1.smul_const z).add (h2.smul_const (Xgen j z))
  convert this using 1
  · ext s <;> simp [Ls]
  · simp

end EinsteinSmallDiameter.AHClassical.ModelDaAux3
