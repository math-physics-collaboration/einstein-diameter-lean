import EinsteinSmallDiameter.AHBuild.MetricM3Aux1

/-!
# Lemma M3 (`bilY_pos`), part 2: the quadratic form at `Λ(k₁)`, the reduction by `SO(3)`, and `gField`

See `MetricM3Aux1.lean` for the route. Main result: `MetricM3Aux2.restrict_pos`, the statement of
`bilY_pos` with `bilY` unfolded.
-/

open scoped ContDiff Manifold Matrix
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

namespace MetricM3Aux2

open MetricM3Aux1

/-! ### The quadratic form at the diagonal profile -/

/-- At `Λ(k₁)`, `0 ≤ k₁ < 1`, for `X` symmetric and traceless: `G(X, X)` is the sum of four squares
`(cν/2 + c₈n²)(x₁₁ − x₂₂)² + 2cν x₁₂² + (c₃ + nc₆)x₀₁² + (c₃ − nc₆)x₀₂²` (`n = αk₁`, `0`-based). -/
theorem Gform_diag_sos {k : ℝ} (hk2 : k ^ 2 < 1) {X : M3} (hX : ∀ i j, X i j = X j i)
    (htr : X 0 0 + X 1 1 + X 2 2 = 0) :
    Gform (LamK1 k) X X =
      (cNu (k ^ 2) / 2 + c8 (k ^ 2) * (alphaC * k) ^ 2) * (X 1 1 - X 2 2) ^ 2 +
        2 * cNu (k ^ 2) * X 1 2 ^ 2 + (c3 (k ^ 2) + (alphaC * k) * c6 (k ^ 2)) * X 0 1 ^ 2 +
        (c3 (k ^ 2) - (alphaC * k) * c6 (k ^ 2)) * X 0 2 ^ 2 := by
  have h00 : X 0 0 = -X 1 1 - X 2 2 := by linarith
  rw [Gform_diag hk2, hX 1 0, hX 2 0, hX 2 1, h00]
  ring

/-- **Positivity at the diagonal profile** (bolt `k₁ = 0` included) on the tangent space
`{X symmetric, tr X = 0, tr(Λ X) = 0}`. -/
theorem diag_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {X : M3} (hX : ∀ i j, X i j = X j i)
    (htr : mtr X = 0) (hL : mtr (mmul (LamK1 k) X) = 0) (hne : X ≠ 0) :
    0 < Gform (LamK1 k) X X := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have htr' : X 0 0 + X 1 1 + X 2 2 = 0 := by
    simpa [mtr, Fin.sum_univ_three] using htr
  have hL' : lamTop (k ^ 2) * X 0 0 + (-lamTop (k ^ 2) / 2 + alphaC * k) * X 1 1 +
      (-lamTop (k ^ 2) / 2 - alphaC * k) * X 2 2 = 0 := by
    have h := hL
    unfold LamK1 at h
    rwa [mtr_diag_mul] at h
  rw [Gform_diag_sos hk2 hX htr']
  have hA := cNu_pos hk0 hk1
  have hB := c8_pos hk0 hk1
  have hP := c3_plus_pos hk0 hk1
  have hM := c3_minus_pos hk0 hk1
  have hlam := lamTop_pos hk2
  have hA1 : 0 < cNu (k ^ 2) / 2 + c8 (k ^ 2) * (alphaC * k) ^ 2 := by positivity
  have hA2 : 0 < 2 * cNu (k ^ 2) := by positivity
  have t1 := mul_nonneg hA1.le (sq_nonneg (X 1 1 - X 2 2))
  have t2 := mul_nonneg hA2.le (sq_nonneg (X 1 2))
  have t3 := mul_nonneg hP.le (sq_nonneg (X 0 1))
  have t4 := mul_nonneg hM.le (sq_nonneg (X 0 2))
  by_contra hc
  have hc' := not_lt.mp hc
  have e1 : (cNu (k ^ 2) / 2 + c8 (k ^ 2) * (alphaC * k) ^ 2) * (X 1 1 - X 2 2) ^ 2 = 0 := by linarith
  have e2 : 2 * cNu (k ^ 2) * X 1 2 ^ 2 = 0 := by linarith
  have e3 : (c3 (k ^ 2) + (alphaC * k) * c6 (k ^ 2)) * X 0 1 ^ 2 = 0 := by linarith
  have e4 : (c3 (k ^ 2) - (alphaC * k) * c6 (k ^ 2)) * X 0 2 ^ 2 = 0 := by linarith
  have d0 : X 1 1 - X 2 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp e1).resolve_left hA1.ne')
  have x12 : X 1 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp e2).resolve_left hA2.ne')
  have x01 : X 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp e3).resolve_left hP.ne')
  have x02 : X 0 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp e4).resolve_left hM.ne')
  have hlx : lamTop (k ^ 2) * X 1 1 = 0 := by
    linear_combination (-1 / 3 : ℝ) * hL' + (lamTop (k ^ 2) / 3) * htr' +
      (lamTop (k ^ 2) / 2 + alphaC * k / 3) * d0
  have x11 : X 1 1 = 0 := (mul_eq_zero.mp hlx).resolve_left hlam.ne'
  have x22 : X 2 2 = 0 := by linarith
  have x00 : X 0 0 = 0 := by linarith
  have x10 : X 1 0 = 0 := by rw [hX 1 0]; exact x01
  have x20 : X 2 0 = 0 := by rw [hX 2 0]; exact x02
  have x21 : X 2 1 = 0 := by rw [hX 2 1]; exact x12
  apply hne
  funext i j
  fin_cases i <;> fin_cases j <;> simp [x00, x01, x02, x10, x11, x12, x20, x21, x22]

/-! ### Reduction of a general point of `S⁴ ∩ Y` to the diagonal profile -/

theorem cjg_zero (A : M3) : cjg A (fun _ _ => 0) = fun _ _ => 0 := by
  funext i j
  simp [cjg, mmul]

/-- **Positivity of `Gform` on the tangent space of `S⁴` at every point of `S⁴ ∩ Y`.** -/
theorem gform_pos_of_tangent {S X : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) (hdet : -1 / (3 * Real.sqrt 6) < mdet S)
    (hX : ∀ i j, X i j = X j i) (hXtr : mtr X = 0) (hSX : mtr (mmul S X) = 0) (hne : X ≠ 0) :
    0 < Gform S X X := by
  obtain ⟨Q, hQ⟩ := spec_exists_SO3 hsym htr hn hdet
  obtain ⟨hμ0, hμ1⟩ := spec_muOfS_mem hsym htr hn hdet
  have hk0 : 0 ≤ Real.sqrt (muOfS S) := Real.sqrt_nonneg _
  have hk1 : Real.sqrt (muOfS S) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hμ1
  generalize Real.sqrt (muOfS S) = k at hQ hk0 hk1
  have hA := isOrth_ofSO3 Q
  have h1 := isOrth_left hA
  have h2 := isOrth_right hA
  have h2' : ((ofM (ofSO3 Q))ᵀ)ᵀ * (ofM (ofSO3 Q))ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact h2
  have hS : S = cjg (ofSO3 Q) (LamK1 k) := hQ
  have hXX : cjg (ofSO3 Q) (cjg (mT (ofSO3 Q)) X) = X := by
    apply ofM_inj
    rw [ofM_cjg, ofM_cjg, ofM_mT, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hΛ : LamK1 k = cjg (mT (ofSO3 Q)) S := by
    rw [hS]
    apply ofM_inj
    rw [ofM_cjg, ofM_cjg, ofM_mT, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← hXX, hS, Gform_cjg hA]
  apply diag_pos hk0 hk1
  · -- symmetry of `X' = Aᵀ X A`
    have hT : (ofM (cjg (mT (ofSO3 Q)) X))ᵀ = ofM (cjg (mT (ofSO3 Q)) X) := by
      rw [ofM_cjg, ofM_mT, Matrix.transpose_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ofM_isSymm hX, Matrix.mul_assoc]
    intro i j
    exact congrFun (congrFun hT j) i
  · rw [mtr_eq, ofM_cjg, ofM_mT, conj_trace h2', ← mtr_eq]
    exact hXtr
  · rw [hΛ, mtr_eq, ofM_mmul, ofM_cjg, ofM_cjg, ofM_mT, conj_mul h2', conj_trace h2', ← ofM_mmul,
      ← mtr_eq]
    exact hSX
  · intro h
    apply hne
    rw [← hXX, h]
    exact cjg_zero _

/-! ### `gField y v v = Gform (Sinv y) (dSinv v) (dSinv v)` -/

theorem E4_ext' {x y : E4} (h : ∀ a, ycoord a x = ycoord a y) : x = y := by
  have : (show EuclideanSpace ℝ (Fin 4) from x) = (show EuclideanSpace ℝ (Fin 4) from y) :=
    PiLp.ext fun a => h a
  exact this

theorem ycoord_basisE4 (a b : Fin 4) :
    ycoord b (basisE4 a) = (Pi.single a (1 : ℝ) : Fin 4 → ℝ) b := by
  unfold ycoord basisE4 ofCoords
  rfl

theorem v_decomp (v : E4) : v = ∑ a, ycoord a v • basisE4 a := by
  apply E4_ext'
  intro b
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, ycoord_basisE4]
  fin_cases b <;> simp [Fin.sum_univ_four]

theorem add_left' (S X X' Y : M3) : Gform S (X + X') Y = Gform S X Y + Gform S X' Y :=
  Gform_add_left S X X' Y

theorem add_right' (S X Y Y' : M3) : Gform S X (Y + Y') = Gform S X Y + Gform S X Y' :=
  Gform_add_right S X Y Y'

theorem smul_left' (S : M3) (c : ℝ) (X Y : M3) : Gform S (c • X) Y = c * Gform S X Y :=
  Gform_smul_left S c X Y

theorem smul_right' (S : M3) (c : ℝ) (X Y : M3) : Gform S X (c • Y) = c * Gform S X Y :=
  Gform_smul_right S c X Y

theorem Gform_sum_left (S Y : M3) (c : Fin 4 → ℝ) (Xs : Fin 4 → M3) :
    Gform S (∑ a, c a • Xs a) Y = ∑ a, c a * Gform S (Xs a) Y := by
  simp only [Fin.sum_univ_four]
  rw [add_left', add_left', add_left', smul_left', smul_left', smul_left', smul_left']

theorem Gform_sum_right (S X : M3) (c : Fin 4 → ℝ) (Ys : Fin 4 → M3) :
    Gform S X (∑ a, c a • Ys a) = ∑ a, c a * Gform S X (Ys a) := by
  simp only [Fin.sum_univ_four]
  rw [add_right', add_right', add_right', smul_right', smul_right', smul_right', smul_right']

theorem gField_apply (y v w : E4) :
    gField y v w = ∑ a, ∑ b, gmat y a b * (ycoord a v * ycoord b w) := by
  unfold gField
  simp

theorem gField_self (y v : E4) :
    gField y v v = Gform (Sinv y) (fderiv ℝ Sinv y v) (fderiv ℝ Sinv y v) := by
  have hX : fderiv ℝ Sinv y v = ∑ a, ycoord a v • fderiv ℝ Sinv y (basisE4 a) := by
    conv_lhs => rw [v_decomp v]
    rw [map_sum]
    simp only [map_smul]
  rw [gField_apply, hX, Gform_sum_left]
  simp only [Gform_sum_right]
  unfold gmat
  simp only [Fin.sum_univ_four]
  ring

/-- **Positivity of `gField` on `Yset`.** -/
theorem gField_pos {y : E4} (hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv y)) {v : E4} (hv : v ≠ 0) :
    0 < gField y v v := by
  rw [gField_self]
  exact gform_pos_of_tangent (Sinv_symm y) (Sinv_trace y) (Sinv_norm y) hy (dSinv_symm y v)
    (dSinv_trace y v) (dSinv_tangent y v) (dSinv_ne_zero y hv)

/-- **Lemma M3, with `bilY` unfolded.** -/
theorem restrict_pos (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) (hv : v ≠ 0) :
    0 < TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x) Yset y
      v v := by
  exact gField_pos (show ↥Yset from y).2 hv

end MetricM3Aux2

end EinsteinSmallDiameter.AHBuild
