import EinsteinSmallDiameter.AHBuild.Defs

/-!
# L7: equivariance, bilinearity, symmetry and the diagonal evaluation of `Gform`

No hypothesis "`S ∈ S⁴`" is
needed for equivariance: `lamTopOfDet` depends on `det S` only.

* `cjg A S = A S Aᵀ`, `IsOrth A` (both products with the transpose are `1`), `isOrth_ofSO3`;
* `mdet_cjg`, `muOfS_cjg`, `projP_cjg`, `normN_cjg`, `Gform_cjg`;
* `Gform_add_left/right`, `Gform_smul_left/right`, `Gform_symm` (for symmetric `S, X, Y`);
* diagonal evaluation: `lamTopOfDet_eq`, `projP_LamK1`, `normN_LamK1`, `muOfS_LamK1`, `Gform_diag`
  (entries of `X, Y` abstract, `0`-based indices, `n = αk₁`).
-/

namespace EinsteinSmallDiameter.AHBuild

open scoped Matrix
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

/-- Conjugation `A S Aᵀ`. -/
def cjg (A S : M3) : M3 := mmul (mmul A S) (mT A)

/-- `A` is orthogonal. -/
def IsOrth (A : M3) : Prop := mmul (mT A) A = mId ∧ mmul A (mT A) = mId

/-- Symmetric `3 × 3` matrix. -/
def IsSymm (S : M3) : Prop := ∀ i j, S i j = S j i

/-! ### Bridge to `Matrix` -/

/-- `M3` as a `Matrix`. -/
def ofM (A : M3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of A

theorem ofM_inj {A B : M3} (h : ofM A = ofM B) : A = B := by
  funext i j
  exact congrFun (congrFun h i) j

theorem ofM_mmul (A B : M3) : ofM (mmul A B) = ofM A * ofM B := by
  ext i j
  simp [ofM, mmul, Matrix.mul_apply]

theorem ofM_mT (A : M3) : ofM (mT A) = (ofM A)ᵀ := by
  ext i j
  simp [ofM, mT]

theorem ofM_mId : ofM mId = 1 := by
  ext i j
  simp [ofM, mId, Matrix.one_apply]

theorem ofM_add (A B : M3) : ofM (A + B) = ofM A + ofM B := by
  ext i j
  simp [ofM]

theorem ofM_sub (A B : M3) : ofM (A - B) = ofM A - ofM B := by
  ext i j
  simp [ofM]

theorem ofM_smul (c : ℝ) (A : M3) : ofM (c • A) = c • ofM A := by
  ext i j
  simp [ofM]

theorem ofM_fun_add (A B : M3) : ofM (fun i j => A i j + B i j) = ofM A + ofM B := by
  ext i j
  simp [ofM]

theorem ofM_fun_smul (c : ℝ) (A : M3) : ofM (fun i j => c * A i j) = c • ofM A := by
  ext i j
  simp [ofM]

theorem mtr_eq (A : M3) : mtr A = Matrix.trace (ofM A) := by
  simp [mtr, ofM, Matrix.trace]

theorem mdet_eq (A : M3) : mdet A = Matrix.det (ofM A) := rfl

theorem ofM_cjg (A S : M3) : ofM (cjg A S) = ofM A * ofM S * (ofM A)ᵀ := by
  simp [cjg, ofM_mmul, ofM_mT]

theorem ofM_mdiag (a b c : ℝ) :
    ofM (mdiag a b c) = Matrix.diagonal ![a, b, c] := by
  ext i j
  simp [ofM, mdiag, Matrix.diagonal_apply]

theorem isOrth_left {A : M3} (hA : IsOrth A) : (ofM A)ᵀ * ofM A = 1 := by
  have := congrArg ofM hA.1
  rwa [ofM_mmul, ofM_mT, ofM_mId] at this

theorem isOrth_right {A : M3} (hA : IsOrth A) : ofM A * (ofM A)ᵀ = 1 := by
  have := congrArg ofM hA.2
  rwa [ofM_mmul, ofM_mT, ofM_mId] at this

/-- A matrix of `SO(3)` is orthogonal. -/
theorem isOrth_ofSO3 (A : SO3) : IsOrth (ofSO3 A) := by
  have hA := A.2.1
  have h1 : (A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have e : ofM (ofSO3 A) = (A : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; rfl
  constructor
  · apply ofM_inj
    rw [ofM_mmul, ofM_mT, ofM_mId, e]; exact h2
  · apply ofM_inj
    rw [ofM_mmul, ofM_mT, ofM_mId, e]; exact h1

/-- `det (A S Aᵀ) = det S`. -/
theorem mdet_cjg {A : M3} (hA : IsOrth A) (S : M3) : mdet (cjg A S) = mdet S := by
  have h := isOrth_left hA
  rw [mdet_eq, mdet_eq, ofM_cjg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h2 : Matrix.det (ofM A) * Matrix.det (ofM A) = 1 := by
    have := congrArg Matrix.det (isOrth_right hA)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  calc Matrix.det (ofM A) * Matrix.det (ofM S) * Matrix.det (ofM A)
      = (Matrix.det (ofM A) * Matrix.det (ofM A)) * Matrix.det (ofM S) := by ring
    _ = _ := by rw [h2, one_mul]

/-- `μ` is invariant. -/
theorem muOfS_cjg {A : M3} (hA : IsOrth A) (S : M3) : muOfS (cjg A S) = muOfS S := by
  unfold muOfS
  rw [mdet_cjg hA]

theorem conj_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1)
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) : (A * X * Aᵀ) * (A * Y * Aᵀ) = A * (X * Y) * Aᵀ := by
  have h : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * (A * M) = M := by
    intro M; rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h]

theorem conj_trace {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.trace (A * X * Aᵀ) = Matrix.trace X := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hA, Matrix.mul_one]

theorem conj_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) : A * 1 * Aᵀ = 1 := by
  rw [Matrix.mul_one, hA]

/-- `projP (A S Aᵀ) = A (projP S) Aᵀ`. -/
theorem projP_cjg {A : M3} (hA : IsOrth A) (S : M3) : projP (cjg A S) = cjg A (projP S) := by
  have h := isOrth_left hA
  have h' := isOrth_right hA
  apply ofM_inj
  unfold projP
  simp only [mdet_cjg hA, ofM_smul, ofM_add, ofM_mmul, ofM_mId, ofM_cjg, conj_mul h]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_one, h']

/-- `normN (A S Aᵀ) = A (normN S) Aᵀ`. -/
theorem normN_cjg {A : M3} (hA : IsOrth A) (S : M3) : normN (cjg A S) = cjg A (normN S) := by
  have h' := isOrth_right hA
  apply ofM_inj
  unfold normN
  simp only [mdet_cjg hA, projP_cjg hA, ofM_smul, ofM_add, ofM_sub, ofM_mId, ofM_cjg]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one, h']

theorem mId_sub_cjg {A : M3} (hA : IsOrth A) (P : M3) : mId - cjg A P = cjg A (mId - P) := by
  have h' := isOrth_right hA
  apply ofM_inj
  simp only [ofM_sub, ofM_mId, ofM_cjg]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one, h']

/-- **Equivariance of the ambient form.** -/
theorem Gform_cjg {A : M3} (hA : IsOrth A) (S X Y : M3) :
    Gform (cjg A S) (cjg A X) (cjg A Y) = Gform S X Y := by
  have h := isOrth_left hA
  unfold Gform
  simp only [muOfS_cjg hA, projP_cjg hA, normN_cjg hA, mId_sub_cjg hA]
  simp only [mtr_eq, ofM_mmul, ofM_cjg, conj_mul h, conj_trace h]

/-! ### Bilinearity -/

/-- Additivity in the first slot. -/
theorem Gform_add_left (S X X' Y : M3) :
    Gform S (fun i j => X i j + X' i j) Y = Gform S X Y + Gform S X' Y := by
  unfold Gform
  simp only [mtr_eq, ofM_mmul, ofM_fun_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Additivity in the second slot. -/
theorem Gform_add_right (S X Y Y' : M3) :
    Gform S X (fun i j => Y i j + Y' i j) = Gform S X Y + Gform S X Y' := by
  unfold Gform
  simp only [mtr_eq, ofM_mmul, ofM_fun_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Homogeneity in the first slot. -/
theorem Gform_smul_left (S : M3) (c : ℝ) (X Y : M3) :
    Gform S (fun i j => c * X i j) Y = c * Gform S X Y := by
  unfold Gform
  simp only [mtr_eq, ofM_mmul, ofM_fun_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Homogeneity in the second slot. -/
theorem Gform_smul_right (S : M3) (c : ℝ) (X Y : M3) :
    Gform S X (fun i j => c * Y i j) = c * Gform S X Y := by
  unfold Gform
  simp only [mtr_eq, ofM_mmul, ofM_fun_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- The zero matrix in the first slot. -/
theorem Gform_zero_left (S Y : M3) : Gform S (fun _ _ => 0) Y = 0 := by
  have := Gform_smul_left S 0 Y Y
  simpa using this

/-- The zero matrix in the second slot. -/
theorem Gform_zero_right (S X : M3) : Gform S X (fun _ _ => 0) = 0 := by
  have := Gform_smul_right S 0 X X
  simpa using this

/-! ### Symmetry -/

theorem ofM_isSymm {S : M3} (hS : IsSymm S) : (ofM S)ᵀ = ofM S := by
  ext i j
  exact hS j i

theorem trace4_symm {P X Q Y : Matrix (Fin 3) (Fin 3) ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hX : Xᵀ = X)
    (hY : Yᵀ = Y) : Matrix.trace (P * X * Q * Y) = Matrix.trace (P * Y * Q * X) := by
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, hP, hQ, hX, hY]
  have := Matrix.trace_mul_comm (Y * Q * X) P
  simp only [Matrix.mul_assoc] at this ⊢
  exact this

theorem projP_symm {S : M3} (hS : IsSymm S) : (ofM (projP S))ᵀ = ofM (projP S) := by
  have h := ofM_isSymm hS
  unfold projP
  simp only [ofM_smul, ofM_add, ofM_mmul, ofM_mId, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, h, Matrix.transpose_one]

theorem normN_symm {S : M3} (hS : IsSymm S) : (ofM (normN S))ᵀ = ofM (normN S) := by
  have h := ofM_isSymm hS
  have hp := projP_symm hS
  unfold normN
  simp only [ofM_smul, ofM_add, ofM_sub, ofM_mId, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_sub, h, hp, Matrix.transpose_one]

/-- **Symmetry** for symmetric `S, X, Y` (`projP S`, `normN S` are then symmetric). -/
theorem Gform_symm {S X Y : M3} (hS : IsSymm S) (hX : IsSymm X) (hY : IsSymm Y) :
    Gform S X Y = Gform S Y X := by
  have hX' := ofM_isSymm hX
  have hY' := ofM_isSymm hY
  have hp := projP_symm hS
  have hq : (ofM (mId - projP S))ᵀ = ofM (mId - projP S) := by
    simp only [ofM_sub, ofM_mId, Matrix.transpose_sub, Matrix.transpose_one, hp]
  have hn := normN_symm hS
  unfold Gform
  simp only [mtr_eq, ofM_mmul]
  rw [trace4_symm hq hq hX' hY', trace4_symm hp hq hX' hY']
  ring

/-! ### Diagonal evaluation -/

/-- `lamTopOfDet` is the inverse of `x ↦ x³ − x/2` on `(1/√6, ∞)`. -/
theorem lamTopOfDet_eq {x d : ℝ} (hx : 1 / Real.sqrt 6 < x) (hd : x ^ 3 - x / 2 = d) :
    lamTopOfDet d = x := by
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hex : ∃ x : ℝ, 1 / Real.sqrt 6 < x ∧ x ^ 3 - x / 2 = d := ⟨x, hx, hd⟩
  unfold lamTopOfDet
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  set y := hex.choose
  have hq : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
    rw [div_pow, hs]; norm_num
  have hp : 0 < 1 / Real.sqrt 6 := by positivity
  have hx2 : 1 / 6 < x ^ 2 := by nlinarith
  have hy2 : 1 / 6 < y ^ 2 := by nlinarith
  have hxy : 1 / 6 < x * y := by nlinarith
  have : (y - x) * (y ^ 2 + y * x + x ^ 2 - 1 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · nlinarith

theorem mdet_mdiag (a b c : ℝ) : mdet (mdiag a b c) = a * b * c := by
  rw [mdet_eq, ofM_mdiag, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

theorem lamTop_sq {μ : ℝ} (h : μ ≤ 4 / 3) : lamTop μ ^ 2 = 2 / 3 - μ / 2 := by
  unfold lamTop
  exact Real.sq_sqrt (by linarith)

theorem alphaC_sq : alphaC ^ 2 = 3 / 8 := by
  unfold alphaC
  exact Real.sq_sqrt (by norm_num)

/-- `det Λ(k₁) = λ₁³ − λ₁/2`, `λ₁ = lamTop (k₁²)`. -/
theorem mdet_LamK1 (k1 : ℝ) :
    mdet (LamK1 k1) = lamTop (k1 ^ 2) ^ 3 - lamTop (k1 ^ 2) / 2 := by
  unfold LamK1
  rw [mdet_mdiag]
  by_cases h : k1 ^ 2 ≤ 4 / 3
  · have ha2 := lamTop_sq h
    have hα := alphaC_sq
    linear_combination (-(k1 ^ 2) * lamTop (k1 ^ 2)) * hα + (-(3 / 4) * lamTop (k1 ^ 2)) * ha2
  · have : lamTop (k1 ^ 2) = 0 := by
      unfold lamTop
      exact Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [this]; ring

theorem lamTop_gt {k1 : ℝ} (hk : k1 ^ 2 < 1) : 1 / Real.sqrt 6 < lamTop (k1 ^ 2) := by
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have ha0 : 0 ≤ lamTop (k1 ^ 2) := Real.sqrt_nonneg _
  have ha2 := lamTop_sq (show k1 ^ 2 ≤ 4 / 3 by linarith)
  rw [div_lt_iff₀ hs0]
  by_contra hc
  push_neg at hc
  have : (lamTop (k1 ^ 2) * Real.sqrt 6) ^ 2 ≤ 1 := by
    have := mul_nonneg ha0 hs0.le
    nlinarith
  have h6 : (lamTop (k1 ^ 2) * Real.sqrt 6) ^ 2 = 6 * lamTop (k1 ^ 2) ^ 2 := by
    rw [mul_pow, hs]; ring
  nlinarith [sq_nonneg k1]

/-- For `k₁² < 1`: `lamTopOfDet (det Λ(k₁)) = lamTop (k₁²)`. -/
theorem lamTopOfDet_LamK1 {k1 : ℝ} (hk : k1 ^ 2 < 1) :
    lamTopOfDet (mdet (LamK1 k1)) = lamTop (k1 ^ 2) :=
  lamTopOfDet_eq (lamTop_gt hk) (mdet_LamK1 k1).symm

/-- `μ(Λ(k₁)) = k₁²`. -/
theorem muOfS_LamK1 {k1 : ℝ} (hk : k1 ^ 2 < 1) : muOfS (LamK1 k1) = k1 ^ 2 := by
  unfold muOfS
  rw [lamTopOfDet_LamK1 hk, lamTop_sq (show k1 ^ 2 ≤ 4 / 3 by linarith)]
  ring

theorem mmul_mdiag (a b c a' b' c' : ℝ) :
    mmul (mdiag a b c) (mdiag a' b' c') = mdiag (a * a') (b * b') (c * c') := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mmul, mdiag, Fin.sum_univ_three]

/-- `P(Λ(k₁)) = diag(1, 0, 0)`. -/
theorem projP_LamK1 {k1 : ℝ} (hk : k1 ^ 2 < 1) : projP (LamK1 k1) = mdiag 1 0 0 := by
  have ha2 := lamTop_sq (show k1 ^ 2 ≤ 4 / 3 by linarith)
  have hα := alphaC_sq
  unfold projP
  simp only [lamTopOfDet_LamK1 hk]
  unfold LamK1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mmul, mdiag, mId, Fin.sum_univ_three]
  · have hne : 3 * lamTop (k1 ^ 2) ^ 2 - 2⁻¹ ≠ 0 := by rw [ha2]; nlinarith
    have : lamTop (k1 ^ 2) * lamTop (k1 ^ 2) + lamTop (k1 ^ 2) * lamTop (k1 ^ 2) +
        (lamTop (k1 ^ 2) ^ 2 - 2⁻¹) = 3 * lamTop (k1 ^ 2) ^ 2 - 2⁻¹ := by ring
    rw [this, inv_mul_cancel₀ hne]
  · right
    linear_combination (3 / 4) * ha2 + k1 ^ 2 * hα
  · right
    linear_combination (3 / 4) * ha2 + k1 ^ 2 * hα

/-- `N(Λ(k₁)) = diag(0, αk₁, −αk₁)`. -/
theorem normN_LamK1 {k1 : ℝ} (hk : k1 ^ 2 < 1) :
    normN (LamK1 k1) = mdiag 0 (alphaC * k1) (-(alphaC * k1)) := by
  unfold normN
  simp only [lamTopOfDet_LamK1 hk, projP_LamK1 hk]
  unfold LamK1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mdiag, mId] <;> ring

theorem mtr_diag_mul (a b c : ℝ) (X : M3) :
    mtr (mmul (mdiag a b c) X) = a * X 0 0 + b * X 1 1 + c * X 2 2 := by
  simp [mtr, mmul, mdiag, Fin.sum_univ_three]

theorem mtr_mul_diag (a b c : ℝ) (X : M3) :
    mtr (mmul X (mdiag a b c)) = a * X 0 0 + b * X 1 1 + c * X 2 2 := by
  simp [mtr, mmul, mdiag, Fin.sum_univ_three]
  ring

theorem mtr4_diag (a b c a' b' c' : ℝ) (X Y : M3) :
    mtr (mmul (mmul (mmul (mdiag a b c) X) (mdiag a' b' c')) Y) =
      a * a' * X 0 0 * Y 0 0 + a * b' * X 0 1 * Y 1 0 + a * c' * X 0 2 * Y 2 0 +
      b * a' * X 1 0 * Y 0 1 + b * b' * X 1 1 * Y 1 1 + b * c' * X 1 2 * Y 2 1 +
      c * a' * X 2 0 * Y 0 2 + c * b' * X 2 1 * Y 1 2 + c * c' * X 2 2 * Y 2 2 := by
  simp [mtr, mmul, mdiag, Fin.sum_univ_three]
  ring

theorem mId_sub_diag : mId - mdiag 1 0 0 = mdiag 0 1 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mdiag, mId]

/-- **Evaluation of `Gform` at the diagonal profile** `Λ(k₁)`, `k₁² < 1`, for ARBITRARY matrices `X, Y`
(entries `X i j`, `0`-based; `n = αk₁`, coefficients at `μ = k₁²`):
`G = c_ν (x₂₂y₂₂ + x₂₃y₃₂ + x₃₂y₂₃ + x₃₃y₃₃ − x₁₁y₁₁/2) + c₈ n² (x₂₂ − x₃₃)(y₂₂ − y₃₃)
 + c₃ (x₁₂y₂₁ + x₁₃y₃₁) + c₆ n (x₂₁y₁₂ − x₃₁y₁₃ + y₂₁x₁₂ − y₃₁x₁₃)/2` (1-based names in the formula). -/
theorem Gform_diag {k1 : ℝ} (hk : k1 ^ 2 < 1) (X Y : M3) :
    Gform (LamK1 k1) X Y =
      cNu (k1 ^ 2) * (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 + X 2 1 * Y 1 2 + X 2 2 * Y 2 2 - X 0 0 * Y 0 0 / 2) +
      c8 (k1 ^ 2) * ((alphaC * k1) ^ 2 * ((X 1 1 - X 2 2) * (Y 1 1 - Y 2 2))) +
      c3 (k1 ^ 2) * (X 0 1 * Y 1 0 + X 0 2 * Y 2 0) +
      c6 (k1 ^ 2) * ((alphaC * k1) *
        ((X 1 0 * Y 0 1 - X 2 0 * Y 0 2 + Y 1 0 * X 0 1 - Y 2 0 * X 0 2) / 2)) := by
  unfold Gform
  simp only [muOfS_LamK1 hk, projP_LamK1 hk, normN_LamK1 hk, mId_sub_diag, mtr4_diag,
    mtr_diag_mul]
  ring

end EinsteinSmallDiameter.AHBuild
