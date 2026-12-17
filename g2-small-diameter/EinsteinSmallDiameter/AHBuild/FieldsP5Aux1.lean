import EinsteinSmallDiameter.AHBuild.Space
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Frame

/-!
# Fields, lemma P5: the fibres of the parametrization are the `Q₈` orbits

Stated for `paramE4` (the definition `paramY` lives in `Fields.lean`, which this file must not import);
`param_eq_iff_of` transfers the result to any `p : C2 → AHY` with `toE4 (p z) = paramE4 z` on `{|z|² > π}`.

* `RzM_two_to_one`: `R(u) = R(u')`, `|u| = |u'| ≠ 0` ⇒ `u' = ±u`;
* `frame_D2`: `R Λ Rᵀ = R' Λ R'ᵀ` with `R, R' ∈ SO(3)`, `Λ` diagonal with distinct entries ⇒ `R' = R D`, `D ∈ D₂`;
* `paramE4_eq_iff`: for `|z|², |z'|² > π`, `paramE4 z = paramE4 z' ↔ Q8Rel z z'`.

Note: (`i^k z`, `i^k J z` give exactly `D₂`, each element twice, as `±u`).
-/

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.FieldsP5Aux1

/-! ### The map `S³ → SO(3)` is two-to-one -/

open ModelD6Aux1 in
lemma Pm_eq_of_RzM_eq {u u' : C2} (h : RzM u = RzM u') (hn : sqNorm u = sqNorm u')
    (h0 : sqNorm u ≠ 0) (j l : Fin 3) : Pm u j l = Pm u' j l := by
  have := congrFun (congrFun h j) l
  simp only [RzM, Rz_apply] at this
  rw [hn] at this h0
  exact mul_left_cancel₀ (inv_ne_zero h0) this

open ModelD6Aux1 in
/-- **Two-to-one.** `R(u) = R(u')` and `|u|² = |u'|² ≠ 0` imply `u' = ±u`. -/
theorem RzM_two_to_one {u u' : C2} (h : RzM u = RzM u') (hn : sqNorm u = sqNorm u')
    (h0 : sqNorm u ≠ 0) : u' = u ∨ u' = -u := by
  have hP := Pm_eq_of_RzM_eq h hn h0
  have hd : u.1 ^ 2 - u.2 ^ 2 = u'.1 ^ 2 - u'.2 ^ 2 := by
    apply Complex.ext
    · have := hP 0 0; rwa [Pm_00, Pm_00] at this
    · have := hP 0 1; rwa [Pm_01, Pm_01] at this
  have hs : u.1 ^ 2 + u.2 ^ 2 = u'.1 ^ 2 + u'.2 ^ 2 := by
    apply Complex.ext
    · have := hP 1 1; rwa [Pm_11, Pm_11] at this
    · have := hP 1 0; rw [Pm_10, Pm_10] at this; linarith
  have hp : u.1 * u.2 = u'.1 * u'.2 := by
    apply Complex.ext
    · have := hP 2 0; rw [Pm_20, Pm_20] at this; linarith
    · have := hP 2 1; rw [Pm_21, Pm_21] at this; linarith
  have ha : u'.1 ^ 2 = u.1 ^ 2 := by linear_combination (-hd - hs) / 2
  have hb : u'.2 ^ 2 = u.2 ^ 2 := by linear_combination (hd - hs) / 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with ha' | ha' <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hb' | hb'
  · exact Or.inl (Prod.ext ha' hb')
  · -- `a' = a`, `b' = −b`: `ab = 0`
    rw [ha', hb'] at hp
    have h2 : u.1 * u.2 = 0 := by linear_combination hp / 2
    rcases mul_eq_zero.mp h2 with h1 | h1
    · right; refine Prod.ext ?_ ?_
      · simp [ha', h1]
      · simp [hb']
    · left; refine Prod.ext ha' ?_
      simp [hb', h1]
  · rw [ha', hb'] at hp
    have h2 : u.1 * u.2 = 0 := by linear_combination hp / 2
    rcases mul_eq_zero.mp h2 with h1 | h1
    · left; refine Prod.ext ?_ hb'
      simp [ha', h1]
    · right; refine Prod.ext ?_ ?_
      · simp [ha']
      · simp [hb', h1]
  · right; exact Prod.ext (by simp [ha']) (by simp [hb'])

/-! ### Frames with the same conjugate of a distinct diagonal matrix differ by `D₂` -/

lemma mdiag_mul (a b c a' b' c' : ℝ) :
    mmul (mdiag a b c) (mdiag a' b' c') = mdiag (a * a') (b * b') (c * c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mmul, mdiag]

lemma mdiag_one : mdiag 1 1 1 = mId := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mdiag, mId]

lemma mdet_toMat (A : M3) : mdet A = Matrix.det (toMat A) := rfl

/-- Off-diagonal entries of a matrix commuting with a diagonal matrix with distinct entries vanish. -/
lemma offdiag_eq_zero {D : M3} {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : mmul D (mdiag a b c) = mmul (mdiag a b c) D) :
    D 0 1 = 0 ∧ D 0 2 = 0 ∧ D 1 0 = 0 ∧ D 1 2 = 0 ∧ D 2 0 = 0 ∧ D 2 1 = 0 := by
  have e : ∀ i j, mmul D (mdiag a b c) i j = mmul (mdiag a b c) D i j := fun i j =>
    congrFun (congrFun h i) j
  have h01 := e 0 1; have h02 := e 0 2; have h10 := e 1 0
  have h12 := e 1 2; have h20 := e 2 0; have h21 := e 2 1
  simp [mmul, mdiag] at h01 h02 h10 h12 h20 h21
  have k : ∀ x y d : ℝ, x ≠ y → d * y = x * d → d = 0 := fun x y d hxy hd => by
    have : (y - x) * d = 0 := by linear_combination hd
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hxy))
  exact ⟨k _ _ _ hab h01, k _ _ _ hac h02, k _ _ _ (Ne.symm hab) h10, k _ _ _ hbc h12,
    k _ _ _ (Ne.symm hac) h20, k _ _ _ (Ne.symm hbc) h21⟩

/-- **D₂.** If `R, R'` are orthogonal of determinant `1` and `R Λ Rᵀ = R' Λ R'ᵀ` for `Λ = diag(a, b, c)` with
distinct entries, then `R' = R D` with `D` one of the four diagonal matrices of `D₂`. -/
theorem frame_D2 {R R' : M3} (hR : IsOrth R) (hR' : IsOrth R') (hdR : mdet R = 1) (hdR' : mdet R' = 1)
    {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : mmul (mmul R (mdiag a b c)) (mT R) = mmul (mmul R' (mdiag a b c)) (mT R')) :
    R' = R ∨ R' = mmul R (mdiag (-1) (-1) 1) ∨ R' = mmul R (mdiag (-1) 1 (-1)) ∨
      R' = mmul R (mdiag 1 (-1) (-1)) := by
  set D : M3 := mmul (mT R) R' with hD
  set L : M3 := mdiag a b c with hL
  have hA1 : (toMat R).transpose * toMat R = 1 := by
    rw [← toMat_mT, ← toMat_mmul, hR.1]; ext i j; simp [toMat, mId, Matrix.one_apply]
  have hA2 : toMat R * (toMat R).transpose = 1 := by
    rw [← toMat_mT, ← toMat_mmul, hR.2]; ext i j; simp [toMat, mId, Matrix.one_apply]
  have hB1 : (toMat R').transpose * toMat R' = 1 := by
    rw [← toMat_mT, ← toMat_mmul, hR'.1]; ext i j; simp [toMat, mId, Matrix.one_apply]
  have hB2 : toMat R' * (toMat R').transpose = 1 := by
    rw [← toMat_mT, ← toMat_mmul, hR'.2]; ext i j; simp [toMat, mId, Matrix.one_apply]
  have hM : toMat R * toMat L * (toMat R).transpose = toMat R' * toMat L * (toMat R').transpose := by
    have := congrArg toMat h
    simpa only [toMat_mmul, toMat_mT] using this
  -- `D` commutes with `L`
  have hcomm : mmul D L = mmul L D := by
    apply toMat_injective
    simp only [hD, toMat_mmul, toMat_mT]
    calc (toMat R).transpose * toMat R' * toMat L
        = (toMat R).transpose * (toMat R' * toMat L * (toMat R').transpose) * toMat R' := by
          simp only [Matrix.mul_assoc, hB1, Matrix.mul_one]
      _ = (toMat R).transpose * (toMat R * toMat L * (toMat R).transpose) * toMat R' := by rw [hM]
      _ = toMat L * ((toMat R).transpose * toMat R') := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (toMat R).transpose (toMat R), hA1, Matrix.one_mul]
  obtain ⟨h01, h02, h10, h12, h20, h21⟩ := offdiag_eq_zero hab hac hbc hcomm
  -- `D` is orthogonal of determinant one
  have hDo : mmul (mT D) D = mId := by
    apply toMat_injective
    simp only [hD, toMat_mmul, toMat_mT, Matrix.transpose_mul, Matrix.transpose_transpose]
    have : (toMat R').transpose * toMat R * ((toMat R).transpose * toMat R') = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (toMat R) (toMat R).transpose, hA2, Matrix.one_mul, hB1]
    rw [this]; ext i j; simp [toMat, mId, Matrix.one_apply]
  have hDd : mdet D = 1 := by
    rw [mdet_toMat, hD, toMat_mmul, toMat_mT, Matrix.det_mul, Matrix.det_transpose, ← mdet_toMat,
      ← mdet_toMat, hdR, hdR', one_mul]
  have hsq : ∀ i, (mmul (mT D) D) i i = D i i ^ 2 := by
    intro i
    fin_cases i <;> simp [mmul, mT, Fin.sum_univ_three, h01, h02, h10, h12, h20, h21, sq]
  have s0 : D 0 0 ^ 2 = 1 := by rw [← hsq 0, hDo]; simp [mId]
  have s1 : D 1 1 ^ 2 = 1 := by rw [← hsq 1, hDo]; simp [mId]
  have s2 : D 2 2 ^ 2 = 1 := by rw [← hsq 2, hDo]; simp [mId]
  have hprod : D 0 0 * D 1 1 * D 2 2 = 1 := by
    rw [← hDd, mdet_toMat, Matrix.det_fin_three]
    simp [toMat, h01, h02, h10, h12, h20, h21]
  have hDdiag : D = mdiag (D 0 0) (D 1 1) (D 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mdiag, h01, h02, h10, h12, h20, h21]
  have hRD : R' = mmul R D := by
    apply toMat_injective
    simp only [hD, toMat_mmul, toMat_mT]
    rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
  rw [hRD, hDdiag]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s0.trans (one_pow 2).symm) with e0 | e0 <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s1.trans (one_pow 2).symm) with e1 | e1 <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s2.trans (one_pow 2).symm) with e2 | e2 <;>
  rw [e0, e1, e2] at hprod ⊢ <;> norm_num at hprod <;> simp [mdiag_one, mmul_mId_right]

/-! ### The profile has distinct diagonal entries -/

lemma alphaC_pos' : 0 < alphaC := by
  unfold alphaC
  exact Real.sqrt_pos.mpr (by norm_num)

lemma LamK1_eq (k : ℝ) :
    LamK1 k = mdiag (lamTop (k ^ 2)) (-lamTop (k ^ 2) / 2 + alphaC * k)
      (-lamTop (k ^ 2) / 2 - alphaC * k) := by
  unfold LamK1; rfl

lemma LamK1_distinct {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    lamTop (k ^ 2) ≠ -lamTop (k ^ 2) / 2 + alphaC * k ∧
      lamTop (k ^ 2) ≠ -lamTop (k ^ 2) / 2 - alphaC * k ∧
      -lamTop (k ^ 2) / 2 + alphaC * k ≠ -lamTop (k ^ 2) / 2 - alphaC * k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hl := lamTop_gt hk2
  have hs6 : (0 : ℝ) < 1 / Real.sqrt 6 := by positivity
  have hl0 : 0 < lamTop (k ^ 2) := lt_trans hs6 hl
  have hlsq := lamTop_sq (show k ^ 2 ≤ 4 / 3 by linarith)
  have ha := alphaC_pos'
  have hasq := alphaC_sq
  have hak : 0 < alphaC * k := mul_pos ha hk0
  refine ⟨fun h => ?_, fun h => by linarith, fun h => by linarith⟩
  have h3 : 3 / 2 * lamTop (k ^ 2) = alphaC * k := by linarith
  have h4 : (3 / 2 * lamTop (k ^ 2)) ^ 2 = (alphaC * k) ^ 2 := by rw [h3]
  have h5 : (3 / 2 * lamTop (k ^ 2)) ^ 2 = 9 / 4 * (2 / 3 - k ^ 2 / 2) := by rw [mul_pow, hlsq]; ring
  have h6 : (alphaC * k) ^ 2 = 3 / 8 * k ^ 2 := by rw [mul_pow, hasq]
  nlinarith

/-! ### Membership facts for `PhiZ` (copies of the `FieldsPAux1` facts, kept local) -/

lemma pos_of_pi_lt {z : C2} (hz : Real.pi < sqNorm z) : 0 < sqNorm z := lt_trans Real.pi_pos hz

noncomputable def rzSO3' {z : C2} (hz : 0 < sqNorm z) : SO3 := ⟨Rz z, ModelDaAux1.Rz_mem' hz⟩

lemma ofSO3_rzSO3' {z : C2} (hz : 0 < sqNorm z) : ofSO3 (rzSO3' hz) = RzM z := rfl

lemma ne_zero_of_pos {z : C2} (hz : 0 < sqNorm z) : z ≠ 0 := by
  rintro rfl; simp [sqNorm] at hz

lemma isOrth_RzM {z : C2} (hz : 0 < sqNorm z) : IsOrth (RzM z) :=
  ⟨RzM_transpose_mul (ne_zero_of_pos hz), RzM_mul_transpose (ne_zero_of_pos hz)⟩

lemma mdet_RzM {z : C2} (hz : 0 < sqNorm z) : mdet (RzM z) = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (ModelDaAux1.Rz_mem' hz)).2

lemma PhiZ_eq_cjg' (z : C2) : PhiZ z = cjg (RzM z) (LamK1 (k1OfT (sqNorm z))) := by
  unfold PhiZ cjg; rfl

lemma k1_sq_lt_one' {z : C2} (hz : Real.pi < sqNorm z) : k1OfT (sqNorm z) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := k1OfT_mem hz
  nlinarith

lemma onS4_PhiZ' {z : C2} (hz : Real.pi < sqNorm z) : OnS4 (PhiZ z) := by
  have h := onS4_conj (rzSO3' (pos_of_pi_lt hz)) (onS4_LamK1 (k1 := k1OfT (sqNorm z))
    (le_of_lt (lt_trans (k1_sq_lt_one' hz) (by norm_num))))
  rw [ofSO3_rzSO3'] at h
  rw [PhiZ_eq_cjg']
  exact h

/-- `x³ − x/2 ≠ −1/(3√6)` for `x > 1/√6`. -/
lemma cubic_ne {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : x ^ 3 - x / 2 ≠ -1 / (3 * Real.sqrt 6) := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := 1 / Real.sqrt 6 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hsdef, div_pow, hs]; norm_num
  have hb : -1 / (3 * Real.sqrt 6) = -(2 * s ^ 3) := by
    rw [hsdef]; field_simp; nlinarith [hs]
  rw [hb]
  have e : x ^ 3 - x / 2 + 2 * s ^ 3 = (x - s) ^ 2 * (x + 2 * s) := by
    have : x / 2 = 3 * s ^ 2 * x := by rw [hs2]; ring
    rw [this]; ring
  have hp : 0 < (x - s) ^ 2 * (x + 2 * s) := by
    apply mul_pos
    · exact pow_pos (by linarith) 2
    · linarith
  intro h
  linarith

lemma mdet_PhiZ_ne {z : C2} (hz : Real.pi < sqNorm z) : mdet (PhiZ z) ≠ -1 / (3 * Real.sqrt 6) := by
  rw [PhiZ_eq_cjg', mdet_cjg (isOrth_RzM (pos_of_pi_lt hz)), mdet_LamK1]
  exact cubic_ne (lamTop_gt (k1_sq_lt_one' hz))

lemma muOfS_PhiZ' {z : C2} (hz : Real.pi < sqNorm z) : muOfS (PhiZ z) = k1OfT (sqNorm z) ^ 2 := by
  rw [PhiZ_eq_cjg', muOfS_cjg (isOrth_RzM (pos_of_pi_lt hz)), muOfS_LamK1 (k1_sq_lt_one' hz)]

/-! ### The deck relations for powers of `i` -/

lemma PhiZ_Ipow (k : ℕ) (w : C2) : PhiZ (Complex.I ^ k • w) = PhiZ w := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, PhiZ_I_smul, ih]

lemma I_sq_smul (w : C2) : Complex.I ^ 2 • w = -w := by
  rw [Complex.I_sq, neg_one_smul]

lemma I_cube_smul (w : C2) : Complex.I ^ 3 • w = -(Complex.I • w) := by
  rw [pow_succ, Complex.I_sq, neg_one_mul, neg_smul]

/-- From `z' = ±(q z)` with `q ∈ {1, i}` acting on `w ∈ {z, Jz}` to `Q8Rel`. -/
lemma q8_of_pm (z w z' : C2) (hw : w = z ∨ w = Jq z) (hq : z' = w ∨ z' = -w ∨
    z' = Complex.I • w ∨ z' = -(Complex.I • w)) : Q8Rel z z' := by
  have key : ∃ k : ℕ, z' = Complex.I ^ k • w := by
    rcases hq with h | h | h | h
    · exact ⟨0, by rw [h, pow_zero, one_smul]⟩
    · exact ⟨2, by rw [h, I_sq_smul]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
    · exact ⟨3, by rw [h, I_cube_smul]⟩
  obtain ⟨k, hk⟩ := key
  rcases hw with rfl | rfl
  · exact ⟨k, Or.inl hk⟩
  · exact ⟨k, Or.inr hk⟩

/-! ### The lemma -/

/-- **P5 for `paramE4`.** For `|z|², |z'|² > π`: `paramE4 z = paramE4 z' ↔ Q8Rel z z'`. -/
theorem paramE4_eq_iff {z z' : C2} (hz : Real.pi < sqNorm z) (hz' : Real.pi < sqNorm z') :
    paramE4 z = paramE4 z' ↔ Q8Rel z z' := by
  constructor
  · intro h
    unfold paramE4 at h
    -- equal `Φ`
    have hP : PhiZ z = PhiZ z' := by
      calc PhiZ z = Sinv (stereo (PhiZ z)) :=
            (Sinv_stereo_of_mdet_ne (onS4_PhiZ' hz) (mdet_PhiZ_ne hz)).symm
        _ = Sinv (stereo (PhiZ z')) := by rw [h]
        _ = PhiZ z' := Sinv_stereo_of_mdet_ne (onS4_PhiZ' hz') (mdet_PhiZ_ne hz')
    -- equal `|z|²`
    have hk : k1OfT (sqNorm z) = k1OfT (sqNorm z') := by
      have e := congrArg muOfS hP
      rw [muOfS_PhiZ' hz, muOfS_PhiZ' hz'] at e
      exact (sq_eq_sq₀ (k1OfT_mem hz).1.le (k1OfT_mem hz').1.le).mp e
    have ht : sqNorm z = sqNorm z' := by
      rw [t_eq_landen hz, t_eq_landen hz', hk]
    -- `R(z') = R(z) D`, `D ∈ D₂`
    have h0 := pos_of_pi_lt hz
    have h0' := pos_of_pi_lt hz'
    obtain ⟨hk0, hk1⟩ := k1OfT_mem hz
    obtain ⟨d1, d2, d3⟩ := LamK1_distinct hk0 hk1
    have hconj := hP
    rw [PhiZ_eq_cjg', PhiZ_eq_cjg', ← ht, LamK1_eq] at hconj
    unfold cjg at hconj
    have hD := frame_D2 (isOrth_RzM h0) (isOrth_RzM h0') (mdet_RzM h0) (mdet_RzM h0') d1 d2 d3 hconj
    -- each element of `D₂` is `R(z)ᵀ R(q z)`
    have hIJ : RzM (Complex.I • Jq z) = mmul (RzM z) (mdiag 1 (-1) (-1)) := by
      rw [RzM_I_smul, RzM_Jq, mmul_assoc', mdiag_mul]; norm_num
    have hn0 : sqNorm z ≠ 0 := h0.ne'
    rcases hD with e | e | e | e
    · have := RzM_two_to_one e.symm ht hn0
      exact q8_of_pm z z z' (Or.inl rfl) (by rcases this with h | h <;> simp [h])
    · rw [← RzM_I_smul] at e
      have := RzM_two_to_one e.symm (by rw [sqNorm_I_smul, ht]) (by rw [sqNorm_I_smul]; exact hn0)
      exact q8_of_pm z z z' (Or.inl rfl) (by rcases this with h | h <;> simp [h])
    · rw [← RzM_Jq] at e
      have := RzM_two_to_one e.symm (by rw [sqNorm_Jq, ht]) (by rw [sqNorm_Jq]; exact hn0)
      exact q8_of_pm z (Jq z) z' (Or.inr rfl) (by rcases this with h | h <;> simp [h])
    · rw [← hIJ] at e
      have := RzM_two_to_one e.symm (by rw [sqNorm_I_smul, sqNorm_Jq, ht])
        (by rw [sqNorm_I_smul, sqNorm_Jq]; exact hn0)
      exact q8_of_pm z (Jq z) z' (Or.inr rfl) (by rcases this with h | h <;> simp [h])
  · rintro ⟨k, h | h⟩
    · unfold paramE4; rw [h, PhiZ_Ipow]
    · unfold paramE4; rw [h, PhiZ_Ipow, PhiZ_Jq]

/-- **P5, transferred** to any `p : C2 → AHY` that agrees with `paramE4` on `{|z|² > π}` (for `paramY`:
`unfold paramY; rw [dif_pos hw]; rfl`). -/
theorem param_eq_iff_of (p : C2 → AHY) (hp : ∀ w, Real.pi < sqNorm w → toE4 (p w) = paramE4 w)
    (z z' : C2) (hz : Real.pi < sqNorm z) (hz' : Real.pi < sqNorm z') :
    p z = p z' ↔ Q8Rel z z' := by
  rw [← paramE4_eq_iff hz hz', ← hp z hz, ← hp z' hz']
  constructor
  · intro h; rw [h]
  · intro h
    exact Subtype.val_injective (α := E4) (p := fun y => y ∈ Yset) h

end EinsteinSmallDiameter.AHBuild.FieldsP5Aux1
