import EinsteinSmallDiameter.AHClassical.ModelD7Aux1

/-!
# Lemma D8 (`exists_su2_lift`): every rotation lifts to `SU(2)`

Route: surjectivity of
`z ↦ R(z)` from the unit sphere of `ℂ²` onto `SO(3)`, without trigonometry.
* `lift z w = (z₁w₁ − z̄₂w₂, z₂w₁ + z̄₁w₂)` (left multiplication by `U_z`) is real-linear, commutes with `i`
  and `J`, has `|lift z w|² = |z|²|w|²` and `xh(lift z w) = (t R(z)) xh(w)`;
* Hopf section: a unit vector `n` is `xh z₀` for some `|z₀| = 1`;
* `B = R(z₀)⁻¹ A` fixes `e₃`, hence is `D(γ)` (rotation about `e₃`) with `γ² = B₀₀ + i B₀₁`, and
  `t R(γz) = t R(z) D(γ)` for `|γ| = 1`; so `R(γz₀) = A`.
Uses lemma D1 (`Rz_mem`) as a hypothesis.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD8Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelD7Aux1

/-- Left multiplication by `U_z = [[z₁, −z̄₂], [z₂, z̄₁]]`, as a real-linear map. -/
noncomputable def liftL (z : C2) : C2 →ₗ[ℝ] C2 where
  toFun w := (z.1 * w.1 - conj z.2 * w.2, z.2 * w.1 + conj z.1 * w.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' r w := by ext <;> simp <;> ring

/-- `liftL` as a continuous linear map. -/
noncomputable def liftC (z : C2) : C2 →L[ℝ] C2 := LinearMap.toContinuousLinearMap (liftL z)

lemma liftC_apply (z w : C2) :
    liftC z w = (z.1 * w.1 - conj z.2 * w.2, z.2 * w.1 + conj z.1 * w.2) := rfl

lemma sqNorm_liftC (z w : C2) : sqNorm (liftC z w) = sqNorm z * sqNorm w := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  rcases w with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  simp [liftC_apply, sqNorm, Complex.normSq_apply]
  ring

lemma liftC_I (z w : C2) : liftC z (Complex.I • w) = Complex.I • liftC z w := by
  rw [liftC_apply, liftC_apply]
  ext <;> simp <;> ring

lemma liftC_J (z w : C2) : liftC z (Jq w) = Jq (liftC z w) := by
  rw [liftC_apply, liftC_apply]
  ext <;> simp [Jq, EndModel.J] <;> ring

lemma xh_liftC (z w : C2) : xh (liftC z w) = Matrix.mulVec (Mz z) (xh w) := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  rcases w with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
  funext k
  fin_cases k <;>
    simp [liftC_apply, xh, Mz, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.normSq_apply,
      pow_two] <;> ring

/-- Hopf section: every unit vector is `xh z` for some unit `z`. -/
lemma hopf_section (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ z : C2, sqNorm z = 1 ∧ xh z = n := by
  by_cases h : 0 < 1 + n 2
  · set p := Real.sqrt ((1 + n 2) / 2) with hp
    have hp2 : p ^ 2 = (1 + n 2) / 2 := Real.sq_sqrt (by linarith)
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0] at hp2; linarith
    refine ⟨(⟨p, 0⟩, ⟨n 0 / (2 * p), n 1 / (2 * p)⟩), ?_, ?_⟩
    · simp only [sqNorm, Complex.normSq_apply]
      field_simp
      have h1 : n 0 ^ 2 + n 1 ^ 2 = (1 - n 2) * (1 + n 2) := by linear_combination hn
      nlinarith [h1, hp2]
    · funext k
      fin_cases k
      · simp [xh]
        field_simp
      · simp [xh]
        field_simp
      · simp [xh, Complex.normSq_apply]
        field_simp
        have h1 : n 0 ^ 2 + n 1 ^ 2 = (1 - n 2) * (1 + n 2) := by linear_combination hn
        nlinarith [h1, hp2]
  · have h2 : n 2 = -1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨(0, 1), by simp [sqNorm], ?_⟩
    funext k
    fin_cases k <;> simp [xh, h0, h1, h2]

/-- The rotation about `e₃` induced by `diag(γ, γ̄)`. -/
noncomputable def Dg (γ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(γ ^ 2).re, (γ ^ 2).im, 0; -(γ ^ 2).im, (γ ^ 2).re, 0; 0, 0, 1]

lemma Mz_smul (γ : ℂ) (hγ : Complex.normSq γ = 1) (z : C2) : Mz (γ • z) = Mz z * Dg γ := by
  rcases γ with ⟨g0, g1⟩
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  have h : g0 * g0 + g1 * g1 = 1 := by simpa [Complex.normSq_apply] using hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mz, Dg, Matrix.mul_apply, Fin.sum_univ_three, Complex.normSq_apply, pow_two] <;>
    first
    | ring1
    | linear_combination (2 * (x1 * x2 + y1 * y2)) * h
    | linear_combination (-2 * (y1 * x2 - x1 * y2)) * h
    | linear_combination (2 * (x1 * y2 - y1 * x2)) * h
    | linear_combination (x1 * x1 + y1 * y1 - x2 * x2 - y2 * y2) * h
    | linear_combination (x1 * x2 + y1 * y2) * h
    | linear_combination (y1 * x2 - x1 * y2) * h

/-- A special orthogonal matrix fixing `e₃` is a rotation about `e₃`. -/
lemma stab_e3 (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h02 : B 0 2 = 0) (h12 : B 1 2 = 0) (h22 : B 2 2 = 1) :
    B 2 0 = 0 ∧ B 2 1 = 0 ∧ B 1 1 = B 0 0 ∧ B 0 1 = -B 1 0 ∧ B 0 0 ^ 2 + B 1 0 ^ 2 = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hB
  obtain ⟨hO, hdet⟩ := hB
  have e : ∀ i j, (B * B.transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j ↦ by rw [hO]
  have e22 := e 2 2
  have e00 := e 0 0
  have e11 := e 1 1
  have e01 := e 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
    h02, h12, h22] at e22 e00 e11 e01
  norm_num at e22 e00 e11 e01
  have h20 : B 2 0 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  have h21 : B 2 1 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  rw [Matrix.det_fin_three, h02, h12, h22, h20, h21] at hdet
  have hs : (B 1 1 - B 0 0) ^ 2 + (B 0 1 + B 1 0) ^ 2 = 0 := by nlinarith
  have ha : B 1 1 - B 0 0 = 0 := by nlinarith [sq_nonneg (B 1 1 - B 0 0), sq_nonneg (B 0 1 + B 1 0)]
  have hb : B 0 1 + B 1 0 = 0 := by nlinarith [sq_nonneg (B 1 1 - B 0 0), sq_nonneg (B 0 1 + B 1 0)]
  refine ⟨h20, h21, by linarith, by linarith, ?_⟩
  have : B 0 1 = -B 1 0 := by linarith
  nlinarith [this]

/-- **Lemma D8**, with lemma D1 as a hypothesis. -/
theorem exists_su2_lift_aux
    (hD1 : ∀ {z : C2}, 0 < sqNorm z → Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : SO3) :
    ∃ L : C2 →L[ℝ] C2, (∀ z, sqNorm (L z) = sqNorm z) ∧ (∀ z, L (Complex.I • z) = Complex.I • L z) ∧
      (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z) := by
  set Am : Matrix (Fin 3) (Fin 3) ℝ := (A : Matrix (Fin 3) (Fin 3) ℝ) with hAm
  -- the third column of `A` is a unit vector
  have hcol : Am 0 2 ^ 2 + Am 1 2 ^ 2 + Am 2 2 ^ 2 = 1 := by
    have hA := A.2
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
    have e := congrFun (congrFun hA.1 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq] at e
    linear_combination e
  obtain ⟨z0, hz0, hxz0⟩ := hopf_section (fun k ↦ Am k 2) hcol
  have hR0mem := hD1 (z := z0) (by rw [hz0]; norm_num)
  set R0 : SO3 := ⟨Rz z0, hR0mem⟩ with hR0def
  have hRM : Rz z0 = Mz z0 := by rw [Rz_eq, hz0]; simp
  -- third column of `R(z₀)` is that of `A`
  have hc2 : ∀ k, Rz z0 k 2 = Am k 2 := fun k ↦ by
    have := xh_rho z0 k 2
    simp only [rho, cst, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at this
    rw [hRM, ← this, hxz0]
  set Bs : SO3 := R0⁻¹ * A with hBs
  set B : Matrix (Fin 3) (Fin 3) ℝ := (Bs : Matrix (Fin 3) (Fin 3) ℝ) with hB
  have hRB : Rz z0 * B = Am := congrArg Subtype.val (mul_inv_cancel_left R0 A)
  have hinv : ((R0⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) * Rz z0 = 1 :=
    congrArg Subtype.val (inv_mul_cancel R0)
  have hB2 : ∀ k, B k 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) k 2 := fun k ↦ by
    rw [← hinv]
    change (((R0⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) * Am) k 2 = _
    simp only [Matrix.mul_apply, hc2]
  obtain ⟨h20, h21, h11, h01, hu⟩ := stab_e3 B Bs.2 (by simpa using hB2 0) (by simpa using hB2 1)
    (by simpa using hB2 2)
  -- a square root of `B₀₀ + i B₀₁`
  set u : ℂ := ⟨B 0 0, B 0 1⟩ with hudef
  set γ : ℂ := u ^ ((2 : ℕ)⁻¹ : ℂ) with hγdef
  have hγ2 : γ ^ 2 = u := Complex.cpow_nat_inv_pow u two_ne_zero
  have hγn : Complex.normSq γ = 1 := by
    have h1 : Complex.normSq γ ^ 2 = 1 := by
      rw [← map_pow, hγ2, Complex.normSq_apply, hudef, h01]
      linear_combination hu
    have h0 := Complex.normSq_nonneg γ
    nlinarith [h1, h0]
  have hDB : Dg γ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dg, hγ2, hudef, h20, h21, h11, h01, hB2]
  refine ⟨liftC (γ • z0), fun z ↦ ?_, fun z ↦ liftC_I _ z, fun z ↦ liftC_J _ z, fun z ↦ ?_⟩
  · rw [sqNorm_liftC]
    have : sqNorm (γ • z0) = 1 := by
      simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul] at hz0 ⊢
      rw [← mul_add, hz0, hγn, one_mul]
    rw [this, one_mul]
  · rw [xh_liftC, Mz_smul γ hγn, hDB, ← hRM, hRB]

end EinsteinSmallDiameter.AHClassical.ModelD8Aux1
