import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHClassical.ModelD8Aux1
import EinsteinSmallDiameter.AHClassical.ModelDaAux1

/-!
# G-spec, part (ii): every rotation is `R(z)` (helpers for `AHBuild/Spectral.lean`)

Route: the construction in the proof of `AHClassical.ModelD8Aux1.exists_su2_lift_aux` (Hopf section
`hopf_section` for the third column of `Q`, then `R(z₀)⁻¹ Q` fixes `e₃`, so it is `Dg γ` (`stab_e3`), and
`Mz (γ z₀) = Mz z₀ · Dg γ` (`Mz_smul`)). Then homogeneity `R(cz) = R(z)` for real `c ≠ 0`.
-/

open scoped ComplexConjugate
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.AHClassical.ModelD7Aux1
  EinsteinSmallDiameter.AHClassical.ModelD8Aux1

namespace EinsteinSmallDiameter.AHBuild.SpectralAux1

/-- `|cz|² = c² |z|²` for real `c`. -/
theorem sqNorm_real_smul (c : ℝ) (z : C2) : sqNorm (c • z) = c ^ 2 * sqNorm z := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  simp [sqNorm, Complex.normSq_apply]
  ring

/-- `Mz (cz) = c² Mz z` for real `c`. -/
theorem Mz_real_smul (c : ℝ) (z : C2) : Mz (c • z) = c ^ 2 • Mz z := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mz, Complex.normSq_apply, pow_two] <;> ring

/-- `R(cz) = R(z)` for real `c ≠ 0`. -/
theorem RzM_smul {c : ℝ} (hc : c ≠ 0) (z : C2) : RzM (c • z) = RzM z := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  funext i j
  simp only [RzM, Rz_eq, Mz_real_smul, sqNorm_real_smul, Matrix.smul_apply, smul_eq_mul, mul_inv]
  field_simp

/-- Every rotation is `R(z₀)` with `|z₀| = 1`. -/
theorem exists_RzM_unit (A : SO3) : ∃ z0 : C2, sqNorm z0 = 1 ∧ RzM z0 = ofSO3 A := by
  set Am : Matrix (Fin 3) (Fin 3) ℝ := (A : Matrix (Fin 3) (Fin 3) ℝ) with hAm
  have hcol : Am 0 2 ^ 2 + Am 1 2 ^ 2 + Am 2 2 ^ 2 = 1 := by
    have hA := A.2
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
    have e := congrFun (congrFun hA.1 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq] at e
    linear_combination e
  obtain ⟨z0, hz0, hxz0⟩ := hopf_section (fun k ↦ Am k 2) hcol
  have hR0mem : Rz z0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ModelDaAux1.Rz_mem' (z := z0) (by rw [hz0]; norm_num)
  set R0 : SO3 := ⟨Rz z0, hR0mem⟩ with hR0def
  have hRM : Rz z0 = Mz z0 := by rw [Rz_eq, hz0]; simp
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
  have hsq : sqNorm (γ • z0) = 1 := by
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul] at hz0 ⊢
    rw [← mul_add, hz0, hγn, one_mul]
  refine ⟨γ • z0, hsq, ?_⟩
  have hR : Rz (γ • z0) = Am := by
    rw [Rz_eq, hsq, inv_one, one_smul, Mz_smul γ hγn, hDB, ← hRM, hRB]
  funext i j
  simp only [RzM, ofSO3, hR, hAm]

/-- Every rotation is `R(z)` with `|z|² = t`, for any `t > 0`. -/
theorem exists_RzM (A : SO3) {t : ℝ} (ht : 0 < t) : ∃ z : C2, sqNorm z = t ∧ RzM z = ofSO3 A := by
  obtain ⟨z0, hz0, hR⟩ := exists_RzM_unit A
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine ⟨Real.sqrt t • z0, ?_, ?_⟩
  · rw [sqNorm_real_smul, hz0, mul_one, Real.sq_sqrt ht.le]
  · rw [RzM_smul hs.ne', hR]

end EinsteinSmallDiameter.AHBuild.SpectralAux1
