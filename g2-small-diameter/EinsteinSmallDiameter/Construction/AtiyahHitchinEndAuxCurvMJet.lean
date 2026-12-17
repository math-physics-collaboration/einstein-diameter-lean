import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMSym

/-!
# Jets of the closed-form model metric and its values at `(s, 0)` (helper file for `coordRm_model`)

`dP_Pc`, `ddAf_Pc`: explicit first and second derivatives of `Pc` (`dPf`, `ddf`); `qAf_z0`: the inverse at `(s,0)`;
`Rex_z0`: `coordRiem Pc (z0 s) = RexF` of the tables `q0`, `dPf`, `ddf`.
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

theorem fderiv_basis_eq_deriv (F : C2 → ℝ) (z : C2) (hF : DifferentiableAt ℝ F z) (i : Fin 4) :
    fderiv ℝ F z (basis i) = deriv (fun r : ℝ => F (z + r • basis i)) 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • basis i) (basis i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (basis i)).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + (0:ℝ) • basis i) := by simpa using hF.hasFDerivAt
  exact ((hF'.comp_hasDerivAt (0:ℝ) hl).deriv).symm

theorem ucoord_line (z : C2) (i : Fin 4) (r : ℝ) (k : Fin 4) :
    ucoord k (z + r • basis i) = ucoord k z + r * (if k = i then 1 else 0) := by
  rw [← ucoordCLM_apply, map_add, map_smul, ucoordCLM_basis, ucoordCLM_apply]; simp

theorem sqNorm_line (z : C2) (i : Fin 4) (r : ℝ) :
    sqNorm (z + r • basis i) = sqNorm z + 2 * r * ucoord i z + r ^ 2 := by
  rw [sqNorm_eq_sum, sqNorm_eq_sum]
  fin_cases i <;> simp [Fin.sum_univ_four, ucoord_line] <;> ring

theorem nv_line (z : C2) (i a : Fin 4) (r : ℝ) : nv (z + r • basis i) a = nv z a + r * Jm a i := by
  fin_cases a <;> fin_cases i <;> simp [nv, Jm, ucoord_line] <;> (try ring)

/-- First derivatives of the closed-form metric, explicit. -/
noncomputable def dPf (z : C2) (i a b : Fin 4) : ℝ :=
  8 * ucoord i z * (if a = b then 1 else 0) - 16 * ((sqNorm z - 2)⁻¹) ^ 2 * ucoord i z * nv z a * nv z b +
    (8 * (sqNorm z - 2)⁻¹ - 4) * (Jm a i * nv z b + nv z a * Jm b i)

theorem hasDerivAt_T (t0 u : ℝ) :
    HasDerivAt (fun r : ℝ => t0 + 2 * r * u + r ^ 2 - 2) (2 * u) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * r * u) (2 * u) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const u
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
  simpa using ((h1.const_add t0).add h2).sub_const 2

theorem hasDerivAt_lin (c d : ℝ) : HasDerivAt (fun r : ℝ => c + r * d) d 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const d).const_add c

theorem dP_Pc (z : C2) (hz : 2 < sqNorm z) (i a b : Fin 4) : dP Pc z i a b = dPf z i a b := by
  have hd : DifferentiableAt ℝ (fun w => Pc w a b) z := (Pc_contDiffAt z hz a b).differentiableAt (by norm_num)
  unfold dP
  rw [fderiv_basis_eq_deriv _ z hd]
  have e : (fun r : ℝ => Pc (z + r • basis i) a b) = fun r =>
      (if a = b then 4 * (sqNorm z + 2 * r * ucoord i z + r ^ 2 - 2) else 0) +
        (8 * (sqNorm z + 2 * r * ucoord i z + r ^ 2 - 2)⁻¹ - 4) * (nv z a + r * Jm a i) * (nv z b + r * Jm b i) := by
    funext r
    simp only [Pc, sqNorm_line, nv_line, div_eq_mul_inv]
    try congr 2
    try ring_nf
  rw [e]
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  have hT := hasDerivAt_T (sqNorm z) (ucoord i z)
  have hT0 : (sqNorm z + 2 * 0 * ucoord i z + 0 ^ 2 - 2) ≠ 0 := by simpa using h2
  have hI := (hT.inv hT0).const_mul 8
  have hA := hasDerivAt_lin (nv z a) (Jm a i)
  have hB := hasDerivAt_lin (nv z b) (Jm b i)
  have hF := ((hI.sub_const 4).mul hA).mul hB
  have hG := (hT.const_mul 4)
  by_cases hab : a = b
  · subst hab
    simp only [if_pos rfl]
    have := hG.add hF
    refine this.deriv.trans ?_
    simp [dPf]; field_simp; ring
  · simp only [hab, ite_false]
    have := (hasDerivAt_const (0:ℝ) (0:ℝ)).add hF
    refine this.deriv.trans ?_
    simp [dPf, hab]; field_simp; ring


/-- Second derivatives of the closed-form metric, explicit. -/
noncomputable def ddf (z : C2) (i j a b : Fin 4) : ℝ :=
  8 * (if j = i then 1 else 0) * (if a = b then 1 else 0) -
    16 * (-4 * ucoord i z * ((sqNorm z - 2)⁻¹) ^ 3 * ucoord j z * nv z a * nv z b +
      ((sqNorm z - 2)⁻¹) ^ 2 * (if j = i then 1 else 0) * nv z a * nv z b +
      ((sqNorm z - 2)⁻¹) ^ 2 * ucoord j z * (Jm a i * nv z b + nv z a * Jm b i)) -
    16 * ucoord i z * ((sqNorm z - 2)⁻¹) ^ 2 * (Jm a j * nv z b + nv z a * Jm b j) +
    (8 * (sqNorm z - 2)⁻¹ - 4) * (Jm a j * Jm b i + Jm a i * Jm b j)

theorem ddAf_Pc (z : C2) (hz : 2 < sqNorm z) (i j a b : Fin 4) : ddAf Pc i j a b z = ddf z i j a b := by
  have hP := Pc_contDiffAt z hz
  have hev : (fun w => dP Pc w j a b) =ᶠ[nhds z] fun w => dPf w j a b := by
    filter_upwards [(isOpen_lt continuous_const sqNorm_cont : IsOpen {w : C2 | 2 < sqNorm w}).mem_nhds hz]
      with w hw using dP_Pc w hw j a b
  have hdiff : DifferentiableAt ℝ (fun w => dPf w j a b) z :=
    (diff_dP Pc z hP j a b).congr_of_eventuallyEq hev.symm
  unfold ddAf
  rw [hev.fderiv_eq, fderiv_basis_eq_deriv _ z hdiff]
  have e : (fun r : ℝ => dPf (z + r • basis i) j a b) = fun r =>
      8 * (ucoord j z + r * (if j = i then 1 else 0)) * (if a = b then 1 else 0) -
      16 * ((sqNorm z + 2 * r * ucoord i z + r ^ 2 - 2)⁻¹) ^ 2 * (ucoord j z + r * (if j = i then 1 else 0)) *
        (nv z a + r * Jm a i) * (nv z b + r * Jm b i) +
      (8 * (sqNorm z + 2 * r * ucoord i z + r ^ 2 - 2)⁻¹ - 4) *
        (Jm a j * (nv z b + r * Jm b i) + (nv z a + r * Jm a i) * Jm b j) := by
    funext r
    simp only [dPf, sqNorm_line, ucoord_line, nv_line]
    try congr 3
    try ring_nf
  rw [e]
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  have hT := hasDerivAt_T (sqNorm z) (ucoord i z)
  have hT0 : (sqNorm z + 2 * 0 * ucoord i z + 0 ^ 2 - 2) ≠ 0 := by simpa using h2
  have hI := hT.inv hT0
  have hI2 := hI.pow 2
  have hU := hasDerivAt_lin (ucoord j z) (if j = i then 1 else 0)
  have hNa := hasDerivAt_lin (nv z a) (Jm a i)
  have hNb := hasDerivAt_lin (nv z b) (Jm b i)
  have h1 := (hU.const_mul 8).mul_const (if a = b then (1:ℝ) else 0)
  have h2' := (((hI2.const_mul 16).mul hU).mul hNa).mul hNb
  have h3 := (((hI.const_mul 8).sub_const 4).mul
    ((hNb.const_mul (Jm a j)).add (hNa.mul_const (Jm b j))))
  have := (h1.sub h2').add h3
  refine this.deriv.trans ?_
  by_cases hji : j = i <;> by_cases hab : a = b <;> simp [ddf, hji, hab] <;> field_simp <;> ring


/-- The point `(s, 0)`. -/
noncomputable def z0 (s : ℝ) : C2 := ((s : ℂ), (0 : ℂ))

@[simp] theorem ucoord0_z0 (s : ℝ) : ucoord 0 (z0 s) = s := by simp [ucoord, z0]
@[simp] theorem ucoord1_z0 (s : ℝ) : ucoord 1 (z0 s) = 0 := by simp [ucoord, z0]
@[simp] theorem ucoord2_z0 (s : ℝ) : ucoord 2 (z0 s) = 0 := by simp [ucoord, z0]
@[simp] theorem ucoord3_z0 (s : ℝ) : ucoord 3 (z0 s) = 0 := by simp [ucoord, z0]
@[simp] theorem sqNorm_z0 (s : ℝ) : sqNorm (z0 s) = s ^ 2 := by
  simp [sqNorm, z0, Complex.normSq_ofReal, sq]
@[simp] theorem nv0_z0 (s : ℝ) : nv (z0 s) 0 = 0 := by simp [nv]
@[simp] theorem nv1_z0 (s : ℝ) : nv (z0 s) 1 = s := by simp [nv]
@[simp] theorem nv2_z0 (s : ℝ) : nv (z0 s) 2 = 0 := by simp [nv]
@[simp] theorem nv3_z0 (s : ℝ) : nv (z0 s) 3 = 0 := by simp [nv]

/-- The inverse metric at `(s,0)`. -/
noncomputable def q0 (s : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then ![(4 * (s ^ 2 - 2))⁻¹, (s ^ 2 - 2) / 16, (4 * (s ^ 2 - 2))⁻¹, (4 * (s ^ 2 - 2))⁻¹] a else 0

theorem Pc_z0_diag (s : ℝ) (hs : 2 < s ^ 2) :
    Matrix.of (Pc (z0 s)) = Matrix.diagonal ![4 * (s ^ 2 - 2), 16 / (s ^ 2 - 2), 4 * (s ^ 2 - 2), 4 * (s ^ 2 - 2)] := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Pc, Matrix.diagonal_apply] <;> field_simp <;> ring

theorem qAf_z0 (s : ℝ) (hs : 2 < s ^ 2) (a b : Fin 4) : qAf Pc a b (z0 s) = q0 s a b := by
  have h : s ^ 2 - 2 ≠ 0 := by linarith
  have hmul : (Matrix.diagonal ![4 * (s ^ 2 - 2), 16 / (s ^ 2 - 2), 4 * (s ^ 2 - 2), 4 * (s ^ 2 - 2)]) *
      (Matrix.diagonal ![(4 * (s ^ 2 - 2))⁻¹, (s ^ 2 - 2) / 16, (4 * (s ^ 2 - 2))⁻¹, (4 * (s ^ 2 - 2))⁻¹]) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal_apply, h] <;> field_simp <;> (try exact h)
  have hinv : (Matrix.of (Pc (z0 s)))⁻¹ =
      Matrix.diagonal ![(4 * (s ^ 2 - 2))⁻¹, (s ^ 2 - 2) / 16, (4 * (s ^ 2 - 2))⁻¹, (4 * (s ^ 2 - 2))⁻¹] :=
    Matrix.inv_eq_right_inv (by rw [Pc_z0_diag s hs]; exact hmul)
  unfold qAf
  rw [hinv]
  fin_cases a <;> fin_cases b <;> simp [q0, Matrix.diagonal_apply]

theorem Rex_z0 (s : ℝ) (hs : 2 < s ^ 2) (l k i j : Fin 4) :
    coordRiem Pc (z0 s) l k i j = RexF (fun a b _ => q0 s a b) (fun i a b _ => dPf (z0 s) i a b)
      (fun i j a b _ => ddf (z0 s) i j a b) l k i j (z0 s) := by
  have hz : 2 < sqNorm (z0 s) := by simpa using hs
  rw [coordRiem_eq Pc (z0 s) (fun a b => (Pc_contDiffAt _ hz a b).differentiableAt (by norm_num))
    (Pc_unit _ hz) (fun j a b => diff_dP Pc _ (Pc_contDiffAt _ hz) j a b)]
  unfold RexF dGamF GamF DtmF
  simp only [qAf_z0 s hs, dAf, dP_Pc (z0 s) hz, ddAf_Pc (z0 s) hz]


theorem coordRiem_antisym (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (l k i j : Fin 4) :
    coordRiem P z l k j i = - coordRiem P z l k i j := by
  unfold coordRiem
  simp only [Finset.sum_sub_distrib]
  ring

theorem coordRiem_diag (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (l k i : Fin 4) :
    coordRiem P z l k i i = 0 := by
  unfold coordRiem
  simp

end EinsteinSmallDiameter.Construction.AHEndAux
