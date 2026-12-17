import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMNat

/-!
# The `SU(2)` symmetry of the model (helper file for `coordRm_model`)

`Mz z`: the real matrix of the unitary map `s⁻¹ [[z̄₁, z̄₂], [-z₂, z₁]]` (`s = |z|`), orthogonal, commuting with `i`, sending
`z` to `(s, 0)`. `inv_Pc`: it preserves the closed-form model metric `Pc`; `natHyp_Pc`: the hypotheses of `NatHyp.coordRm_nat`.
-/

open scoped ContDiff ComplexConjugate Matrix
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The complex structure `i` as a real matrix. -/
def Jm : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The coordinate vector of `z`. -/
noncomputable def uvec (z : C2) : Fin 4 → ℝ := fun i => ucoord i z

theorem nv_eq (z : C2) : nv z = Jm.mulVec (uvec z) := by
  funext a
  fin_cases a <;> simp [nv, Jm, uvec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem sqNorm_dot (z : C2) : sqNorm z = uvec z ⬝ᵥ uvec z := by
  simp [sqNorm_eq_sum, dotProduct, uvec, sq]

theorem bil_Pc (z : C2) (x y : Fin 4 → ℝ) :
    bil Pc z x y = 4 * (sqNorm z - 2) * (x ⬝ᵥ y) + (8 / (sqNorm z - 2) - 4) * (nv z ⬝ᵥ x) * (nv z ⬝ᵥ y) := by
  simp only [bil, Pc, dotProduct, Fin.sum_univ_four]
  simp
  ring

theorem dot_mulVec_orth {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * M = 1) (x y : Fin 4 → ℝ) :
    (M.mulVec x) ⬝ᵥ (M.mulVec y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

/-- The linear map with matrix `M` in the real basis. -/
noncomputable def Aop (M : Matrix (Fin 4) (Fin 4) ℝ) : C2 →L[ℝ] C2 :=
  ∑ b, (ucoordCLM b).smulRight (evC (fun a => M a b))

theorem ucoord_evC (v : Fin 4 → ℝ) (a : Fin 4) : ucoord a (evC v) = v a := by
  rw [← ucoordCLM_apply]
  simp [evC, map_sum, map_smul, ucoordCLM_basis]

theorem Aop_basis (M : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4) : Aop M (basis b) = evC (fun a => M a b) := by
  simp [Aop, ucoordCLM_basis]

theorem uvec_Aop (M : Matrix (Fin 4) (Fin 4) ℝ) (w : C2) : uvec (Aop M w) = M.mulVec (uvec w) := by
  funext a
  have : Aop M w = ∑ b, ucoord b w • evC (fun a => M a b) := by
    simp [Aop, ucoordCLM_apply]
  simp only [uvec]
  rw [this, ← ucoordCLM_apply, map_sum]
  simp only [map_smul, ucoordCLM_apply, ucoord_evC, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem sqNorm_Aop {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * M = 1) (w : C2) :
    sqNorm (Aop M w) = sqNorm w := by
  rw [sqNorm_dot, sqNorm_dot, uvec_Aop, dot_mulVec_orth hM]

theorem nv_Aop {M : Matrix (Fin 4) (Fin 4) ℝ} (hJ : Jm * M = M * Jm) (w : C2) :
    nv (Aop M w) = M.mulVec (nv w) := by
  rw [nv_eq, nv_eq, uvec_Aop, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec]

theorem inv_Pc {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * M = 1) (hJ : Jm * M = M * Jm) (w : C2)
    (x y : Fin 4 → ℝ) : bil Pc (Aop M w) (M.mulVec x) (M.mulVec y) = bil Pc w x y := by
  rw [bil_Pc, bil_Pc, sqNorm_Aop hM, nv_Aop hJ, dot_mulVec_orth hM, dot_mulVec_orth hM, dot_mulVec_orth hM]

/-- Unnormalised rotation matrix. -/
noncomputable def Nz (z : C2) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ucoord 0 z, ucoord 1 z, ucoord 2 z, ucoord 3 z;
     -ucoord 1 z, ucoord 0 z, -ucoord 3 z, ucoord 2 z;
     -ucoord 2 z, ucoord 3 z, ucoord 0 z, -ucoord 1 z;
     -ucoord 3 z, -ucoord 2 z, ucoord 1 z, ucoord 0 z]

/-- The unitary `SU(2)` matrix `s⁻¹ [[z̄₁, z̄₂], [-z₂, z₁]]` in real coordinates (`s = |z|`). -/
noncomputable def Mz (z : C2) : Matrix (Fin 4) (Fin 4) ℝ := (Real.sqrt (sqNorm z))⁻¹ • Nz z

theorem NzT_Nz (z : C2) : (Nz z)ᵀ * Nz z = sqNorm z • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hs := sqNorm_eq_sum z
  simp only [Fin.sum_univ_four] at hs
  ext a b
  fin_cases a <;> fin_cases b <;>
  simp [Nz, Matrix.mul_apply, Fin.sum_univ_four, hs] <;> ring

theorem Mz_orth {z : C2} (hz : 0 < sqNorm z) : (Mz z)ᵀ * Mz z = 1 := by
  have h1 : (Real.sqrt (sqNorm z))⁻¹ * (Real.sqrt (sqNorm z))⁻¹ * sqNorm z = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hz.le]; field_simp
  unfold Mz
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, NzT_Nz, smul_smul, smul_smul, h1, one_smul]

theorem Mz_comm (z : C2) : Jm * Mz z = Mz z * Jm := by
  unfold Mz
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Nz, Jm, Matrix.mul_apply, Fin.sum_univ_four]

theorem Mz_uvec {z : C2} (hz : 0 < sqNorm z) :
    (Mz z).mulVec (uvec z) = ![Real.sqrt (sqNorm z), 0, 0, 0] := by
  have hs := sqNorm_eq_sum z
  simp only [Fin.sum_univ_four] at hs
  have hr : Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z) = sqNorm z := Real.mul_self_sqrt hz.le
  have hr0 : Real.sqrt (sqNorm z) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  funext a
  fin_cases a <;> simp [Mz, Nz, uvec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;> nlinarith [hs, hr]

theorem Pc_symm (z : C2) (a b : Fin 4) : Pc z a b = Pc z b a := by
  unfold Pc
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]; ring

theorem nv_contDiffAt (z : C2) (a : Fin 4) : ContDiffAt ℝ ∞ (fun w => nv w a) z := by
  fin_cases a <;> simp [nv]
  · exact (ucoord_contDiff 1).contDiffAt.neg
  · exact (ucoord_contDiff 0).contDiffAt
  · exact (ucoord_contDiff 3).contDiffAt.neg
  · exact (ucoord_contDiff 2).contDiffAt

theorem Pc_contDiffAt (z : C2) (hz : 2 < sqNorm z) (a b : Fin 4) : ContDiffAt ℝ ∞ (fun w => Pc w a b) z := by
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  have ht : ContDiffAt ℝ ∞ (fun w : C2 => sqNorm w - 2) z := sqNorm_contDiff.contDiffAt.sub contDiffAt_const
  unfold Pc
  refine ContDiffAt.add ?_ ?_
  · by_cases h : a = b
    · simp only [h, ite_true]; exact contDiffAt_const.mul ht
    · simp only [h, ite_false]; exact contDiffAt_const
  · exact (((contDiffAt_const.div ht h2).sub contDiffAt_const).mul (nv_contDiffAt z a)).mul (nv_contDiffAt z b)

theorem Pc_unit (z : C2) (hz : 2 < sqNorm z) : IsUnit (Matrix.of (Pc z)).det := by
  have : Matrix.of (Pc z) = Matrix.of (GTN z) := by
    ext a b; exact (GTN_eq_Pc z hz a b).symm
  rw [this, GTN_det z hz, isUnit_iff_ne_zero]
  have : sqNorm z - 2 ≠ 0 := by linarith
  positivity

theorem natHyp_Pc (z : C2) (hz : 0 < sqNorm z) :
    NatHyp Pc {w | 2 < sqNorm w} (Aop (Mz z)) (Mz z) where
  isOpen := isOpen_lt continuous_const sqNorm_cont
  mapsTo := fun w hw => by
    show 2 < sqNorm (Aop (Mz z) w)
    rw [sqNorm_Aop (Mz_orth hz)]; exact hw
  smooth := fun w hw a b => Pc_contDiffAt w hw a b
  unit := fun w hw => Pc_unit w hw
  symm := fun w a b => Pc_symm w a b
  orth := Mz_orth hz
  hA := fun b => Aop_basis _ b
  inv := fun w _ x y => inv_Pc (Mz_orth hz) (Mz_comm z) w x y

end EinsteinSmallDiameter.Construction.AHEndAux
