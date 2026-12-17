import EinsteinSmallDiameter.Approx.CFBoundAux1

/-!
# Frame derivatives of the potentials: transport by `Φ_F⁻¹` (helper of `CFBound.lean`)

`Φ_F⁻¹` (`psiE F`, in the chart `toE6`) maps the frame `E_a` to `±E_{π(a)}` (`fderiv_psi_Xf`, signed permutation
`psiPerm`, `psiSign`; no assumption on `L₂, L₃, L_T`), so `DIter P l (g ∘ psiE F) = ± DIter P (π l) g ∘ psiE F`
(`DIter_psi`). This is the "action of `Phi F` on frame indices 0,1,2" that `CurvatureEquivAux1.frameVec_act` lacks.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD

/-- Components of `psiE F3` (`Φ_F⁻¹` in the chart). -/
theorem psi3_comp (z : E6) (j : Fin 6) : (psiE Fam.F3 z) j =
    ![z 0 - z 2 - z 4 + 2, 1 - z 3, 1 - z 4, z 1 - 1, z 2 - 1, z 5 + (z 1 - 1) * (1 - z 4) + (z 2 - 1) * (1 - z 3) + (1 - z 3) + (1 - z 4) - 3] j := by
  fin_cases j <;> simp only [psiE, Phi, phi3_inv_apply, Phi3inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> simp <;> ring

/-- Components of `psiE F1` (`Φ_F⁻¹` in the chart). -/
theorem psi1_comp (z : E6) (j : Fin 6) : (psiE Fam.F1 z) j =
    ![-z 5 + (-z 3) * (1 - z 2) + z 3, -z 3, 1 - z 2, z 1, 1 - z 4, z 0 + z 1 * (1 - z 2)] j := by
  fin_cases j <;> simp only [psiE, Phi, phi1_inv_apply, Phi1inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> simp <;> ring

/-- Components of `psiE F2` (`Φ_F⁻¹` in the chart). -/
theorem psi2_comp (z : E6) (j : Fin 6) : (psiE Fam.F2 z) j =
    ![(z 3 - 1) * z 2 + z 4 - z 5, z 1 - 1, -z 4, z 3 - 1, z 2, z 0 + (z 3 - 1) * (-z 4) - z 2 - z 4] j := by
  fin_cases j <;> simp only [psiE, Phi, phi2_inv_apply, Phi2inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> simp <;> ring


theorem cfb_hasDerivAt_quad (A d Q : ℝ) : HasDerivAt (fun t : ℝ => A + d * t + Q * t ^ 2) d 0 := by
  have := (((hasDerivAt_id (0:ℝ)).const_mul d).const_add A).add ((hasDerivAt_pow 2 (0:ℝ)).const_mul Q)
  exact this.congr_deriv (by simp)

/-- Derivative of `psiE F3` in the chart (components). -/
theorem dpsi3_comp (z v : E6) (j : Fin 6) : (fderiv ℝ (psiE Fam.F3) z v) j =
    ![v 0 - v 2 - v 4, -v 3, -v 4, v 1, v 2, v 5 + v 1 * (1 - z 4) - (z 1 - 1) * v 4 + v 2 * (1 - z 3) - (z 2 - 1) * v 3 - v 3 - v 4] j := by
  have hd : DifferentiableAt ℝ (psiE Fam.F3) z := ((contDiff_psiE Fam.F3).differentiable (by simp)) z
  fin_cases j
  · exact (cfb_fderiv_apply_line _ z v hd (0 : Fin 6) (fun t => (z 0 - z 2 - z 4 + 2) + (v 0 - v 2 - v 4) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (1 : Fin 6) (fun t => (1 - z 3) + (-v 3) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (2 : Fin 6) (fun t => (1 - z 4) + (-v 4) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (3 : Fin 6) (fun t => (z 1 - 1) + (v 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (4 : Fin 6) (fun t => (z 2 - 1) + (v 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (5 : Fin 6) (fun t => (z 5 + (z 1 - 1) * (1 - z 4) + (z 2 - 1) * (1 - z 3) + (1 - z 3) + (1 - z 4) - 3) + (v 5 + v 1 * (1 - z 4) - (z 1 - 1) * v 4 + v 2 * (1 - z 3) - (z 2 - 1) * v 3 - v 3 - v 4) * t + (-(v 1 * v 4) - v 2 * v 3) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi3_comp]; ring)).trans (by simp)

/-- Derivative of `psiE F1` in the chart (components). -/
theorem dpsi1_comp (z v : E6) (j : Fin 6) : (fderiv ℝ (psiE Fam.F1) z v) j =
    ![-v 5 - v 3 * (1 - z 2) + z 3 * v 2 + v 3, -v 3, -v 2, v 1, -v 4, v 0 + v 1 * (1 - z 2) - z 1 * v 2] j := by
  have hd : DifferentiableAt ℝ (psiE Fam.F1) z := ((contDiff_psiE Fam.F1).differentiable (by simp)) z
  fin_cases j
  · exact (cfb_fderiv_apply_line _ z v hd (0 : Fin 6) (fun t => (-z 5 + (-z 3) * (1 - z 2) + z 3) + (-v 5 - v 3 * (1 - z 2) + z 3 * v 2 + v 3) * t + (v 3 * v 2) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (1 : Fin 6) (fun t => (-z 3) + (-v 3) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (2 : Fin 6) (fun t => (1 - z 2) + (-v 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (3 : Fin 6) (fun t => (z 1) + (v 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (4 : Fin 6) (fun t => (1 - z 4) + (-v 4) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (5 : Fin 6) (fun t => (z 0 + z 1 * (1 - z 2)) + (v 0 + v 1 * (1 - z 2) - z 1 * v 2) * t + (-(v 1 * v 2)) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi1_comp]; ring)).trans (by simp)

/-- Derivative of `psiE F2` in the chart (components). -/
theorem dpsi2_comp (z v : E6) (j : Fin 6) : (fderiv ℝ (psiE Fam.F2) z v) j =
    ![v 3 * z 2 + (z 3 - 1) * v 2 + v 4 - v 5, v 1, -v 4, v 3, v 2, v 0 - v 3 * z 4 - (z 3 - 1) * v 4 - v 2 - v 4] j := by
  have hd : DifferentiableAt ℝ (psiE Fam.F2) z := ((contDiff_psiE Fam.F2).differentiable (by simp)) z
  fin_cases j
  · exact (cfb_fderiv_apply_line _ z v hd (0 : Fin 6) (fun t => ((z 3 - 1) * z 2 + z 4 - z 5) + (v 3 * z 2 + (z 3 - 1) * v 2 + v 4 - v 5) * t + (v 3 * v 2) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (1 : Fin 6) (fun t => (z 1 - 1) + (v 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (2 : Fin 6) (fun t => (-z 4) + (-v 4) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (3 : Fin 6) (fun t => (z 3 - 1) + (v 3) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (4 : Fin 6) (fun t => (z 2) + (v 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)
  · exact (cfb_fderiv_apply_line _ z v hd (5 : Fin 6) (fun t => (z 0 + (z 3 - 1) * (-z 4) - z 2 - z 4) + (v 0 - v 3 * z 4 - (z 3 - 1) * v 4 - v 2 - v 4) * t + (-(v 3 * v 4)) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [psi2_comp]; ring)).trans (by simp)


/-- The permutation of the frame indices induced by `Φ_F⁻¹`. -/
def psiPerm : Fam → Fin 6 → Fin 6
  | Fam.F0 => ![0, 1, 2, 3, 4, 5]
  | Fam.F3 => ![0, 3, 4, 1, 2, 5]
  | Fam.F1 => ![5, 3, 2, 1, 4, 0]
  | Fam.F2 => ![5, 1, 4, 3, 2, 0]

/-- The signs of the frame indices induced by `Φ_F⁻¹`. -/
def psiSign : Fam → Fin 6 → ℝ
  | Fam.F0 => ![1, 1, 1, 1, 1, 1]
  | Fam.F3 => ![1, 1, 1, -1, -1, 1]
  | Fam.F1 => ![1, 1, -1, -1, -1, -1]
  | Fam.F2 => ![1, 1, 1, 1, -1, -1]

theorem fderiv_psi3_Xf (P : Params) (a : Fin 6) (z : E6) :
    fderiv ℝ (psiE Fam.F3) z (Xf P a z) = psiSign Fam.F3 a • Xf P (psiPerm Fam.F3 a) (psiE Fam.F3 z) := by
  ext j
  rw [dpsi3_comp]
  fin_cases a <;> fin_cases j <;>
    simp [Xf, frameVec, psiSign, psiPerm, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5,
      toE6_symm_y6, psi3_comp] <;> ring

theorem fderiv_psi1_Xf (P : Params) (a : Fin 6) (z : E6) :
    fderiv ℝ (psiE Fam.F1) z (Xf P a z) = psiSign Fam.F1 a • Xf P (psiPerm Fam.F1 a) (psiE Fam.F1 z) := by
  ext j
  rw [dpsi1_comp]
  fin_cases a <;> fin_cases j <;>
    simp [Xf, frameVec, psiSign, psiPerm, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5,
      toE6_symm_y6, psi1_comp] <;> ring

theorem fderiv_psi2_Xf (P : Params) (a : Fin 6) (z : E6) :
    fderiv ℝ (psiE Fam.F2) z (Xf P a z) = psiSign Fam.F2 a • Xf P (psiPerm Fam.F2 a) (psiE Fam.F2 z) := by
  ext j
  rw [dpsi2_comp]
  fin_cases a <;> fin_cases j <;>
    simp [Xf, frameVec, psiSign, psiPerm, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5,
      toE6_symm_y6, psi2_comp] <;> ring

theorem fderiv_psi_Xf (P : Params) (F : Fam) (a : Fin 6) (z : E6) :
    fderiv ℝ (psiE F) z (Xf P a z) = psiSign F a • Xf P (psiPerm F a) (psiE F z) := by
  cases F with
  | F0 =>
    have h : psiE Fam.F0 = id := by funext w; simp [psiE, Phi]
    rw [h]
    fin_cases a <;> simp [psiSign, psiPerm]
  | F3 => exact fderiv_psi3_Xf P a z
  | F1 => exact fderiv_psi1_Xf P a z
  | F2 => exact fderiv_psi2_Xf P a z


/-- The transported frame fields for `Φ_F⁻¹`. -/
noncomputable def Wpsi (P : Params) (F : Fam) (a : Fin 6) (c : E6) : E6 := psiSign F a • Xf P (psiPerm F a) c

theorem contDiff_Wpsi (P : Params) (F : Fam) (a : Fin 6) : ContDiff ℝ ∞ (Wpsi P F a) := by
  unfold Wpsi Xf
  exact (contDiff_const (c := psiSign F a)).smul (contDiff_frameVec P (psiPerm F a))

theorem Dop_psi_eq (P : Params) (F : Fam) {V : Set E6} (hV : IsOpen V) (g : E6 → ℝ)
    (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) :
    ∀ l : List (Fin 6), ∀ c ∈ V, Dop (Wpsi P F) l g c =
      (l.map (psiSign F)).prod * DIter P (l.map (psiPerm F)) g c := by
  intro l
  induction l with
  | nil => intro c _; simp [Dop, DIter]
  | cons a l ih =>
    intro c hc
    have hev : Dop (Wpsi P F) l g =ᶠ[nhds c] fun w => (l.map (psiSign F)).prod * DIter P (l.map (psiPerm F)) g w :=
      Filter.eventually_of_mem (hV.mem_nhds hc) (fun w hw => ih w hw)
    have hd : DifferentiableAt ℝ (DIter P (l.map (psiPerm F)) g) c :=
      (DIter_contDiffAt P g hg _ c hc).differentiableAt (by simp)
    show fderiv ℝ (Dop (Wpsi P F) l g) c (Wpsi P F a c) = _
    rw [hev.fderiv_eq, fderiv_const_mul hd]
    simp [Wpsi, DIter, Xf, mul_assoc, mul_comm, mul_left_comm]

/-- Transport of frame derivatives by `Φ_F⁻¹` (permutation of the frame with signs). -/
theorem DIter_psi (P : Params) (F : Fam) {V : Set E6} (hV : IsOpen V) (g : E6 → ℝ)
    (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) (l : List (Fin 6)) (z : E6) (hz : psiE F z ∈ V) :
    DIter P l (g ∘ psiE F) z = (l.map (psiSign F)).prod * DIter P (l.map (psiPerm F)) g (psiE F z) := by
  rw [DIter_comp_intertwine P (Wpsi P F) (contDiff_Wpsi P F) (psiE F) (contDiff_psiE F)
    (fun a z => fderiv_psi_Xf P F a z) hV g hg l z hz]
  exact Dop_psi_eq P F hV g hg l _ hz

end EinsteinSmallDiameter.Approx.BulkTorsion
