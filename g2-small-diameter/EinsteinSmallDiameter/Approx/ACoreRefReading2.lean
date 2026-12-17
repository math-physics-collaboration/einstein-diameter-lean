import EinsteinSmallDiameter.Approx.ACoreRefReading1
import EinsteinSmallDiameter.Approx.ACoreSmoothAux
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# ACoreRefReading2: the base plane map `n ↦ Φ_F(n,0)` and the left-invariant frame of `N` (U3)

`LamF F n = toE6 (Φ_F ⟨n¹,n²,n³,0,0,0⟩)`. Its derivative along the (scaled) left-invariant fields of `N`,
`wN s n a` (`a = 0,1,2`: `(s/L_T)∂₁`, `(s/L₂)∂₂`, `(s/L₃)(∂₃ + n²∂₁)`), is `± s` times a frame field `E_{π a}` of `H` at `LamF F n`
(`dLamF_frame`), with `π` a permutation of the indices, no assumption on the scales.
-/

open scoped ContDiff
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ACoreRR

open Construction Existence Nil Curv Curv.CS Curv.CD BulkTorsion

/-- `n ↦ Φ_F(n, 0)` in the chart `toE6`. -/
noncomputable def LamF (F : Fam) (n : E3) : E6 := toE6 (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)

theorem contDiff_LamF (F : Fam) : ContDiff ℝ ∞ (LamF F) := by
  have := (Curv.ShellS3.contDiff_phiE F).comp Curv.ShellS3.contDiff_embE3
  convert this using 1
  funext n
  simp [LamF]

theorem LamF0_comp (n : E3) (j : Fin 6) : LamF Fam.F0 n j = ![n 0, n 1, n 2, 0, 0, 0] j := by
  fin_cases j <;> simp [LamF, Phi]

theorem LamF3_comp (n : E3) (j : Fin 6) :
    LamF Fam.F3 n j = ![n 0 - n 2, 1, 1, 1 - n 1, 1 - n 2, 3 - n 1 - n 2] j := by
  fin_cases j <;> simp [LamF, Phi, Phi3_apply] <;> ring

theorem LamF1_comp (n : E3) (j : Fin 6) :
    LamF Fam.F1 n j = ![0, 0, 1 - n 2, -n 1, 1, -n 0 + n 1 * n 2 - n 1] j := by
  fin_cases j <;> simp [LamF, Phi, Phi1_apply] <;> ring

theorem LamF2_comp (n : E3) (j : Fin 6) :
    LamF Fam.F2 n j = ![-n 2, n 1 + 1, 0, 1, -n 2, -n 0 - n 2] j := by
  fin_cases j <;> simp [LamF, Phi, Phi2_apply] <;> ring

theorem fderiv_apply_line' {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
    (Λ : D → EuclideanSpace ℝ (Fin n)) (z v : D)
    (hΛ : DifferentiableAt ℝ Λ z) (i : Fin n) (q : ℝ → ℝ) (d : ℝ) (hq : HasDerivAt q d 0)
    (hΛq : ∀ t : ℝ, Λ (z + t • v) i = q t) : (fderiv ℝ Λ z v) i = d := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have h2 : HasFDerivAt Λ (fderiv ℝ Λ z) (z + (0:ℝ) • v) := by simpa using hΛ.hasFDerivAt
  have h3 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (h2.comp_hasDerivAt (0:ℝ) h1)
  have h4 : (fun t : ℝ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Λ (z + t • v))) = q := by
    funext t; exact hΛq t
  have h3' : HasDerivAt (fun t : ℝ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Λ (z + t • v)))
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ((fderiv ℝ Λ z) v)) 0 := h3
  rw [h4] at h3'
  exact (hq.unique h3').symm

theorem dLamF3_comp (n w : E3) (j : Fin 6) : (fderiv ℝ (LamF Fam.F3) n w) j =
    ![w 0 - w 2, 0, 0, -w 1, -w 2, -w 1 - w 2] j := by
  have hd : DifferentiableAt ℝ (LamF Fam.F3) n := ((contDiff_LamF Fam.F3).differentiable (by simp)) n
  fin_cases j
  · exact (fderiv_apply_line' _ n w hd (0 : Fin 6) (fun t => (n 0 - n 2) + (w 0 - w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (1 : Fin 6) (fun t => (1 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (2 : Fin 6) (fun t => (1 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (3 : Fin 6) (fun t => (1 - n 1) + (-w 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (4 : Fin 6) (fun t => (1 - n 2) + (-w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (5 : Fin 6) (fun t => (3 - n 1 - n 2) + (-w 1 - w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF3_comp]; ring)).trans (by simp)

theorem dLamF1_comp (n w : E3) (j : Fin 6) : (fderiv ℝ (LamF Fam.F1) n w) j =
    ![0, 0, -w 2, -w 1, 0, -w 0 + w 1 * n 2 + n 1 * w 2 - w 1] j := by
  have hd : DifferentiableAt ℝ (LamF Fam.F1) n := ((contDiff_LamF Fam.F1).differentiable (by simp)) n
  fin_cases j
  · exact (fderiv_apply_line' _ n w hd (0 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (1 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (2 : Fin 6) (fun t => (1 - n 2) + (-w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (3 : Fin 6) (fun t => (-n 1) + (-w 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (4 : Fin 6) (fun t => (1 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (5 : Fin 6)
      (fun t => (-n 0 + n 1 * n 2 - n 1) + (-w 0 + w 1 * n 2 + n 1 * w 2 - w 1) * t + (w 1 * w 2) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF1_comp]; ring)).trans (by simp)

theorem dLamF2_comp (n w : E3) (j : Fin 6) : (fderiv ℝ (LamF Fam.F2) n w) j =
    ![-w 2, w 1, 0, 0, -w 2, -w 0 - w 2] j := by
  have hd : DifferentiableAt ℝ (LamF Fam.F2) n := ((contDiff_LamF Fam.F2).differentiable (by simp)) n
  fin_cases j
  · exact (fderiv_apply_line' _ n w hd (0 : Fin 6) (fun t => (-n 2) + (-w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (1 : Fin 6) (fun t => (n 1 + 1) + (w 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (2 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (3 : Fin 6) (fun t => (1 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (4 : Fin 6) (fun t => (-n 2) + (-w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (5 : Fin 6) (fun t => (-n 0 - n 2) + (-w 0 - w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF2_comp]; ring)).trans (by simp)

theorem dLamF0_comp (n w : E3) (j : Fin 6) : (fderiv ℝ (LamF Fam.F0) n w) j =
    ![w 0, w 1, w 2, 0, 0, 0] j := by
  have hd : DifferentiableAt ℝ (LamF Fam.F0) n := ((contDiff_LamF Fam.F0).differentiable (by simp)) n
  fin_cases j
  · exact (fderiv_apply_line' _ n w hd (0 : Fin 6) (fun t => (n 0) + (w 0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (1 : Fin 6) (fun t => (n 1) + (w 1) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (2 : Fin 6) (fun t => (n 2) + (w 2) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp]; ring)).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (3 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (4 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp])).trans (by simp)
  · exact (fderiv_apply_line' _ n w hd (5 : Fin 6) (fun t => (0 : ℝ) + (0) * t + (0) * t ^ 2)
      _ (cfb_hasDerivAt_quad _ _ _) (fun t => by simp [LamF0_comp])).trans (by simp)

/-- The scaled left-invariant fields of `N` at `n`. -/
noncomputable def wN (P : Params) (s : ℝ) (n : E3) : Fin 3 → E3
  | 0 => (s / P.LT) • EuclideanSpace.single 0 1
  | 1 => (s / P.L2) • EuclideanSpace.single 1 1
  | 2 => (s / P.L3) • (n 1 • EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1)

/-- Signs of the transport of the frame of `N` by `Φ_F`. -/
def sgF : Fam → Fin 3 → ℝ
  | Fam.F0 => ![1, 1, 1]
  | Fam.F3 => ![1, -1, -1]
  | Fam.F1 => ![-1, -1, -1]
  | Fam.F2 => ![-1, 1, -1]

/-- Frame indices of the transport of the frame of `N` by `Φ_F`. -/
def pmF : Fam → Fin 3 → Fin 6
  | Fam.F0 => ![0, 1, 2]
  | Fam.F3 => ![0, 3, 4]
  | Fam.F1 => ![5, 3, 2]
  | Fam.F2 => ![5, 1, 4]

theorem abs_sgF (F : Fam) (a : Fin 3) : |sgF F a| = 1 := by
  cases F <;> fin_cases a <;> simp [sgF]

theorem dLamF_frame (P : Params) (s : ℝ) (F : Fam) (n : E3) (a : Fin 3) :
    fderiv ℝ (LamF F) n (wN P s n a) = (s * sgF F a) • Xf P (pmF F a) (LamF F n) := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext j
  cases F
  · rw [dLamF0_comp]
    fin_cases a <;> fin_cases j <;>
      simp [wN, Xf, frameVec, sgF, pmF, LamF0_comp, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4,
        toE6_symm_y5, toE6_symm_y6, hT, h2, h3] <;> field_simp
  · rw [dLamF3_comp]
    fin_cases a <;> fin_cases j <;>
      simp [wN, Xf, frameVec, sgF, pmF, LamF3_comp, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4,
        toE6_symm_y5, toE6_symm_y6, hT, h2, h3] <;> field_simp <;> ring
  · rw [dLamF1_comp]
    fin_cases a <;> fin_cases j <;>
      simp [wN, Xf, frameVec, sgF, pmF, LamF1_comp, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4,
        toE6_symm_y5, toE6_symm_y6, hT, h2, h3] <;> field_simp <;> ring
  · rw [dLamF2_comp]
    fin_cases a <;> fin_cases j <;>
      simp [wN, Xf, frameVec, sgF, pmF, LamF2_comp, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4,
        toE6_symm_y5, toE6_symm_y6, hT, h2, h3] <;> field_simp <;> ring

end ACoreRR
end Approx
end EinsteinSmallDiameter
