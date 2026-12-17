import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHBuild.Stereo
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# L7, lemma M1: the metric field `gField` is `C^∞` on `Yset` (smoothness across the bolt)

`gmat y a b = Gform (Sinv y) (dSinv_y e_a) (dSinv_y e_b)`. `Gform S X Y` is a sum of four terms, each a
coefficient `c (muOfS S)` (`c ∈ {cNu, c8, c3, c6}`, `C^∞` on `(−1, 1)`, `MuSmooth.lean`) times a polynomial in the
entries of `projP S`, `normN S`, `X`, `Y`; `projP` and `normN` are `C^∞` where `det S > −1/(3√6)` (`MuSmooth.lean`:
`lamTopOfDet_mdet_contDiffAt`, `lamTopOfDet_denom_pos`). No `0/0` occurs: the coefficient functions are
written with positive denominators (G-mu `cNu_contDiffOn` … `c6_contDiffOn`).
-/

open scoped ContDiff
open EinsteinSmallDiameter.Construction

namespace EinsteinSmallDiameter.AHBuild.MetricM1

open EinsteinSmallDiameter.AHBuild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entries of a `C^∞` matrix-valued map are `C^∞`. -/
theorem entry {A : E → M3} {y : E} (hA : ContDiffAt ℝ ∞ A y) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => A y i j) y :=
  contDiffAt_pi.1 (contDiffAt_pi.1 hA i) j

/-- Matrix product of `C^∞` maps. -/
theorem mmul_cd {A B : E → M3} {y : E} (hA : ContDiffAt ℝ ∞ A y) (hB : ContDiffAt ℝ ∞ B y) :
    ContDiffAt ℝ ∞ (fun y => mmul (A y) (B y)) y := by
  unfold mmul
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  exact ContDiffAt.sum fun k _ => (entry hA i k).mul (entry hB k j)

/-- Trace of a `C^∞` map. -/
theorem mtr_cd {A : E → M3} {y : E} (hA : ContDiffAt ℝ ∞ A y) :
    ContDiffAt ℝ ∞ (fun y => mtr (A y)) y := by
  unfold mtr
  exact ContDiffAt.sum fun i _ => entry hA i i

/-- `projP` is `C^∞` at `S` with `det S > −1/(3√6)`. -/
theorem projP_cd {S : M3} (hd : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ projP S := by
  have hl := lamTopOfDet_mdet_contDiffAt hd
  have hden := lamTopOfDet_denom_pos hd
  have hid : ContDiffAt ℝ ∞ (fun S' : M3 => S') S := contDiffAt_id
  have h1 : ContDiffAt ℝ ∞ (fun S' : M3 => (3 * lamTopOfDet (mdet S') ^ 2 - 1 / 2)⁻¹) S :=
    ((contDiffAt_const.mul (hl.pow 2)).sub contDiffAt_const).inv hden.ne'
  have h2 : ContDiffAt ℝ ∞ (fun S' : M3 => mmul S' S' + lamTopOfDet (mdet S') • S' +
      (lamTopOfDet (mdet S') ^ 2 - 1 / 2) • mId) S :=
    ((mmul_cd hid hid).add (ContDiffAt.smul (𝕜' := ℝ) hl hid)).add
      (ContDiffAt.smul (𝕜' := ℝ) ((hl.pow 2).sub contDiffAt_const) contDiffAt_const)
  unfold projP
  exact ContDiffAt.smul (𝕜' := ℝ) h1 h2

/-- `normN` is `C^∞` at `S` with `det S > −1/(3√6)`. -/
theorem normN_cd {S : M3} (hd : -1 / (3 * Real.sqrt 6) < mdet S) :
    ContDiffAt ℝ ∞ normN S := by
  have hl := lamTopOfDet_mdet_contDiffAt hd
  have hP := projP_cd hd
  have hid : ContDiffAt ℝ ∞ (fun S' : M3 => S') S := contDiffAt_id
  unfold normN
  exact (hid.sub (ContDiffAt.smul (𝕜' := ℝ) (contDiffAt_const.mul hl) hP)).add
    (ContDiffAt.smul (𝕜' := ℝ) (hl.div_const 2) contDiffAt_const)

/-- **The ambient form along `C^∞` maps.** If `s, x, w` are `C^∞` at `y` and `s y ∈ S⁴ ∩ Y`, then
`y ↦ Gform (s y) (x y) (w y)` is `C^∞` at `y`. -/
theorem Gform_comp_cd {s x w : E → M3} {y : E} (hs : ContDiffAt ℝ ∞ s y)
    (hx : ContDiffAt ℝ ∞ x y) (hw : ContDiffAt ℝ ∞ w y)
    (hsym : ∀ i j, s y i j = s y j i) (htr : mtr (s y) = 0) (hn : mtr (mmul (s y) (s y)) = 1)
    (hd : -1 / (3 * Real.sqrt 6) < mdet (s y)) :
    ContDiffAt ℝ ∞ (fun y => Gform (s y) (x y) (w y)) y := by
  have hNu := (contDiffAt_comp_muOfS cNu_contDiffOn hsym htr hn hd).comp y hs
  have h8 := (contDiffAt_comp_muOfS c8_contDiffOn hsym htr hn hd).comp y hs
  have h3 := (contDiffAt_comp_muOfS c3_contDiffOn hsym htr hn hd).comp y hs
  have h6 := (contDiffAt_comp_muOfS c6_contDiffOn hsym htr hn hd).comp y hs
  have hP : ContDiffAt ℝ ∞ (fun y => projP (s y)) y := (projP_cd hd).comp y hs
  have hN : ContDiffAt ℝ ∞ (fun y => normN (s y)) y := (normN_cd hd).comp y hs
  have hQ : ContDiffAt ℝ ∞ (fun y => mId - projP (s y)) y := contDiffAt_const.sub hP
  unfold Gform
  dsimp only
  refine ((ContDiffAt.add ?_ ?_).add ?_).add ?_
  · refine hNu.mul (ContDiffAt.sub ?_ ?_)
    · exact mtr_cd (mmul_cd (mmul_cd (mmul_cd hQ hx) hQ) hw)
    · exact ((mtr_cd (mmul_cd hP hx)).mul (mtr_cd (mmul_cd hP hw))).div_const 2
  · exact h8.mul ((mtr_cd (mmul_cd hN hx)).mul (mtr_cd (mmul_cd hN hw)))
  · exact h3.mul (mtr_cd (mmul_cd (mmul_cd (mmul_cd hP hx) hQ) hw))
  · refine h6.mul (ContDiffAt.div_const (ContDiffAt.add ?_ ?_) 2)
    · exact mtr_cd (mmul_cd (mmul_cd (mmul_cd hN hx) hP) hw)
    · exact mtr_cd (mmul_cd (mmul_cd (mmul_cd hN hw) hP) hx)

/-- `y ↦ dSinv_y v` is `C^∞`. -/
theorem dSinv_cd (v : E4) (y : E4) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Sinv y v) y :=
  ((contDiff_infty_iff_fderiv.1 contDiff_Sinv).2.clm_apply contDiff_const).contDiffAt

/-- The coordinate matrix `gmat · a b` is `C^∞` at every point of `Yset`. -/
theorem gmat_cd {y : E4} (hy : -1 / (3 * Real.sqrt 6) < mdet (Sinv y)) (a b : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => gmat y a b) y := by
  unfold gmat
  exact Gform_comp_cd contDiff_Sinv.contDiffAt (dSinv_cd _ y) (dSinv_cd _ y)
    (onS4_Sinv y).1 (onS4_Sinv y).2.1 (onS4_Sinv y).2.2 hy

/-- **Lemma M1.** `gField` is `C^∞` at every point of `Yset`. -/
theorem gField_contDiffAt' {y : E4} (hy : y ∈ Yset) : ContDiffAt ℝ ∞ gField y := by
  have hy' : -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := hy
  -- instance synthesis of `IsBoundedSMul ℝ (E4 →L E4 →L ℝ)` fails in this Mathlib: give it by hand
  have : IsBoundedSMul ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) _ _ _
  unfold gField
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    ContDiffAt.smul (𝕜' := ℝ) (gmat_cd hy' a b) contDiffAt_const

end EinsteinSmallDiameter.AHBuild.MetricM1
