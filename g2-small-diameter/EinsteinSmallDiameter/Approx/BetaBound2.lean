import EinsteinSmallDiameter.Approx.BetaBound1
import EinsteinSmallDiameter.Approx.CurvatureClosedAux7b

/-!
# `bt_beta_bound`, part 2: the explicit frame components of `R_σ = G_σ + ⋆_⊥ dh_σ`

The `⋆_⊥dh̄` part of `G_σ` cancels against `⋆_⊥ d h_σ` exactly; near a point whose base point is within `3/8` of the lattice
point `λ_{mn₀}` (one array only), with `X = X_b(y)` the transverse coordinates of that array, `χ = χ(ρ_X/ρ₀)`,
`g_c = ∂_c 𝔥(X)`, `χ_c = ∂_cχ`, `H = H^ch(X)`, `bb = 4m̃ε(1 − log(ρ_X/4L_T))`, `A, B` the primitives of `𝖺`:
```
R_σ(E_i,E_j) = 2m̃ h̄^r κ(E_i,E_j) + blkMain + blkTail,
blkMain = 2m̃χ[g₀X¹e⁵¹.. ]   (the difference ⋆_X d𝔥 − ⋆_⊥ d𝔥 = −2m̃(g₀(X⁵e⁴¹+X⁴e⁴²)+g₁(X⁵e¹³+X⁴e²³)), 0-based indices),
blkTail = H(χ₀e⁴⁵ + χ₁e⁵³) − (χ₀B − χ₁A)e³⁴ − bb(χ₀X⁴e³¹ − χ₀X⁵e³² + χ₁X⁴e⁴¹ − χ₁X⁵e⁴²).
```
`Rc_caseA` is the exact identity (all points of the neighbourhood, including the axis), `Rc_caseB` the same with no array.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Defs

/-- The cut-off `χ(ρ_X/ρ₀)`, `ρ₀ = L₂/4`, as a function of the transverse coordinates. -/
noncomputable def chiXf (P : Params) (X : E3a) : ℝ := cutoff (rhoAx X / (P.L2 / 4))

/-- `∂_c χ`. -/
noncomputable def chiG (P : Params) (c : Fin 3) (X : E3a) : ℝ := fderiv ℝ (chiXf P) X (ev3 c)

/-- `∂_c 𝔥`. -/
noncomputable def gArr (P : Params) (c : Fin 3) (X : E3a) : ℝ := fderiv ℝ (hArr P) X (ev3 c)

/-- The coefficient of `𝖻`: `4m̃ε(1 − log(ρ_X/4L_T))`. -/
noncomputable def bbX (P : Params) (X : E3a) : ℝ :=
  4 * Scales.mt P * Scales.ε P * (1 - Real.log (rhoAx X / (4 * P.LT)))

/-- `A = ∫₀^z ∂₅H^ch`. -/
noncomputable def AxF (P : Params) (X : E3a) : ℝ := aInt P (ev3 1) X

/-- `B = −∫₀^z ∂₄H^ch`. -/
noncomputable def BxF (P : Params) (X : E3a) : ℝ := -(aInt P (ev3 0) X)

/-- Main part of the block: `−χ(⋆_X d𝔥 − ⋆_⊥ d𝔥)` in the frame. -/
noncomputable def blkMain (P : Params) (i j : Fin 6) (X : E3a) : ℝ :=
  2 * Scales.mt P * (chiXf P X *
    (evp 4 1 i j * (gArr P 0 X * X 1) + evp 4 2 i j * (gArr P 0 X * X 0) +
      evp 1 3 i j * (gArr P 1 X * X 1) + evp 2 3 i j * (gArr P 1 X * X 0)))

/-- Tail of the block, supported where `dχ ≠ 0`: `H^ch ⋆_⊥dχ − dχ∧(𝖺+𝖻)`. -/
noncomputable def blkTail (P : Params) (i j : Fin 6) (X : E3a) : ℝ :=
  hCh P X * (evp 4 5 i j * chiG P 0 X + evp 5 3 i j * chiG P 1 X) -
    (evp 3 4 i j * (chiG P 0 X * BxF P X - chiG P 1 X * AxF P X) +
      bbX P X * (evp 3 1 i j * (chiG P 0 X * X 0) - evp 3 2 i j * (chiG P 0 X * X 1) +
        evp 4 1 i j * (chiG P 1 X * X 0) - evp 4 2 i j * (chiG P 1 X * X 1)))

end Defs

section Frame

/-- `dX_c(E_k)`: the transverse coordinates along the frame (`fderiv_Xarr_frame`). -/
theorem dH_Xc_frame (P : Params) (mn : ℤ × ℤ) (c : Fin 3) (y : H) (k : Fin 6) :
    dH (Xc P mn c) y (frameVec P y k) = wArr P k (Xarr P (2 * mn.1) (2 * mn.2) y) c := by
  have h1 := fderiv_Xarr_apply P mn (toE6 y) (frameVec P y k) c
  have h2 := fderiv_Xarr_frame P (2 * mn.1) (2 * mn.2) k (toE6 y)
  simp only [Equiv.symm_apply_apply] at h1 h2
  have e : Xf P k (toE6 y) = frameVec P y k := by simp [Xf]
  rw [e] at h2
  rw [← h1, h2]

/-- Chain rule: a function of the transverse coordinates differentiated along the frame. -/
theorem dH_compX_frame (P : Params) (mn : ℤ × ℤ) (f : E3a → ℝ) (y : H)
    (hf : DifferentiableAt ℝ f (Xarr P (2 * mn.1) (2 * mn.2) y)) (k : Fin 6) :
    dH (fun y' => f (Xarr P (2 * mn.1) (2 * mn.2) y')) y (frameVec P y k) =
      fderiv ℝ f (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P k (Xarr P (2 * mn.1) (2 * mn.2) y)) := by
  have hX := hX_diff P mn (toE6 y)
  have h2 := fderiv_Xarr_frame P (2 * mn.1) (2 * mn.2) k (toE6 y)
  simp only [Equiv.symm_apply_apply] at h2 hX
  have e : Xf P k (toE6 y) = frameVec P y k := by simp [Xf]
  rw [e] at h2
  unfold dH
  have hcomp : HasFDerivAt ((fun y' => f (Xarr P (2 * mn.1) (2 * mn.2) y')) ∘ toE6.symm)
      ((fderiv ℝ f (Xarr P (2 * mn.1) (2 * mn.2) y)).comp
        (fderiv ℝ (fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) (toE6 y))) (toE6 y) := by
    have := HasFDerivAt.comp (g := f) (f := fun w : E6 => Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) (toE6 y)
      (by simpa using hf.hasFDerivAt) hX.hasFDerivAt
    exact this
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, h2]

/-- `∂_z χ = 0` (the cut-off only depends on `(X⁴, X⁵)`). -/
theorem chiG_two (P : Params) (X : E3a) : chiG P 2 X = 0 := by
  have hρ0 : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hd : DifferentiableAt ℝ (chiXf P) X := ((contDiff_chiX _ hρ0).differentiable (by simp)) X
  unfold chiG
  refine fderiv_eq_of_hasDerivAt_line hd 2 ?_
  have : (fun s : ℝ => chiXf P (X + s • ev3 2)) = fun _ => chiXf P X := by
    funext s
    unfold chiXf rhoAx
    simp [ev3]
  rw [this]
  exact hasDerivAt_const _ _

end Frame

section Eval

/-- Value of `a+b` on a frame vector (`𝖺 = A dX⁴ + B dX⁵`, `𝖻 = bb(X⁴e² − X⁵e³)`). -/
theorem aBbB_eval (P : Params) (mn : ℤ × ℤ) (y : H) (k : Fin 6) :
    (aB P mn y + bB P mn y) (frameVec P y k) =
      AxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P k (Xarr P (2 * mn.1) (2 * mn.2) y) 0 +
      BxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P k (Xarr P (2 * mn.1) (2 * mn.2) y) 1 +
      bbX P (Xarr P (2 * mn.1) (2 * mn.2) y) *
        ((Xarr P (2 * mn.1) (2 * mn.2) y) 0 * (if (1 : Fin 6) = k then 1 else 0) -
          (Xarr P (2 * mn.1) (2 * mn.2) y) 1 * (if (2 : Fin 6) = k then 1 else 0)) := by
  simp only [aB, bB, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    smul_eq_mul, dH_Xc_frame, eLin_frameVec]
  unfold AxF BxF bbX aInt rhoB Xc
  simp only [ev3]

theorem dchi_eval (P : Params) (mn : ℤ × ℤ) (y : H) (k : Fin 6) :
    dH (chiB P mn) y (frameVec P y k) =
      fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P k (Xarr P (2 * mn.1) (2 * mn.2) y)) := by
  have hρ0 : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hd : DifferentiableAt ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) :=
    ((contDiff_chiX _ hρ0).differentiable (by simp)) _
  have e : chiB P mn = fun y' => chiXf P (Xarr P (2 * mn.1) (2 * mn.2) y') := rfl
  rw [e]
  exact dH_compX_frame P mn (chiXf P) y hd k

/-- The frame value of `dχ` (only `E₄, E₅` see it). -/
theorem dchi_frame (P : Params) (X : E3a) (k : Fin 6) :
    fderiv ℝ (chiXf P) X (wArr P k X) =
      (if k = 3 then chiG P 0 X else 0) + (if k = 4 then chiG P 1 X else 0) := by
  have h0 : fderiv ℝ (chiXf P) X (0 : E3a) = 0 := map_zero _
  fin_cases k
  · simp [wArr]
  · simp only [wArr, map_smul, smul_eq_mul]
    have := chiG_two P X
    unfold chiG at this
    simp [this]
  · simp only [wArr, map_smul, smul_eq_mul]
    have := chiG_two P X
    unfold chiG at this
    simp [this]
  · simp [wArr, chiG]
  · simp [wArr, chiG]
  · have := chiG_two P X
    unfold chiG at this
    simp [wArr, this]

theorem GTerm_eval (P : Params) (mn : ℤ × ℤ) (y : H) (i j : Fin 6) :
    CS.GTerm P mn y ![frameVec P y i, frameVec P y j] =
      -(chiXf P (Xarr P (2 * mn.1) (2 * mn.2) y)) *
        (gArr P 0 (Xarr P (2 * mn.1) (2 * mn.2) y) *
            (wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 1 * wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 2 -
              wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 1 * wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 2) +
          gArr P 1 (Xarr P (2 * mn.1) (2 * mn.2) y) *
            (wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 2 * wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 0 -
              wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 2 * wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 0) +
          gArr P 2 (Xarr P (2 * mn.1) (2 * mn.2) y) *
            (wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 0 * wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 1 -
              wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 0 * wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 1)) -
      ellB P mn y *
        (fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P 3 (Xarr P (2 * mn.1) (2 * mn.2) y)) * evp 4 5 i j +
          fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P 4 (Xarr P (2 * mn.1) (2 * mn.2) y)) * evp 5 3 i j +
          fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P 5 (Xarr P (2 * mn.1) (2 * mn.2) y)) * evp 3 4 i j) -
      (fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y)) *
          ((AxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 0 +
            BxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y) 1 +
            bbX P (Xarr P (2 * mn.1) (2 * mn.2) y) *
              ((Xarr P (2 * mn.1) (2 * mn.2) y) 0 * (if (1 : Fin 6) = j then 1 else 0) -
                (Xarr P (2 * mn.1) (2 * mn.2) y) 1 * (if (2 : Fin 6) = j then 1 else 0)))) -
        fderiv ℝ (chiXf P) (Xarr P (2 * mn.1) (2 * mn.2) y) (wArr P j (Xarr P (2 * mn.1) (2 * mn.2) y)) *
          ((AxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 0 +
            BxF P (Xarr P (2 * mn.1) (2 * mn.2) y) * wArr P i (Xarr P (2 * mn.1) (2 * mn.2) y) 1 +
            bbX P (Xarr P (2 * mn.1) (2 * mn.2) y) *
              ((Xarr P (2 * mn.1) (2 * mn.2) y) 0 * (if (1 : Fin 6) = i then 1 else 0) -
                (Xarr P (2 * mn.1) (2 * mn.2) y) 1 * (if (2 : Fin 6) = i then 1 else 0))))) := by
  unfold CS.GTerm starXdh
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, CD.wedge2_apply,
    starPerp_eval, dH_Xc_frame, dchi_eval, aBbB_eval, smul_eq_mul]
  have hχ : chiB P mn y = chiXf P (Xarr P (2 * mn.1) (2 * mn.2) y) := rfl
  rw [hχ]
  unfold gArr
  ring

end Eval

end EinsteinSmallDiameter.Approx.BulkTorsion
