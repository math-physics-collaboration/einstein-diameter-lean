import EinsteinSmallDiameter.Approx.ParBoundAux3

/-!
# `bt_beta_bound`, part 1: transport of the frame components of `β` by `Φ_F⁻¹`

`RsigAt P y = G_σ + ⋆_⊥ d h_σ` (the "remainder" of the family `σ`, where `⋆_⊥ dh̄` cancels exactly and the rest is
`2m̃h̄κ + Σ_b[−χ_b(⋆_X − ⋆_⊥)d𝔥 + H^ch⋆_⊥dχ − dχ∧(𝖺+𝖻)]`, see `BetaBound2`).
`Rc P i j` is its frame component `(i,j)` as a function on `ℝ⁶`.
Here: `(pull2 Φ_F⁻¹ G_σ + ⋆^F_⊥ dh_F)(E_a,E_b) = s_a s_b Rc(π a, π b)(Φ_F⁻¹ y)` (`beta_family_comp`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

/-- `G_σ + ⋆_⊥ d h_σ` (the part of the curvature of `σ` which is not cancelled by `Σ⋆⊥dh`). -/
noncomputable def RsigAt (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  Gsigma P y + starPerp P y (dH (hσ P) y)

/-- The frame component `(i,j)` of `RsigAt` in the chart `ℝ⁶`. -/
noncomputable def Rc (P : Params) (i j : Fin 6) (w : E6) : ℝ :=
  RsigAt P (toE6.symm w) ![Xf P i w, Xf P j w]

/-- `(e^{cd})(E_a,E_b)` as a real number. -/
noncomputable def evp (c d a b : Fin 6) : ℝ :=
  (if c = a then 1 else 0) * (if d = b then 1 else 0) - (if c = b then 1 else 0) * (if d = a then 1 else 0)

theorem abs_evp_le (c d a b : Fin 6) : |evp c d a b| ≤ 1 := by
  unfold evp
  split_ifs <;> norm_num

theorem e2_eval (P : Params) (y : H) (c d a b : Fin 6) :
    e2 P y c d ![frameVec P y a, frameVec P y b] = evp c d a b := by
  unfold e2 evp
  rw [CD.wedge2_apply, eLin_frameVec, eLin_frameVec, eLin_frameVec, eLin_frameVec]

theorem starPerp_eval (P : Params) (y : H) (u : E6 →L[ℝ] ℝ) (a b : Fin 6) :
    starPerp P y u ![frameVec P y a, frameVec P y b] =
      u (frameVec P y 3) * evp 4 5 a b + u (frameVec P y 4) * evp 5 3 a b + u (frameVec P y 5) * evp 3 4 a b := by
  unfold starPerp
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, e2_eval, smul_eq_mul]

theorem starPerpF_eval (P : Params) (F : Fin 4) (y : H) (u : E6 →L[ℝ] ℝ) (a b : Fin 6) :
    starPerpF P F y u ![frameVec P y a, frameVec P y b] =
      sgF F * (u (frameVec P y (trI F 0)) * evp (trI F 1) (trI F 2) a b +
        u (frameVec P y (trI F 1)) * evp (trI F 2) (trI F 0) a b +
        u (frameVec P y (trI F 2)) * evp (trI F 0) (trI F 1) a b) := by
  unfold starPerpF
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, e2_eval, smul_eq_mul]

/-- Linearity of a 2-form in each slot (scalars). -/
theorem alt2_smul2 (G : E6 [⋀^Fin 2]→L[ℝ] ℝ) (s t : ℝ) (u v : E6) :
    G ![s • u, t • v] = s * t * G ![u, v] := by
  have h := G.toContinuousMultilinearMap.map_smul_univ ![s, t] ![u, v]
  have e : (fun i => (![s, t] : Fin 2 → ℝ) i • (![u, v] : Fin 2 → E6) i) = ![s • u, t • v] := by
    ext i; fin_cases i <;> rfl
  rw [e] at h
  simpa [Fin.prod_univ_two] using h

/-- The combinatorial identity of the transverse stars under `Φ_F⁻¹` (signed permutation of frame indices). -/
theorem star_table (F : Fin 4) (a b : Fin 6) (v : Fin 6 → ℝ) :
    sgF F * (psiSign (famOf F) (trI F 0) * v (psiPerm (famOf F) (trI F 0)) * evp (trI F 1) (trI F 2) a b +
        psiSign (famOf F) (trI F 1) * v (psiPerm (famOf F) (trI F 1)) * evp (trI F 2) (trI F 0) a b +
        psiSign (famOf F) (trI F 2) * v (psiPerm (famOf F) (trI F 2)) * evp (trI F 0) (trI F 1) a b) =
      psiSign (famOf F) a * psiSign (famOf F) b *
        (v 3 * evp 4 5 (psiPerm (famOf F) a) (psiPerm (famOf F) b) +
          v 4 * evp 5 3 (psiPerm (famOf F) a) (psiPerm (famOf F) b) +
          v 5 * evp 3 4 (psiPerm (famOf F) a) (psiPerm (famOf F) b)) := by
  fin_cases F <;> fin_cases a <;> fin_cases b <;>
    simp [evp, sgF, trI, famOf, psiSign, psiPerm]

/-- `Φ_F⁻¹` maps the frame vector `E_c(y)` to `s_c E_{π c}(Φ_F⁻¹y)`. -/
theorem dpsi_frame (P : Params) (F : Fam) (y : H) (c : Fin 6) :
    fderiv ℝ (toE6 ∘ ⇑(Phi F)⁻¹ ∘ toE6.symm) (toE6 y) (frameVec P y c) =
      psiSign F c • frameVec P ((Phi F)⁻¹ y) (psiPerm F c) := by
  have h := fderiv_psi_Xf P F c (toE6 y)
  have e1 : Xf P c (toE6 y) = frameVec P y c := by simp [Xf]
  have e2 : Xf P (psiPerm F c) (psiE F (toE6 y)) = frameVec P ((Phi F)⁻¹ y) (psiPerm F c) := by
    simp [Xf, psiE]
  rw [e1, e2] at h
  exact h

/-- Components of the pull-back of a 2-form by `Φ_F⁻¹` on the frame. -/
theorem pull2_frame_eval (P : Params) (F : Fam) (G : H → E6 [⋀^Fin 2]→L[ℝ] ℝ) (y : H) (a b : Fin 6) :
    pull2 (⇑(Phi F)⁻¹) G y ![frameVec P y a, frameVec P y b] =
      psiSign F a * psiSign F b * G ((Phi F)⁻¹ y)
        ![frameVec P ((Phi F)⁻¹ y) (psiPerm F a), frameVec P ((Phi F)⁻¹ y) (psiPerm F b)] := by
  unfold pull2
  show G ((Phi F)⁻¹ y) (fun i => (fderiv ℝ (toE6 ∘ ⇑(Phi F)⁻¹ ∘ toE6.symm) (toE6 y)) (![frameVec P y a, frameVec P y b] i)) = _
  have e : (fun i => (fderiv ℝ (toE6 ∘ ⇑(Phi F)⁻¹ ∘ toE6.symm) (toE6 y)) (![frameVec P y a, frameVec P y b] i)) =
      ![psiSign F a • frameVec P ((Phi F)⁻¹ y) (psiPerm F a), psiSign F b • frameVec P ((Phi F)⁻¹ y) (psiPerm F b)] := by
    ext i; fin_cases i
    · exact congrArg (fun v => v) (dpsi_frame P F y a) ▸ rfl
    · exact congrArg (fun v => v) (dpsi_frame P F y b) ▸ rfl
  rw [e, alt2_smul2]

theorem dH_hFi_chain (P : Params) (F : Fam) (y : H)
    (hd : DifferentiableAt ℝ (gσ P) (psiE F (toE6 y))) (v : E6) :
    dH (fun y => hF P F y) y v = dH (hσ P) ((Phi F)⁻¹ y) (fderiv ℝ (psiE F) (toE6 y) v) := by
  have e1 : (fun y => hF P F y) ∘ toE6.symm = gσ P ∘ psiE F := hF_chart_eq P F
  have e2 : dH (hσ P) ((Phi F)⁻¹ y) = fderiv ℝ (gσ P) (psiE F (toE6 y)) := by
    unfold dH
    have : toE6 ((Phi F)⁻¹ y) = psiE F (toE6 y) := by simp [psiE]
    rw [this]; rfl
  have hpsi : DifferentiableAt ℝ (psiE F) (toE6 y) := ((contDiff_psiE F).differentiable (by simp)) _
  have e3 : dH (fun y => hF P F y) y = fderiv ℝ (gσ P ∘ psiE F) (toE6 y) := by
    unfold dH; rw [e1]
  rw [e3, e2, fderiv_comp _ hd hpsi]
  rfl

/-- The frame component of the family-`F` part of `β` is a signed permutation of that of `R_σ`. -/
theorem beta_family_comp (P : Params) (F : Fin 4) (y : H)
    (hd : DifferentiableAt ℝ (gσ P) (psiE (famOf F) (toE6 y))) (a b : Fin 6) :
    pull2 (⇑(Phi (famOf F))⁻¹) (Gsigma P) y ![frameVec P y a, frameVec P y b] +
        starPerpF P F y (dH (hFi P F) y) ![frameVec P y a, frameVec P y b] =
      psiSign (famOf F) a * psiSign (famOf F) b *
        Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) (toE6 y)) := by
  rw [pull2_frame_eval]
  have hy' : toE6.symm (psiE (famOf F) (toE6 y)) = (Phi (famOf F))⁻¹ y := by simp [psiE]
  have hRc : Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) (toE6 y)) =
      Gsigma P ((Phi (famOf F))⁻¹ y) ![frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) a),
        frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) b)] +
      starPerp P ((Phi (famOf F))⁻¹ y) (dH (hσ P) ((Phi (famOf F))⁻¹ y))
        ![frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) a), frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) b)] := by
    unfold Rc RsigAt Xf
    rw [hy']
    simp
  rw [hRc, starPerpF_eval, starPerp_eval, mul_add]
  congr 1
  have hu : ∀ c : Fin 6, dH (hFi P F) y (frameVec P y c) =
      psiSign (famOf F) c * dH (hσ P) ((Phi (famOf F))⁻¹ y) (frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) c)) := by
    intro c
    have h1 := dH_hFi_chain P (famOf F) y hd (frameVec P y c)
    have h2 : fderiv ℝ (psiE (famOf F)) (toE6 y) (frameVec P y c) =
        psiSign (famOf F) c • frameVec P ((Phi (famOf F))⁻¹ y) (psiPerm (famOf F) c) := dpsi_frame P (famOf F) y c
    unfold hFi
    rw [h1, h2, map_smul, smul_eq_mul]
  simp only [hu]
  have := star_table F a b (fun c => dH (hσ P) ((Phi (famOf F))⁻¹ y) (frameVec P ((Phi (famOf F))⁻¹ y) c))
  linear_combination this

end EinsteinSmallDiameter.Approx.BulkTorsion
