import EinsteinSmallDiameter.Approx.ACoreSmoothAux
import EinsteinSmallDiameter.Approx.BulkTorsionTheta
import EinsteinSmallDiameter.Approx.BulkTorsionFrame

/-!
# `TStdSmoothAux`: smoothness of `tStd` where `r_min > 0` and `stdForm c` is positive

`bt_tStd_smooth'` is smoothness of `tStd` away from the planes and where `stdForm c` is positive: `aStd(c)` uses
`Θ(stdForm c)`, which has the junk value `ψ₀` at non-positive forms (`stdForm c` is positive iff all `c_F > 0`), and
`c_F = 1 + Σ h_{F'}` crosses `0` off the planes. Everything else is smooth off the planes:
`h_F` (`hF_smooth_of_rPlane`), `Fval` (`HasPaperCurvature` and `contDiffAt_curvAt`), frame vectors, `β`, `(dh_F)_∥`.
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv Curv.CS Curv.CD

/-- Smoothness of `y ↦ f y (u y, v y)` for a smooth family of 2-forms `f` and smooth vectors `u, v`. -/
theorem contDiffAt_alt2_apply_gen {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → E [⋀^Fin 2]→L[ℝ] ℝ} {u v : X → E} (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (fun y => f y ![u y, v y]) x := by
  let Lc := (ContinuousAlternatingMap.curryLeftLI (n := 1) (𝕜 := ℝ) (E := E) (F := ℝ))
  have e : ∀ y, f y ![u y, v y] =
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (ι := Fin 1) 0).symm
        ((Lc (f y)) (u y))) (v y) := by
    intro y
    have h1 := ContinuousAlternatingMap.curryLeft_apply_apply (f y) (u y) (fun _ : Fin 1 => v y)
    have h2 : (Matrix.vecCons (u y) (fun _ : Fin 1 => v y) : Fin 2 → E) = ![u y, v y] := by
      ext i; fin_cases i <;> rfl
    rw [h2] at h1
    rw [← h1]
    rfl
  simp only [e]
  have hLc : ContDiff ℝ ∞ Lc := LinearIsometry.contDiff (𝕜 := ℝ) (E := E [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) Lc
  have h3 := hLc.contDiffAt.comp x hf
  have h4 := h3.clm_apply hu
  have h5 := (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (ι := Fin 1) 0).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp x h4)
  exact h5.clm_apply hv

variable {Is : ℕ → ConstructionInput}

/-- `c_F` is smooth at a point of `H°` (the planes of the other families are the only singularities). -/
theorem cF_smooth_of_rmin (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => cF P F (toE6.symm w)) z := by
  unfold cF
  refine contDiffAt_const.add (ContDiffAt.sum fun F' _ => ?_)
  have h := hF_smooth_of_rPlane P h23 F' (toE6.symm z)
    (fun a b c hp => lt_of_lt_of_le hz (rmin_le_rPlane _ _ _ ⟨F', a, b, c, hp⟩ _))
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem hFi_smooth_of_rmin (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (hFi P F ∘ toE6.symm) z := by
  have h := hF_smooth_of_rPlane P h23 (famOf F) (toE6.symm z)
    (fun a b c hp => lt_of_lt_of_le hz (rmin_le_rPlane _ _ _ ⟨famOf F, a, b, c, hp⟩ _))
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The curvature form `Fval` is smooth at a point of `H°` for the curvature of `HasPaperCurvature`. -/
theorem Fval_smooth (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (z : E6)
    (hz : toE6.symm z ∈ Hcirc) : ContDiffAt ℝ ∞ (fun w : E6 => Fval I (toE6.symm w)) z := by
  obtain ⟨⟨a, b, ω24, ω35, h24, h35, -, -, hFeq⟩, -⟩ := hF
  have hop : IsOpen {w : E6 | toE6.symm w ∈ Hcirc} :=
    HcircOpens.isOpen.preimage continuous_toE6_symm
  have hev : ∀ᶠ w in nhds z, toE6.symm w ∈ Hcirc := hop.mem_nhds hz
  have hz' : toE6.symm z ∈ (HcircOpens : Set H) := hz
  obtain ⟨C24, hC24⟩ : ∃ C : E6 [⋀^Fin 2]→L[ℝ] ℝ, C = ω24.val ⟨toE6.symm z, hz'⟩ := ⟨_, rfl⟩
  obtain ⟨C35, hC35⟩ : ∃ C : E6 [⋀^Fin 2]→L[ℝ] ℝ, C = ω35.val ⟨toE6.symm z, hz'⟩ := ⟨_, rfl⟩
  have hcurv := contDiffAt_curvAt I.P h23 (toE6.symm z) hz
  rw [Equiv.apply_symm_apply] at hcurv
  have hrhs : ContDiffAt ℝ ∞ (fun w : E6 => curvAt I.P (toE6.symm w) -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • C24 + (2 * Real.pi * I.P.gs * b) • C35)) z :=
    hcurv.sub contDiffAt_const
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  have hw' : toE6.symm w ∈ (HcircOpens : Set H) := hw
  have e1 : Fval I (toE6.symm w) = I.F.val ⟨toE6.symm w, hw'⟩ := by
    unfold Fval; exact dif_pos hw'
  obtain ⟨Fv, hFv⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = I.F.val ⟨toE6.symm w, hw'⟩ := ⟨_, rfl⟩
  obtain ⟨A24, hA24⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω24.val ⟨toE6.symm w, hw'⟩ := ⟨_, rfl⟩
  obtain ⟨A35, hA35⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω35.val ⟨toE6.symm w, hw'⟩ := ⟨_, rfl⟩
  have e2 : Fv = curvAt I.P (toE6.symm w) -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • A24 + (2 * Real.pi * I.P.gs * b) • A35) := by
    rw [hFv, hA24, hA35, hFeq]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, curvF_val' I.P h23]
    rfl
  have e3 : A24 = C24 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hC24, hA24]
    exact (h24 _ v).trans (h24 _ v).symm
  have e4 : A35 = C35 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hC35, hA35]
    exact (h35 _ v).trans (h35 _ v).symm
  rw [e1, ← hFv, e2, e3, e4]

theorem starPerpF_smooth (P : Params) (F : Fin 4) {z : E6} {u : E6 → E6 →L[ℝ] ℝ}
    (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (fun w : E6 => starPerpF P F (toE6.symm w) (u w)) z := by
  unfold starPerpF
  have h : ∀ i : Fin 6, ContDiffAt ℝ ∞ (fun w : E6 => u w (frameVec P (toE6.symm w) i)) z :=
    fun i => hu.clm_apply (contDiff_frameVec P i).contDiffAt
  exact ((((h _).smul (contDiffAt_e2 P _ _ z)).add ((h _).smul (contDiffAt_e2 P _ _ z))).add
    ((h _).smul (contDiffAt_e2 P _ _ z))).const_smul _

theorem dH_hFi_smooth (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => dH (hFi P F) (toE6.symm w)) z := by
  have hs := hFi_smooth_of_rmin P h23 F z hz
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (hFi P F ∘ toE6.symm)) z := hs.fderiv_right (m := ∞) (by simp)
  simpa [dH] using h2

theorem betaAt_smooth (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (z : E6)
    (hz : 0 < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => betaAt I (toE6.symm w)) z := by
  have hc : toE6.symm z ∈ Hcirc := (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos _).1 hz
  unfold betaAt
  exact ((Fval_smooth I hF h23 z hc).sub (contDiffAt_F0 I.P z)).add
    (ContDiffAt.sum fun F _ => starPerpF_smooth I.P F (dH_hFi_smooth I.P h23 F z hz))

theorem betaStd_smooth (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (z : E6)
    (hz : 0 < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => betaStd I (toE6.symm w)) z := by
  unfold betaStd
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, if_true]
    exact (contDiffAt_alt2_apply_gen (betaAt_smooth I hF h23 z hz) (contDiff_frameVec I.P a).contDiffAt
      (contDiff_frameVec I.P b).contDiffAt).smul contDiffAt_const
  · simp only [hab, if_false]
    exact contDiffAt_const

theorem parStd_smooth (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) :
    ContDiffAt ℝ ∞ (fun w : E6 => parStd P F (toE6.symm w)) z := by
  unfold parStd
  exact ContDiffAt.sum fun j _ => ((dH_hFi_smooth P h23 F z hz).clm_apply
    (contDiff_frameVec P (plI F j)).contDiffAt).smul contDiffAt_const

theorem aStd_cvec_smooth (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)) (hpos : IsPositive (stdForm (cvec P (toE6.symm z)))) :
    ContDiffAt ℝ ∞ (fun w : E6 => aStd (cvec P (toE6.symm w))) z := by
  have hcv : ContDiffAt ℝ ∞ (fun w : E6 => cvec P (toE6.symm w)) z :=
    contDiffAt_pi.2 fun F => cF_smooth_of_rmin P h23 (famOf F) z hz
  have hΘ : ContDiffAt ℝ ∞ Theta (stdForm (cvec P (toE6.symm z))) :=
    contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)
  have h1 : ContDiffAt ℝ ∞ (fun c : Fin 4 → ℝ => Theta (stdForm c)) (cvec P (toE6.symm z)) :=
    hΘ.comp _ contDiff_stdForm.contDiffAt
  have h2 : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦
      (((2 : ℝ) * ∑ F, (c F - 1)) • e4s 2 3 4 5)) := by
    have hs : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦ (2 : ℝ) * ∑ F, (c F - 1)) :=
      contDiff_const.mul (ContDiff.sum fun F _ ↦
        ((contDiff_pi.mp contDiff_id F).sub contDiff_const : ContDiff ℝ ∞ (fun c : Fin 4 → ℝ ↦ c F - 1)))
    exact hs.smul (contDiff_const (c := e4s 2 3 4 5))
  have h3 : ContDiffAt ℝ ∞ aStd (cvec P (toE6.symm z)) := by
    unfold aStd
    exact ((h1.sub contDiffAt_const).const_smul (2 : ℝ)).sub h2.contDiffAt
  exact h3.comp z hcv

/-- **`bt_tStd_smooth'`**: `tStd` is smooth where `r_min > 0` AND `stdForm(c)` is positive. -/
theorem bt_tStd_smooth' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (N : ℕ) :
    ContDiffOn ℝ ∞ (tStd (Is N) ∘ toE6.symm)
      {z | 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm z) ∧
        IsPositive (stdForm (cvec (Is N).P (toE6.symm z)))} := by
  intro z hz
  obtain ⟨hr, hp⟩ := hz
  have h23 := hI.L2_eq_L3 N
  refine ContDiffAt.contDiffWithinAt ?_
  have hβ := betaStd_smooth (Is N) (hF N) h23 z hr
  have hw22 : ContDiffAt ℝ ∞ (fun w : E6 => w22 (betaStd (Is N) (toE6.symm w)) J0s) z := by
    have := ContDiffAt.pairedWedge (μ := fun _ : E6 => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const hβ
      (contDiffAt_const (c := J0s))
    simpa only [w22, ContinuousAlternatingMap.wedge_def] using this
  have hw13 : ∀ F : Fin 4, ContDiffAt ℝ ∞ (fun w : E6 => w13 (parStd (Is N).P F (toE6.symm w)) (chis F)) z := by
    intro F
    have := ContDiffAt.pairedWedge (μ := fun _ : E6 => ContinuousLinearMap.mul ℝ ℝ) contDiffAt_const
      (parStd_smooth (Is N).P h23 F z hr) (contDiffAt_const (c := chis F))
    simpa only [w13, ContinuousAlternatingMap.wedge_def] using this
  have hA := aStd_cvec_smooth (Is N).P h23 z hr hp
  unfold tStd
  exact (hw22.add (ContDiffAt.sum fun F _ => hw13 F)).add (hA.const_smul _)

end BulkTorsion
end Approx
end EinsteinSmallDiameter
